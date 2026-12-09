//------------------------------------------------------------------------------
//! @file SourceManager.h
//! @brief Source file management
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <concepts>
#include <cstdint>
#include <expected.hpp>
#include <filesystem>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

#include "slang/slang_export.h"
#include "slang/text/DirectoryEntry.h"
#include "slang/text/FileEntry.h"
#include "slang/text/FileManager.h"
#include "slang/text/Path.h"
#include "slang/text/SourceLocation.h"
#include "slang/util/FlatMap.h"
#include "slang/util/SegmentedVector.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

namespace slang {

enum class DiagnosticSeverity;

/// @brief Central manager for loading, tracking, and translating source files
/// and macro expansion locations.
///
/// `SourceManager` provides the primary interface for loading SystemVerilog
/// source files from disk or memory, resolving include directives
/// (`readHeader` / `resolveHeader`), creating macro expansion locations
/// (`createExpansionLoc`), and translating `SourceLocation` coordinates to
/// line/column numbers (`getLineNumber`, `getDisplayColumnNumber`).
///
/// ### Thread Safety and Concurrency Guarantees
/// - **Thread-Safe API**: All public methods of `SourceManager` are thread-safe
/// unless otherwise documented.
/// - **Lock-Free Lookups & Appends**: `getDecomposedLoc()`,
///   `createExpansionLoc()`, `createBuffer()`, include directory iteration,
///   proximate path caching (`lazyProximateCache`), and immutable `SLocEntry`
///   queries operate lock-free on top of `SegmentedVector` /
///   `ConcurrentIndexedVector` and `ContentCache::ensureLineOffsets()`.
/// - **Fine-Grained Synchronization**:
///   - `mutex` (`std::shared_mutex`): Protects mutable `` `line `` and
///     `` `pragma diagnostic `` directive tables (`lineDirectives` and
///     `diagDirectives`).
///   - `includeDirMutex` (`std::mutex`): Serializes infrequent mutations in
///     `addSystemDirectories` / `addUserDirectories`.
///
/// ### Memory Ownership Semantics
/// - **FileManager**: `SourceManager` owns an embedded `FileManager
///   fileManager` instance, which in turn owns
///   the physical file entry pool and loaded file buffers.
/// - **Buffer Entries**: `bufferEntries` holds `FileInfo` (which contains
/// `FileEntryRef` and line directive lists)
///   and `ExpansionInfo` (macro expansion metadata).
class SLANG_EXPORT SourceManager {
public:
    using BufferOrError = nonstd::expected<SourceBuffer, std::error_code>;
    using FileRefOrError = nonstd::expected<FileEntryRef, std::error_code>;

    /// Default constructor.
    SourceManager();
    SourceManager(const SourceManager&) = delete;
    SourceManager& operator=(const SourceManager&) = delete;

    /// @brief Adds one or more system include directories that match
    /// the given pattern.
    ///
    /// @returns An error code if the given pattern is for an exact path
    /// and that path does not exist or is not a directory.
    std::error_code addSystemDirectories(std::string_view pattern);

    /// @brief Adds one or more user include directories that match
    /// the given pattern.
    ///
    /// @returns An error code if the given pattern is for an exact path
    /// and that path does not exist or is not a directory.
    std::error_code addUserDirectories(std::string_view pattern);

    /// Gets the source line number for a given source location.
    size_t getLineNumber(SourceLocation location) const;

    /// Gets the source file name for a given source location.
    /// This returns the display path (proximate to CWD if disableProximatePaths
    /// is false), accounting for any line directive overrides.
    /// @return The display/proximate path of the file.
    std::string_view getFileName(SourceLocation location) const;

    /// Gets the display name for the given buffer.
    /// This returns the proximate path (proximate to CWD if disableProximatePaths
    /// is false), ignoring line directives. Lazily evaluated and cached.
    std::string_view getFileName(BufferID buffer) const;

    /// Gets the display name for the given buffer.
    /// Identical to getFileName(BufferID); provided for compatibility.
    std::string_view getBufferName(BufferID buffer) const;

    /// Deprecated alias for getBufferName(BufferID).
    [[deprecated("use getBufferName instead")]] std::string_view getRawFileName(
        BufferID buffer) const {
        return getBufferName(buffer);
    }

    /// Gets the lazily-cached OS canonical path for a physical buffer, or the
    /// assigned virtual path for a virtual buffer (ignoring line directives).
    /// Returns an empty string_view for invalid or macro expansion buffers.
    std::string_view getCanonicalPath(BufferID buffer) const;

    /// Returns true if any `line directives have been recorded for `buffer`.
    bool hasLineDirectives(BufferID buffer) const;

    /// Returns true if the given buffer represents a physical file on disk.
    bool isFile(BufferID buffer) const;

    /// Gets the registered path of the given buffer as opened or assigned
    /// (not necessarily canonical or absolute), ignoring line directives.
    /// Unnamed buffers return their synthetic `<unnamed_bufferN>` name.
    /// Returns an empty string_view for macro expansion or invalid buffers.
    std::string_view getFilePath(BufferID buffer) const;

    /// Gets the canonical full path of the given buffer (or its raw registered
    /// path when `disableProximatePaths` is set; verbatim assigned path or
    /// synthetic `<unnamed_bufferN>` name for virtual/unnamed buffers), ignoring
    /// line directives. Lazily evaluated and cached for physical files. Returns
    /// an empty path for macro expansion or invalid buffers.
    std::filesystem::path getFullPath(BufferID buffer) const;

    /// Gets the file name that the `__FILE__` macro expands to at a given source location.
    /// This is the name @a getFileName gives, unless a macro prefix mapping matches the
    /// full path of the file or the name set by a line directive.
    std::string getPathForFileMacro(SourceLocation location) const;

    /// Gets the column line number for a given source location.
    /// @a location must be a file location.
    size_t getColumnNumber(SourceLocation location) const;

    /// Gets the display column number for a given source location, accounting for
    /// UTF-8 character widths and tab expansion.
    /// @a location must be a file location.
    size_t getDisplayColumnNumber(SourceLocation location) const;

    /// Gets a location that indicates from where the given buffer was included.
    SourceLocation getIncludedFrom(BufferID buffer) const;

    /// Gets the source library of which the given buffer is a part,
    /// or nullptr if it's not explicitly part of any library.
    const SourceLibrary* getLibraryFor(BufferID buffer) const;

    /// Decomposes a SourceLocation into its BufferID and offset within that
    /// buffer. Returns std::nullopt if the location is invalid. Lock-free.
    std::optional<std::pair<BufferID, size_t>> getDecomposedLoc(SourceLocation location) const {
        if (!location.valid())
            return std::nullopt;
        return std::make_pair(location.buffer(), location.offset());
    }

    /// Describes the origin of a source buffer.
    enum class BufferKind : uint8_t {
        /// The buffer is unknown to the source manager.
        Unknown,

        /// A design file.
        DesignFile,

        /// A library file.
        LibraryFile,

        /// A library map.
        LibraryMap,

        /// An include file.
        IncludeFile,

        /// A macro expansion.
        Macro,

        /// A macro argument substitution.
        MacroArg
    };

    /// Gets the kind for the given buffer. Returns BufferKind::Macro or
    /// BufferKind::MacroArg for macro expansion buffers, and the appropriate file
    /// kind for source file buffers.
    BufferKind getBufferKind(BufferID buffer) const;

    /// Marks the given source file buffer as the specified kind.
    void setBufferKind(BufferID buffer, BufferKind kind);

    /// Attempts to get the name of the macro represented by a macro location.
    /// If no macro name can be found, returns an empty string view.
    std::string_view getMacroName(SourceLocation location) const;

    /// Determines whether the given location exists in a source file.
    bool isFileLoc(SourceLocation location) const;

    /// Determines whether the given location points to a macro expansion.
    bool isMacroLoc(SourceLocation location) const;

    /// Determines whether the given location points to a macro argument
    /// expansion.
    bool isMacroArgLoc(SourceLocation location) const;

    /// Determines whether the given location is inside an include file.
    bool isIncludedFileLoc(SourceLocation location) const;

    /// Determines whether the given location is from a macro expansion or an
    /// include file.
    bool isPreprocessedLoc(SourceLocation location) const;

    /// Determines whether the @a left location comes before the @a right location
    /// within the "compilation unit space", which is a hypothetical source space
    /// where all macros and include files have been expanded out into a flat
    /// file. Returns std::nullopt if the locations are in unrelated compilation
    /// units.
    std::optional<bool> isBeforeInCompilationUnit(SourceLocation left, SourceLocation right) const;

    /// Gets the expansion location of a given macro location.
    SourceLocation getExpansionLoc(SourceLocation location) const;

    /// Gets the expansion range of a given macro location.
    SourceRange getExpansionRange(SourceLocation location) const;

    /// Gets the original source location of a given macro location.
    SourceLocation getOriginalLoc(SourceLocation location) const;

    /// Gets the actual original location where source is written, given a
    /// location inside a macro. Otherwise just returns the location itself.
    SourceLocation getFullyOriginalLoc(SourceLocation location) const;

    /// Build the original location range where source is written.
    SourceRange getFullyOriginalRange(SourceRange range) const;

    /// If the given location is a macro location, fully expands it out to its
    /// actual file expansion location. Otherwise just returns the location
    /// itself.
    SourceLocation getFullyExpandedLoc(SourceLocation location) const;

    /// Build the fully expanded location range, from the start of the outermost
    /// expansion containing the start of @a range to the end of the one containing its end.
    SourceRange getFullyExpandedRange(SourceRange range) const;

    /// If the given location is a macro location, gets the location one level up
    /// toward the text that invoked the macro. For text from a macro argument that is
    /// where the argument is written, and otherwise it is where the macro is expanded.
    /// Otherwise just returns the location itself.
    SourceLocation getMacroCallerLoc(SourceLocation location) const;

    /// If the given location is a macro location, steps up through its macro callers
    /// to the file location that a diagnostic at that location is reported at.
    /// Otherwise just returns the location itself.
    SourceLocation getFileLoc(SourceLocation location) const;

    /// Gets the actual source text for a given file buffer.
    std::string_view getSourceText(BufferID buffer) const;

    /// Gets the source text of the line containing @a location, without the
    /// trailing newline. Returns an empty view if the buffer is invalid or
    /// has no text. The returned view is backed by the buffer owned by this
    /// SourceManager and is valid for as long as the manager is alive.
    std::string_view getSourceLine(SourceLocation location) const;

    /// Gets a value that can be used to sort a given buffer when comparing
    /// to other buffers.
    uint64_t getSortKey(BufferID buffer) const;

    /// Interns a path string into the internal path registry.
    PathID internPath(std::string_view path) const;

    /// Gets the string view of an interned path ID.
    std::string_view getInternedPath(PathID id) const;

    /// Gets the underlying FileManager.
    /// The non-const overload allows mutating the FileManager, while the const
    /// overload provides read-only queries.
    FileManager& getFileManager() { return fileManager; }
    const FileManager& getFileManager() const { return fileManager; }

    /// Returns the FileEntryRef for a given BufferID, or std::nullopt if the
    /// buffer is not a physical or virtual file buffer (e.g. macro expansion
    /// or invalid buffer).
    std::optional<FileEntryRef> getFileEntryRefForID(BufferID buffer) const;
    /// Creates a macro expansion location; used by the preprocessor.
    SourceLocation createExpansionLoc(SourceLocation originalLoc, SourceRange expansionRange,
                                      bool isMacroArg);

    /// Creates a macro expansion location; used by the preprocessor.
    SourceLocation createExpansionLoc(SourceLocation originalLoc, SourceRange expansionRange,
                                      std::string_view macroName);

    /// Instead of loading source from a file, copy it from text already in
    /// memory.
    SourceBuffer assignText(std::string_view text, SourceLocation includedFrom = SourceLocation(),
                            const SourceLibrary* library = nullptr);

    /// Instead of loading source from a file, copy it from text already in
    /// memory. Pretend it came from a file located at @a path.
    SourceBuffer assignText(std::string_view path, std::string_view text,
                            SourceLocation includedFrom = SourceLocation(),
                            const SourceLibrary* library = nullptr);

    /// Instead of loading source from a file, move it from text already in
    /// memory. Pretend it came from a file located at @a path.
    SourceBuffer assignBuffer(std::string_view path, SmallVector<char>&& buffer,
                              SourceLocation includedFrom = SourceLocation(),
                              const SourceLibrary* library = nullptr);

    /// Read in a source file from disk.
    BufferOrError readSource(std::string_view path, const SourceLibrary* library = nullptr,
                             uint32_t sortKey = UINT32_MAX);

    template<std::same_as<std::filesystem::path> TPath>
    BufferOrError readSource(const TPath& path, const SourceLibrary* library = nullptr,
                             uint32_t sortKey = UINT32_MAX) {
        return readSource(std::string_view(getU8Str(path)), library, sortKey);
    }

    /// Read in a header file from disk.
    BufferOrError readHeader(std::string_view path, SourceLocation includedFrom,
                             const SourceLibrary* library = nullptr, bool isSystemPath = false,
                             std::span<const std::filesystem::path> additionalIncludePaths = {});

    /// Resolve a header file path into a FileEntryRef without allocating a
    /// BufferID entry.
    FileRefOrError resolveHeader(
        std::string_view path, SourceLocation includedFrom, const SourceLibrary* library = nullptr,
        bool isSystemPath = false,
        std::span<const std::filesystem::path> additionalIncludePaths = {});

    /// Allocates a new SourceBuffer entry for an already-resolved FileEntryRef.
    SourceBuffer createBuffer(FileEntryRef file, SourceLocation includedFrom,
                              const SourceLibrary* library = nullptr,
                              uint32_t sortKey = UINT32_MAX);

    /// Returns true if the given file path is already loaded and cached in the
    /// source manager.
    bool isCached(std::string_view path) const;

    template<std::same_as<std::filesystem::path> TPath>
    bool isCached(const TPath& path) const {
        return isCached(std::string_view(getU8Str(path)));
    }

    /// Sets whether filenames should be made "proximate" to the current directory
    /// for diagnostic reporting purposes. This is on by default but can be
    /// disabled to always use the simple filename. Note: This option is
    /// maintained on SourceManager because getFileName(SourceLocation) acts as
    /// the central coordinate formatter for all diagnostic engines and clients
    /// (text, JSON, etc.).
    void setDisableProximatePaths(bool set) { disableProximatePaths = set; }

    /// Sets whether to disable "local" include path lookup, where include
    /// directives search relative to the file containing the directive first.
    void setDisableLocalIncludes(bool set) { disableLocalIncludes = set; }

    /// Sets whether user-specified include directories (+incdir/-I) are searched
    /// before the local directory of the file containing the include directive.
    /// When false (the default), the local directory is searched first. When
    /// true, the behavior matches VCS and similar simulators that always prefer
    /// +incdir directories over local lookup.
    void setIncDirFirst(bool set) { incDirFirst = set; }

    /// Sets whether physical files on disk are treated as volatile (may be
    /// modified or truncated during this SourceManager's lifetime).
    void setFilesVolatile(bool set) { fileManager.setFilesVolatile(set); }

    /// Returns true if physical files on disk are treated as volatile.
    bool getFilesVolatile() const { return fileManager.getFilesVolatile(); }

    /// Adds a mapping that replaces the path prefix @a oldPrefix with @a newPrefix in the
    /// file names that the `__FILE__` macro expands to. If several mappings match, the one
    /// with the most path components is used. Diagnostics are not affected.
    void addMacroPrefixMapping(const std::filesystem::path& oldPrefix, std::string_view newPrefix);

    /// Adds a line directive at the given location.
    void addLineDirective(SourceLocation location, size_t lineNum, std::string_view name,
                          uint8_t level);

    /// Adds a diagnostic directive at the given location.
    void addDiagnosticDirective(SourceLocation location, std::string_view name,
                                DiagnosticSeverity severity);

    /// Adds a diagnostic waiver that suppresses the named diagnostic (or group)
    /// for the source range between @a start and @a end.
    void addDiagnosticWaiver(SourceLocation start, SourceLocation end, std::string_view name);

    /// Stores information specified in a pragma diagnostic directive, which
    /// alters the currently active set of diagnostic mappings.
    struct DiagnosticDirectiveInfo {
        /// The kind of diagnostic directive.
        enum Kind : uint8_t {
            /// Sets the severity of the named diagnostic from this point onward.
            Mapping,

            /// Begins a waiver region in which the named diagnostic is suppressed.
            WaiverBegin,

            /// Ends a waiver region previously started by a WaiverBegin directive.
            WaiverEnd
        };

        /// The name of the diagnostic being controlled.
        std::string_view name;

        /// Offset in the source where the directive occurred.
        size_t offset;

        /// The new severity the diagnostic should have.
        DiagnosticSeverity severity;

        /// The kind of directive.
        Kind kind = Mapping;

        DiagnosticDirectiveInfo(std::string_view name, size_t offset, DiagnosticSeverity severity,
                                Kind kind = Mapping) noexcept :
            name(name), offset(offset), severity(severity), kind(kind) {}
    };

    /// Visits each buffer that contains diagnostic directives and invokes the
    /// provided callback with the first argument being the buffer and the second
    /// being an iterable collection of DiagnosticDirectiveInfos.
    template<typename Func>
    void visitDiagnosticDirectives(Func&& func) const {
        std::shared_lock<std::shared_mutex> lock(mutex);
        for (auto& [buffer, directives] : diagDirectives)
            func(buffer, directives);
    }

    /// Gets the diagnostic directives associated with the given buffer, if any.
    /// @warning This method is not thread safe. The returned span is also not
    /// safe to store; the underlying data can be mutated by a call to
    /// @a addDiagnosticDirective and invalidate the span.
    std::span<const DiagnosticDirectiveInfo> getDiagnosticDirectives(BufferID buffer) const;

    /// Clears all diagnostic directives registered with the sourcemanager.
    void clearDiagnosticDirectives();

    /// Returns a list of buffers (files and macros) that have been created in the
    /// source manager.
    std::vector<BufferID> getAllBuffers() const;

    /// Returns the estimated total memory usage of all internal containers in
    /// bytes.
    size_t getMemoryUsage() const;

private:
    /// @brief Stores information specified in a `` `line `` directive
    /// (`` `line "path" line_num level ``).
    struct LineDirectiveInfo {
        PathID filePathID;      ///< File path set by directive, interned in FileManager.
        PathID writtenPathID;   ///< File path as written in the directive, interned in FileManager.
        size_t lineInFile;      ///< Actual raw file line where the directive occurred.
        size_t lineOfDirective; ///< Override line number set by the directive.
        uint8_t level;          ///< Directive level (0 = normal, 1 = enter file, 2 = return
                                ///< from file).

        LineDirectiveInfo(PathID fid, PathID wid, size_t lif, size_t lod, uint8_t level) noexcept :
            filePathID(fid), writtenPathID(wid), lineInFile(lif), lineOfDirective(lod),
            level(level) {}
    };

    /// @brief Metadata associated with a physical or virtual file buffer, indexed
    /// by BufferID.
    struct FileInfo {
        FileEntryRef file;           ///< Handle to underlying FileEntry & requested path.
        SourceLocation includedFrom; ///< Location from which this file was included.
        const SourceLibrary* library = nullptr; ///< Associated source library (or nullptr).
        uint32_t sortKey = UINT32_MAX;          ///< Key used to sort buffers deterministically.
        std::atomic<BufferKind> bufferKind{BufferKind::DesignFile}; ///< Kind of buffer (DesignFile,
                                                                    ///< IncludeFile, etc.).
        std::atomic<bool> hasLineDirectives{
            false};               ///< Fast-path flag indicating `` `line `` overrides exist.
        uint8_t padding[2]{0, 0}; ///< Explicit struct padding for 8-byte alignment.
        std::unique_ptr<std::vector<LineDirectiveInfo>>
            lineDirectives; ///< Registered `` `line `` directives.

        FileInfo() = default;

        FileInfo(FileInfo&& other) noexcept :
            file(std::move(other.file)), includedFrom(other.includedFrom), library(other.library),
            sortKey(other.sortKey), bufferKind(other.bufferKind.load(std::memory_order_relaxed)),
            hasLineDirectives(other.hasLineDirectives.load(std::memory_order_relaxed)),
            lineDirectives(std::move(other.lineDirectives)) {}

        FileInfo& operator=(FileInfo&& other) noexcept {
            if (this != &other) {
                file = std::move(other.file);
                includedFrom = other.includedFrom;
                library = other.library;
                sortKey = other.sortKey;
                bufferKind.store(other.bufferKind.load(std::memory_order_relaxed),
                                 std::memory_order_relaxed);
                hasLineDirectives.store(other.hasLineDirectives.load(std::memory_order_relaxed),
                                        std::memory_order_relaxed);
                lineDirectives = std::move(other.lineDirectives);
            }
            return *this;
        }

        FileInfo(const FileInfo& other) :
            file(other.file), includedFrom(other.includedFrom), library(other.library),
            sortKey(other.sortKey), bufferKind(other.bufferKind.load(std::memory_order_relaxed)),
            hasLineDirectives(other.hasLineDirectives.load(std::memory_order_relaxed)) {
            if (other.lineDirectives) {
                lineDirectives = std::make_unique<std::vector<LineDirectiveInfo>>(
                    *other.lineDirectives);
            }
        }

        FileInfo& operator=(const FileInfo& other) {
            if (this != &other) {
                file = other.file;
                includedFrom = other.includedFrom;
                library = other.library;
                sortKey = other.sortKey;
                bufferKind.store(other.bufferKind.load(std::memory_order_relaxed),
                                 std::memory_order_relaxed);
                hasLineDirectives.store(other.hasLineDirectives.load(std::memory_order_relaxed),
                                        std::memory_order_relaxed);
                if (other.lineDirectives) {
                    lineDirectives = std::make_unique<std::vector<LineDirectiveInfo>>(
                        *other.lineDirectives);
                }
                else {
                    lineDirectives.reset();
                }
            }
            return *this;
        }

        FileInfo(FileEntryRef file, const SourceLibrary* library, SourceLocation includedFrom,
                 uint32_t sortKey) :
            file(file), includedFrom(includedFrom), library(library), sortKey(sortKey),
            bufferKind(includedFrom.valid() ? BufferKind::IncludeFile : BufferKind::DesignFile) {}

        /// Binary-searches for the last line directive that applies at or before
        /// rawLineNumber.
        const LineDirectiveInfo* getPreviousLineDirective(size_t rawLineNumber) const;
    };

#if !defined(SLANG_DEBUG) && UINTPTR_MAX == UINT64_MAX
    static_assert(sizeof(FileInfo) == 64, "FileInfo struct size mismatch");
#endif

    /// @brief Metadata associated with a macro expansion location, indexed by
    /// BufferID.
    struct ExpansionInfo {
        SourceLocation originalLoc; ///< Original source location in macro definition.
        SourceRange expansionRange; ///< Source range where macro invocation occurred.
        bool isMacroArg = false;    ///< True if this buffer represents a macro argument expansion.

        std::string_view macroName; ///< Name of macro being expanded.

        ExpansionInfo() = default;
        ExpansionInfo(SourceLocation originalLoc, SourceRange expansionRange, bool isMacroArg) :
            originalLoc(originalLoc), expansionRange(expansionRange), isMacroArg(isMacroArg) {}

        ExpansionInfo(SourceLocation originalLoc, SourceRange expansionRange,
                      std::string_view macroName) :
            originalLoc(originalLoc), expansionRange(expansionRange), macroName(macroName) {}
    };

    // Protects per-buffer lineDirectives and diagDirectives.
    mutable std::shared_mutex mutex;

    // Serializes writes to systemDirectories and userDirectories.
    mutable std::mutex includeDirMutex;

    // index from BufferID to buffer metadata (lock-free append-only segmented
    // vector)
    using SLocEntry = std::variant<FileInfo, ExpansionInfo>;
    SegmentedVector<SLocEntry, 4096> bufferEntries;

    // FileManager handles loading and caching of all files. It is owned by
    // SourceManager.
    mutable FileManager fileManager;

    // Directories for system and user includes, stored in lock-free segmented
    // vectors.
    SegmentedVector<DirectoryEntryRef, 64, 256> systemDirectories;
    SegmentedVector<DirectoryEntryRef, 64, 256> userDirectories;

    // map from buffer to diagnostic directive lists
    flat_hash_map<BufferID, std::vector<DiagnosticDirectiveInfo>> diagDirectives;

    // path prefixes to replace in the file names that `__FILE__` expands to
    std::vector<std::pair<std::filesystem::path, std::string>> macroPrefixMappings;

    // Lock-free cache mapping PathID - 1 -> proximate path view.
    mutable ConcurrentIndexedVector<std::string_view, 1024> lazyProximateCache;

    std::atomic<uint32_t> unnamedBufferCount = 0;
    bool disableProximatePaths = false;
    bool disableLocalIncludes = false;
    bool incDirFirst = false;

    FileInfo* getFileInfo(BufferID buffer);
    const FileInfo* getFileInfo(BufferID buffer) const;

    bool isIncludedFileLocImpl(SourceLocation location) const;
    SourceLocation getIncludedFromImpl(BufferID buffer) const;

    /// @brief Resolves and returns the proximate path string for a given interned
    /// PathID, relative to CWD.
    /// @param pathID The interned PathID to look up and resolve.
    /// @return A string_view pointing to the proximate path relative to CWD, or
    /// the input path when CWD is unavailable or path is not absolute.
    std::string_view getProximatePath(PathID pathID) const;

    /// @brief Internal helper to allocate a new SourceBuffer entry and record its
    /// FileInfo metadata lock-free via `bufferEntries.emplace_back_indexed`.
    /// @param file Handle to the underlying FileEntry and requested path string.
    /// @param includedFrom SourceLocation where included (pass SourceLocation()
    /// for root/top-level files).
    /// @param library Associated SourceLibrary (or nullptr).
    /// @param sortKey Deterministic ordering key.
    /// @return A new SourceBuffer handle for the registered buffer.
    SourceBuffer createBufferEntry(FileEntryRef file, SourceLocation includedFrom,
                                   const SourceLibrary* library, uint32_t sortKey);

    FileRefOrError openCachedRef(std::string_view path);
    FileRefOrError openCachedRef(std::string_view dir, std::string_view base);

    /// Opens a file from disk, caches its contents, and returns a buffer
    /// representation. If the file was already opened, it returns the cached
    /// buffer. This method is thread-safe and coordinates single-flight read
    /// coalescing.
    BufferOrError openCached(std::string_view path, SourceLocation includedFrom,
                             const SourceLibrary* library, uint32_t sortKey = UINT32_MAX);

    /// @brief Helper for @a openCached to open a file within a specific
    /// directory.
    BufferOrError openCached(std::string_view dir, std::string_view base,
                             SourceLocation includedFrom, const SourceLibrary* library,
                             uint32_t sortKey = UINT32_MAX);

    size_t getRawLineNumber(SourceLocation location) const;
    std::string applyMacroPrefixMappings(const std::filesystem::path& path, std::string_view name,
                                         const std::shared_lock<std::shared_mutex>& lock) const;
    bool isMacroLocImpl(SourceLocation location) const;
    bool isMacroArgLocImpl(SourceLocation location) const;
    SourceLocation getFullyExpandedLocImpl(SourceLocation location) const;
    void addDiagnosticDirectiveImpl(SourceLocation fileLocation, std::string_view name,
                                    DiagnosticSeverity severity,
                                    DiagnosticDirectiveInfo::Kind kind);
    SourceLocation getOriginalLocImpl(SourceLocation location) const;
    SourceLocation getMacroCallerLocImpl(SourceLocation location) const;
    SourceRange getExpansionRangeImpl(SourceLocation location) const;

    static void computeLineOffsets(std::string_view buffer, std::vector<size_t>& offsets) noexcept;
};

} // namespace slang
