//------------------------------------------------------------------------------
//! @file SourceLoader.h
//! @brief High-level source file loading, library mapping, and parsing
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <cstdint>
#include <deque>
#include <filesystem>
#include <memory>
#include <optional>
#include <span>
#include <vector>

#include "slang/syntax/SyntaxFwd.h"
#include "slang/text/Glob.h"
#include "slang/text/SourceLocation.h"
#include "slang/util/FlatMap.h"
#include "slang/util/Function.h"
#include "slang/util/Util.h"

namespace slang {

class Bag;
class SourceManager;
class ThreadPool;
struct SourceBuffer;
struct SourceLibrary;

} // namespace slang

namespace slang::syntax {
class SyntaxTree;
}

namespace slang::driver {

/// Specifies options used when loading source files.
struct SLANG_EXPORT SourceOptions {
    /// The number of threads to use for loading and parsing.
    std::optional<uint32_t> numThreads;

    /// If set to true, all source files will be treated as part of a single
    /// compilation unit, meaning all of their text will be merged together.
    bool singleUnit;

    /// If true, only perform linting of code, don't try to elaborate a full hierarchy.
    bool onlyLint;

    /// If true, library files will inherit macro definitions from primary source files.
    bool librariesInheritMacros;

    /// If true, search libraries for interface types named in explicit interface ports.
    bool lookUpInterfacePorts = true;
};

/// @brief Handles loading and parsing of groups of source files
///
/// This class handles high-level descriptions of how to load and parse source files,
/// such as via library mapping files or search directories to look in. The actual
/// loading and parsing are delegated to classes like @a SourceManager and @a SyntaxTree.
class SLANG_EXPORT SourceLoader {
public:
    using SyntaxTreeList = std::vector<std::shared_ptr<syntax::SyntaxTree>>;

    /// Constructs a new instance of the SourceLoader class.
    explicit SourceLoader(SourceManager& sourceManager);

    SourceLoader(const SourceLoader& other) = delete;
    SourceLoader(SourceLoader&& other) = default;

    /// @brief Adds a pre-loaded buffer
    void addBuffer(SourceBuffer buffer);

    /// @brief Adds files to be loaded, specified via the given @a pattern.
    ///
    /// All of the files that match the pattern will be added for loading.
    /// If no files match and the pattern is actually just a specific filename
    /// an error will be issued.
    /// @param pattern File path pattern to add.
    /// @param basePath Optional base directory against which to resolve relative patterns.
    void addFiles(std::string_view pattern, const std::filesystem::path& basePath = {});

    /// @brief Adds library files to be loaded, specified via the given @a pattern.
    ///
    /// All of the files that match the pattern will be added for loading.
    /// If no files match and the pattern is actually just a specific filename
    /// an error will be issued.
    ///
    /// Library files differ from regular source files in that they are only
    /// considered "used" if referenced in the main source and their modules
    /// are not automatically instantiated.
    /// @param libraryName Name of the target library (or empty for the default library).
    /// @param pattern File path pattern to add.
    /// @param basePath Optional base directory against which to resolve relative patterns.
    void addLibraryFiles(std::string_view libraryName, std::string_view pattern,
                         const std::filesystem::path& basePath = {});

    /// @brief Adds directories in which to search for library module files,
    /// specified via the given @a pattern.
    ///
    /// A search for a library module occurs when there are instantiations found
    /// for unknown modules (or interfaces or programs). The given directories
    /// will be searched for files with the missing module's name plus any registered
    /// search extensions.
    /// @param pattern Directory path pattern to add.
    /// @param basePath Optional base directory against which to resolve relative patterns.
    void addSearchDirectories(std::string_view pattern, const std::filesystem::path& basePath = {});

    /// @brief Adds a directory prefix for source file path resolution.
    ///
    /// When a source file is listed but cannot be found at the given path,
    /// the loader will retry by prepending each registered directory prefix to
    /// the path in the order they were added.
    ///
    /// For example, if the prefix @c foo/bar is registered and a source file
    /// @c dir_a/mod_b.sv is listed but does not exist, the path
    /// @c foo/bar/dir_a/mod_b.sv will be tried.
    void addDirPrefix(std::string_view prefix);

    /// @brief Adds an extension used to search for library module files.
    ///
    /// A search for a library module occurs when there are instantiations found
    /// for unknown modules (or interfaces or programs). The search will be for
    /// files with the given @a extensions.
    ///
    /// Note that the extensions ".v" and ".sv" are always automatically included
    /// in the search set.
    void addSearchExtension(std::string_view extension);

    /// @brief Adds library map files to the loader.
    ///
    /// All files that match the given pattern will be loaded and parsed as if
    /// they were library map files. The libraries within those maps will be
    /// created and any files they reference will be included in the list to load.
    void addLibraryMaps(std::string_view pattern, const std::filesystem::path& basePath,
                        const Bag& optionBag);

    /// @brief Adds a group of files as a separately compiled compilation unit.
    ///
    /// Unlike files added via the @a addFiles method, files added here are
    /// all guaranteed to be grouped into a single compilation unit and use
    /// the provided options for preprocessor defines and include paths.
    ///
    /// If the library name is provided the compilation unit will be included
    /// in the library of that name; otherwise it will be included in the
    /// default library and be considered a non-library unit.
    /// @param filePatterns Source file patterns belonging to the unit.
    /// @param includePaths Unit-specific include directory patterns.
    /// @param defines Preprocessor macro definitions for the unit.
    /// @param libraryName Name of the target library (or empty for the default library).
    /// @param warningOptions Warning configuration options for the unit.
    /// @param basePath Optional base directory against which to resolve relative paths.
    void addSeparateUnit(std::span<const std::string> filePatterns,
                         const std::vector<std::string>& includePaths,
                         std::vector<std::string> defines, const std::string& libraryName,
                         std::vector<std::string> warningOptions,
                         const std::filesystem::path& basePath = {});

    /// Returns a list of all library map syntax trees that have been loaded and parsed.
    const SyntaxTreeList& getLibraryMaps() const { return libraryMapTrees; }

    /// Returns true if there is at least one source file to load,
    /// and false if none have been added to the loader.
    bool hasFiles() const { return !fileEntries.empty(); }

    /// Returns the source paths that have been loaded.
    std::vector<std::filesystem::path> getFilePaths() const;

    /// Loads all of the sources that have been added to the loader,
    /// but does not parse them. Returns the loaded buffers.
    std::vector<SourceBuffer> loadSources();

    /// Loads and parses all of the source files that have been added to the loader.
    SyntaxTreeList loadAndParseSources(const Bag& optionBag, ThreadPool* threadPool = nullptr);

    /// Returns the per-buffer warning option strings collected during the last call to
    /// loadAndParseSources. Each entry maps a buffer to the -W option strings (without
    /// the leading "-W") that were specified for the compilation unit containing that buffer.
    const flat_hash_map<BufferID, std::vector<std::string>>& getBufferWarningOptions() const {
        return bufferWarningOptions;
    }

    /// Gets the list of errors that have occurred while loading files.
    std::span<const std::string> getErrors() const { return errors; }

    /// Gets a pointer to the source library with the given name, or adds it if
    /// it does not exist. Returns nullptr if @a name is empty.
    SourceLibrary* getOrAddLibrary(std::string_view name);

    /// Find a source buffer by searching through libraries added via -y
    SourceBuffer findBuffer(std::string_view name) const;

    /// Load trees using a custom buffer finder function
    /// Result is stored in the same syntaxTree list
    static void loadTrees(
        SyntaxTreeList& syntaxTrees, function_ref<SourceBuffer(std::string_view)> findBufferFunc,
        SourceManager& sourceManager, const Bag& optionBag,
        std::span<const syntax::DefineDirectiveSyntax* const> inheritedMacros = {},
        ThreadPool* pool = nullptr);

private:
    // One entry per unit of files + options to compile them.
    // Only used for addSeparateUnit.
    struct UnitEntry {
        std::vector<std::filesystem::path> includePaths;
        std::vector<std::string> defines;
        std::vector<std::string> warningOptions;
        const SourceLibrary* library = nullptr;
    };

    // One entry per unique file path added to the loader.
    struct FileEntry {
        // The filesystem path (as specified by the user).
        std::filesystem::path path;

        // An optional pre-loaded buffer for when the source doesn't originate
        // from the filesystem
        SourceBuffer preloadedBuffer;

        // The library to which the file belongs, if any.
        const SourceLibrary* library = nullptr;

        // A second library that can lay claim to this file,
        // at the same glob rank as the first library. It's an
        // error if we end up in this state for any file but
        // we can temporarily be here if two libraries match at
        // the same rank but another library we haven't seen yet
        // matches at an even higher rank.
        const SourceLibrary* secondLib = nullptr;

        // A pointer to the unit this file is a part of, or nullptr if none.
        const UnitEntry* unit = nullptr;

        // A measure of how strongly this file belongs to the library.
        GlobRank libraryRank;

        // True if the file is intended to be part of a library
        // (because it was specified via addLibraryFiles or via a
        // library map) and false if not. Non-library files (which set
        // this to false) can still map to a SourceLibrary but get
        // treated differently (such as modules within them being
        // eligible for automatic instantiation).
        bool isLibraryFile = false;

        FileEntry(std::filesystem::path&& path, bool isLibraryFile, const SourceLibrary* library,
                  const UnitEntry* unit, GlobRank libraryRank) :
            path(std::move(path)), preloadedBuffer(), library(library), unit(unit),
            libraryRank(libraryRank), isLibraryFile(isLibraryFile) {}

        FileEntry(SourceBuffer buffer) :
            preloadedBuffer(buffer), libraryRank(GlobRank::ExactPath) {}
    };

    // The result of a loadAndParse call.
    // 0: A parsed syntax tree
    // 1: A loaded source buffer + bool that indicates whether it's a library
    // 2: A file entry + error code if the load fails
    // 3: A source buffer + unit pointer if it's part of a separate unit
    using LoadResult =
        std::variant<std::shared_ptr<syntax::SyntaxTree>, std::pair<SourceBuffer, bool>,
                     std::pair<const FileEntry*, std::error_code>,
                     std::pair<SourceBuffer, const UnitEntry*>>;

    void addFilesInternal(std::string_view pattern, const std::filesystem::path& basePath,
                          bool isLibraryFile, const SourceLibrary* library, const UnitEntry* unit,
                          bool expandEnvVars);
    void addLibraryMapsInternal(std::string_view pattern, const std::filesystem::path& basePath,
                                const Bag& optionBag, bool expandEnvVars,
                                flat_hash_set<std::filesystem::path>& seenMaps);
    void createLibrary(const syntax::LibraryDeclarationSyntax& syntax,
                       const std::filesystem::path& basePath);
    LoadResult loadAndParse(const FileEntry& fileEntry, const Bag& optionBag,
                            const SourceOptions& srcOptions, uint32_t fileSortKey = UINT32_MAX);
    void addError(const std::filesystem::path& path, std::error_code ec);

    SourceManager& sourceManager;

    std::vector<FileEntry> fileEntries;
    flat_hash_map<std::filesystem::path, size_t> fileIndex;
    flat_hash_map<std::string, std::unique_ptr<SourceLibrary>> libraries;
    std::deque<UnitEntry> unitEntries;
    std::vector<std::string> dirPrefixes;
    std::vector<std::filesystem::path> searchDirectories;
    std::vector<std::filesystem::path> searchExtensions;
    flat_hash_set<std::string> uniqueExtensions;
    flat_hash_map<BufferID, std::vector<std::string>> bufferWarningOptions;
    std::vector<std::string> errors;
    SyntaxTreeList libraryMapTrees;

    static constexpr int MinFilesForThreading = 4;
};

} // namespace slang::driver
