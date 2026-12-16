//------------------------------------------------------------------------------
//! @file FileManager.h
//! @brief Sharded file manager and buffer allocation
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <concepts>
#if defined(SLANG_USE_THREADS)
#    include <condition_variable>
#    include <mutex>
#    include <shared_mutex>
#endif
#include <expected.hpp>
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "slang/slang_export.h"
#include "slang/text/DirectoryEntry.h"
#include "slang/text/FileEntry.h"
#include "slang/text/Path.h"
#include "slang/util/BumpAllocator.h"
#include "slang/util/ConcurrentMap.h"
#include "slang/util/FlatMap.h"
#include "slang/util/OS.h"
#include "slang/util/SegmentedVector.h"
#include "slang/util/Util.h"

namespace slang {

/// @brief Internal thread-safe, sharded registry for cached files, directories, and interned paths.
///
/// Owned by SourceManager (not part of the installed public API; exported via `SLANG_EXPORT`
/// for unit tests). Modeled on Clang's FileManager, this class owns all FileEntry, DirectoryEntry,
/// and interned path string storage. Physical files and directories are deduplicated by OS
/// UniqueID, concurrent misses on the same path or inode are coalesced, and cached path lookups
/// are served lock-free.
///
/// Callers (SourceManager) are responsible for rejecting empty paths and invalid handles at
/// public API boundaries; FileManager enforces non-empty / non-null preconditions via SLANG_ASSERT.
///
/// Path terminology used across FileManager, FileEntry, DirectoryEntry, and SourceManager:
/// - **Requested path** (FileEntryRef::getPath(), DirectoryEntryRef::getPath()): the exact
///   spelling passed when opening or registering an entry.
/// - **Normalized path**: a lexically simplified path with `.`, `..`, and duplicate
///   separators collapsed in memory without filesystem syscalls.
/// - **Canonical path** (getCanonicalPath()): a lazily cached, symlink-resolved path
///   computed via OS canonicalization anchored to getWorkingDirectory(). Unlike
///   getPath(), the first call incurs OS filesystem syscalls (weakly_canonical).
///   Virtual files and stdin keep their requested path verbatim.
class SLANG_EXPORT FileManager {
public:
    /// Constructs a FileManager with @a numShards internal shards
    /// (auto-detected from hardware concurrency when 0).
    explicit FileManager(size_t numShards = 0);
    ~FileManager();

    FileManager(const FileManager&) = delete;
    FileManager& operator=(const FileManager&) = delete;

    /// Returns the canonicalized working directory captured at construction (preserving
    /// Windows `subst` roots), or an empty path if unavailable.
    const std::filesystem::path& getWorkingDirectory() const { return baseCwd; }

    /// @brief Returns the cached DirectoryEntryRef for the captured working directory.
    ///
    /// @returns The DirectoryEntryRef for `getWorkingDirectory()`, or an error code if unavailable.
    nonstd::expected<DirectoryEntryRef, std::error_code> getWorkingDirectoryRef();

    /// @brief Lexically anchors a relative path against the captured working directory.
    ///
    /// Performs no filesystem syscalls. Already-absolute paths are returned unchanged.
    ///
    /// @note @a path must be non-empty.
    /// @param path Path to anchor.
    /// @returns Anchored filesystem path.
    template<std::same_as<std::filesystem::path> TPath>
    std::filesystem::path anchorToCwd(const TPath& path) const {
        SLANG_ASSERT(!path.empty());
        if (!baseCwd.empty() && !path.is_absolute())
            return baseCwd / path;
        return path;
    }

    /// Controls whether physical files on disk are treated as volatile.
    /// When enabled, subsequent loads bypass file-backed memory mapping and read into
    /// private heap buffers so on-disk edits or truncations cannot cause SIGBUS or torn reads.
    void setFilesVolatile(bool enabled) { filesVolatile.store(enabled, std::memory_order_release); }

    /// Returns true if physical files on disk are treated as volatile.
    bool getFilesVolatile() const { return filesVolatile.load(std::memory_order_acquire); }

    /// Resolves @a path to a cached FileEntryRef, deduplicating physical files by OS UniqueID.
    ///
    /// @note @a path must be non-empty.
    /// @param path Relative or absolute path to open or look up.
    /// @param loadBuffer If true, also loads or maps the file contents into memory.
    /// @return The resolved FileEntryRef, or an error code if opening or reading failed.
    nonstd::expected<FileEntryRef, std::error_code> getFileRef(std::string_view path,
                                                               bool loadBuffer = true);

    /// Resolves @a directoryPath to a cached DirectoryEntryRef, deduplicating physical
    /// directories by OS UniqueID while preserving each caller's requested path spelling
    /// and caching negative lookup errors.
    ///
    /// @note @a directoryPath must be non-empty.
    /// @param directoryPath Relative or absolute directory path to look up.
    /// @return The resolved DirectoryEntryRef, or an error code if lookup failed.
    nonstd::expected<DirectoryEntryRef, std::error_code> getDirectoryRef(
        std::string_view directoryPath);

    /// Indexes the immediate children of @a directoryRef for in-memory containment queries.
    ///
    /// Populates the directory's sorted child-name list from the filesystem at most once
    /// (serialized via double-checked locking and shared across all path and symlink aliases
    /// targeting the same directory inode). All subsequent include-path searches against this
    /// directory reuse the cached in-memory index to reject missing candidates without issuing
    /// repeated OS `stat` syscalls.
    ///
    /// @note @a directoryRef must be non-null and originate from this FileManager.
    /// @return True if the directory index is available, or false if OS directory enumeration
    ///         failed (e.g. execute-only permissions).
    bool populateDirectory(DirectoryEntryRef directoryRef);

    /// Returns the total memory usage in bytes across loaded file buffers, line-offset tables,
    /// and the path interning pool.
    size_t getMemoryUsage() const;

    /// Advises the OS to reclaim clean physical pages across all file-mapped buffers
    /// while keeping virtual addresses valid.
    void evictAllPhysicalPages();

    /// Interns @a path in the path pool and returns its 32-bit PathID.
    ///
    /// @note @a path must be non-empty.
    /// @return The interned non-zero PathID.
    PathID internPath(std::string_view path) const;

    /// Looks up the PathID for an already-interned path without allocating or inserting.
    ///
    /// @note @a path must be non-empty.
    /// @return The existing PathID, or an invalid PathID if @a path is absent.
    PathID lookupPathID(std::string_view path) const;

    /// Returns the interned string for @a id.
    ///
    /// @note @a id must be non-zero (valid) and originate from this FileManager.
    std::string_view getInternedPath(PathID id) const;

    /// Interns @a path in the path pool if absent and returns its permanent null-terminated view.
    ///
    /// @note @a path must be non-empty.
    /// @return A stable view valid for the lifetime of this FileManager.
    std::string_view getInternedPath(std::string_view path) const;

    /// Returns the estimated memory usage of the path interning pool in bytes.
    size_t getPathInternerMemoryUsage() const;

    /// Returns true if @a path has a cached lookup result (either a hit or a cached error).
    ///
    /// @note @a path must be non-empty.
    bool isCached(std::string_view path) const;

    /// Returns true if any virtual file has been registered in this FileManager.
    bool hasVirtualFiles() const {
        return (virtualFileFlags.load(std::memory_order_acquire) & HasAnyVirtualFilesBit) != 0;
    }

    /// Looks up a registered virtual file without touching the filesystem or interning new paths.
    /// Checks exact virtual registrations as well as normalized aliases for virtual files.
    ///
    /// @note @a relPath must be non-empty.
    /// @param directoryPath Base directory to prepend when @a relPath is relative (may be empty).
    /// @param relPath Relative or absolute path to look up.
    /// @return The matching virtual FileEntryRef, or std::nullopt on a miss.
    std::optional<FileEntryRef> lookupVirtualFile(std::string_view directoryPath,
                                                  std::string_view relPath) const;

    /// Returns the lazily cached canonical path for @a file.
    ///
    /// @note @a file must be non-null and originate from this FileManager. Canonical paths
    /// are cached per requested path spelling (`PathID`), so distinct hard links targeting
    /// the same physical inode retain their respective canonical paths while symlinks resolve
    /// to their canonical targets. Physical relative paths are resolved against
    /// `getWorkingDirectory()` on the first call (incurring OS canonicalization syscalls). If
    /// OS canonicalization fails (for example due to `EACCES` or `ELOOP`), falls back to
    /// returning `file.getPath()` without caching the failure. Virtual files and stdin (`"-"`)
    /// return their requested path verbatim.
    /// @return The canonical path.
    std::string_view getCanonicalPath(FileEntryRef file) const;

    /// Canonicalizes an arbitrary filesystem path against `getWorkingDirectory()`,
    /// preserving Windows `subst` drive roots when canonicalization remaps the root name.
    ///
    /// @note @a path must be non-empty.
    /// @param path Filesystem path to anchor and canonicalize.
    /// @return Canonical UTF-8 path string, or an OS error code if canonicalization fails.
    nonstd::expected<std::string, std::error_code> canonicalizePath(
        const std::filesystem::path& path) const;

    /// Registers a virtual in-memory file at @a path by copying @a text.
    ///
    /// @note @a path must be non-empty and called before probing @a path with `getFileRef()`.
    /// Preserves @a path verbatim for `getPath()` and `getCanonicalPath()`, while indexing a
    /// normalized lookup alias consulted by `lookupVirtualFile()` when needed. If two distinct
    /// raw spellings normalize to the same alias key, both remain retrievable by their exact raw
    /// spelling and the normalized alias uses first-writer-wins precedence.
    /// @return The new FileEntryRef, or `std::errc::file_exists`.
    nonstd::expected<FileEntryRef, std::error_code> createVirtualFile(std::string_view path,
                                                                      std::string_view text);

private:
    // Physical file deduplication table (UniqueID -> FileEntry*).
    // entries owns all FileEntry allocations and is declared before map so raw pointers
    // in map never dangle during destruction; pointers remain stable for FileManager's lifetime.
#ifdef _MSC_VER
#    pragma warning(push)
    // C4324: structure was padded due to alignment specifier (cache-line padding is intentional).
#    pragma warning(disable : 4324)
#endif
    struct
#if defined(SLANG_USE_THREADS)
        alignas(64)
#endif
            UniqueShard {
#if defined(SLANG_USE_THREADS)
        mutable std::shared_mutex mutex;
#endif
        std::vector<std::unique_ptr<FileEntry>> entries;
        flat_hash_map<UniqueID, FileEntry*> map;
    };

#if defined(SLANG_USE_THREADS)
    // Sharded single-flight state for coalescing concurrent opens or canonicalizations
    // on the same PathID and concurrent buffer loads on the same UniqueID.
    struct alignas(64) ReadShard {
        std::mutex mutex;
        std::condition_variable cv;
        flat_hash_set<PathID> inFlightPaths;
        flat_hash_set<UniqueID> inFlightUIDs;
        flat_hash_set<PathID> inFlightCanon;
    };
#endif
#ifdef _MSC_VER
#    pragma warning(pop)
#endif

#if defined(SLANG_USE_THREADS)
    // Number of shards in uniqueShards and readShards.
    size_t numShards = 1;
    // Monotonic per-instance ID isolating entries in the thread_local path cache
    // (defined in FileManager.cpp) so destroyed instances can never collide with new ones.
    uint64_t instanceId = 0;
#endif

    // Lock-free write-once lookup cache indexed by PathID.getId() - 1 (hits and cached errors).
    ConcurrentIndexedVector<nonstd::expected<FileEntryRef, std::error_code>, 1024> seenEntries;

    // Inode deduplication storage (sharded under SLANG_USE_THREADS; single by-value table when
    // single-threaded) and single-flight read coordination tables.
#if defined(SLANG_USE_THREADS)
    std::unique_ptr<UniqueShard[]> uniqueShards;
    mutable std::unique_ptr<ReadShard[]> readShards;
#else
    UniqueShard uniqueShard;
#endif

    // Path interner storage: allocMutex serializes BumpAllocator writes and new PathID assignment;
    // alloc owns immortal null-terminated strings; internedPaths provides lock-free PathID - 1
    // reverse lookup; pathLookup maps interned string views to PathID concurrently;
    // canonicalPaths caches lazily resolved canonical paths per PathID - 1.
#if defined(SLANG_USE_THREADS)
    mutable std::mutex allocMutex;
#endif
    mutable BumpAllocator alloc;
    // Reverse table mapping 0-based (PathID - 1) slots back to interned path strings.
    // Stored by value because FileManager is non-movable and always owns this table.
    mutable SegmentedVector<std::string_view, 1024> internedPaths;
    mutable concurrent_map<std::string_view, PathID> pathLookup;
    // Lock-free write-once canonical path cache indexed by PathID.getId() - 1.
    // Keyed by PathID (not FileEntry) so hard links sharing an inode keep distinct canonical paths.
    mutable ConcurrentIndexedVector<std::string_view, 1024> canonicalPaths;

    // Atomic fast-path bitmask tracking whether virtual files exist so include probes and
    // lookupVirtualFile() can skip virtual lookup paths when unused.
    static constexpr uint8_t HasNormalizedVirtualFilesBit = 1u << 0;
    static constexpr uint8_t HasAnyVirtualFilesBit = 1u << 1;

    // Heterogeneous hash functor enabling std::string_view lookups in normalizedVirtualFiles
    // without allocating temporary std::string keys.
    struct TransparentStringHash {
        using is_transparent = void;
        using is_avalanching = void;
        size_t operator()(std::string_view sv) const noexcept {
            return static_cast<size_t>(hash<std::string_view>{}(sv));
        }
    };

    // Monotonic counter allocating synthetic UniqueIDs ({UINT64_MAX, id}) for virtual files
    // and non-regular streams (stdin, FIFOs, pipes).
    std::atomic<uint64_t> nextVirtualId{1};
    std::atomic<uint8_t> virtualFileFlags{0};

    // When true, loadBufferInternal() bypasses mmap and reads into private heap buffers.
    std::atomic<bool> filesVolatile{false};

    // Working directory captured at construction to anchor relative OS lookups and
    // lazy getCanonicalPath() resolution, along with any capture error.
    std::filesystem::path baseCwd;
    std::error_code baseCwdError;

    // Secondary lookup index mapping dot-normalized paths to FileEntryRef for virtual files
    // registered with unnormalized or relative paths.
    concurrent_map<std::string, FileEntryRef, TransparentStringHash, std::equal_to<>>
        normalizedVirtualFiles;

    // Deduplicated physical directory ownership and UniqueID index (device + inode).
    // uniqueDirectoryEntries owns all DirectoryEntry allocations and is declared before
    // uniqueDirectories and directories so raw pointers remain valid throughout teardown.
#if defined(SLANG_USE_THREADS)
    mutable std::mutex uniqueDirMutex;
#endif
    std::vector<std::unique_ptr<DirectoryEntry>> uniqueDirectoryEntries;
    flat_hash_map<UniqueID, DirectoryEntry*> uniqueDirectories;

    // Concurrent directory registry mapping interned path spellings to pointer-stable
    // DirectoryEntryRef::MapEntry aliases (or cached negative lookup errors).
    // Keys are interned string_views backed by alloc.
    concurrent_map<std::string_view,
                   nonstd::expected<std::unique_ptr<DirectoryEntryRef::MapEntry>, std::error_code>>
        directories;

    // Lexically anchors a relative string_view path against baseCwd without syscalls.
    std::filesystem::path anchorToCwd(std::string_view path) const;

    // Shared TLS + concurrent lookup fast path for already-interned paths.
    std::pair<PathID, std::string_view> lookupPathEntry(std::string_view path) const;

    // Interns path in the pool if absent and returns both its PathID and permanent view.
    std::pair<PathID, std::string_view> internPathEntry(std::string_view path) const;

    // Maps a PathID or UniqueID to its shard index in [0, numShards).
#if defined(SLANG_USE_THREADS)
    size_t getShardIndex(PathID path) const;
    size_t getShardIndex(UniqueID uid) const;
#endif

    UniqueShard& getUniqueShard(UniqueID uid) {
#if defined(SLANG_USE_THREADS)
        return uniqueShards[getShardIndex(uid)];
#else
        (void)uid;
        return uniqueShard;
#endif
    }

    std::span<const UniqueShard> getUniqueShards() const {
#if defined(SLANG_USE_THREADS)
        return {uniqueShards.get(), numShards};
#else
        return {&uniqueShard, 1};
#endif
    }

    // Lock-free probe and write-once insertion into seenEntries (indexed by PathID - 1).
    // Returns nullptr if path has not been cached yet, or a pointer to the cached hit or error.
    const nonstd::expected<FileEntryRef, std::error_code>* lookupFileEntry(PathID path) const;
    void cacheFileEntry(PathID path, nonstd::expected<FileEntryRef, std::error_code> entry);

    // Coalesces concurrent buffer loads for entry.uniqueId, releasing the shard lock across I/O.
    // Returns an empty error_code on success.
    std::error_code loadBufferInternal(const FileEntry& entry, std::string_view path);
};

} // namespace slang
