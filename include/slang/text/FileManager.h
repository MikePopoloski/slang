//------------------------------------------------------------------------------
//! @file FileManager.h
//! @brief Sharded file manager and buffer allocation
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <condition_variable>
#include <expected.hpp>
#include <filesystem>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <string>
#include <string_view>
#include <system_error>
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
#include "slang/util/SmallVector.h"
#include "slang/util/Util.h"

namespace slang {

/// @brief Thread-safe sharded manager for physical and virtual file entries,
/// directory entries, path interning, and OS-mapped/loaded file buffers.
///
/// `FileManager` coordinates the loading, caching, deduplication, and memory
/// lifecycle of source files and directories across parallel compilation
/// threads.
///
/// ### Concurrency and Thread-Safety Architecture
/// 1. **Lock-Free Lookup Cache (`seenEntries`)**: A `ConcurrentIndexedVector`
///    indexed directly by `PathID.getId() - 1` (`PathID` -> `FileEntryRef` or
///    cached OS error). Concurrent readers probe `seenEntries.find()` with
///    acquire ordering and zero locks.
/// 2. **Sharded Unique Inode Deduplication (`uniqueShards`)**: A collection of
///    sharded hash tables (`UniqueID` -> `FileEntry*`) guarded by
///    `std::shared_mutex`. Deduplicates multiple paths (symlinks, relative
///    paths, alias paths) that point to the same physical file on disk (same OS
///    device/inode).
/// 3. **Single-Flight Read Coalescing (`readShards`)**: A collection of sharded
///    condition variables and in-flight sets (`inFlightPaths` and
///    `inFlightUIDs`) guarded by `std::mutex`. When multiple threads attempt to
///    open/read the same file path or inode simultaneously, only the first
///    thread performs file stat and `OS::mapFile`, while other threads wait on
///    the condition variable.
/// 4. **Concurrent Path Interner**: Path strings are deduplicated via
///    `pathLookup` (`concurrent_map`) fronted by a thread-local fast cache,
///    with new string allocations guarded by `allocMutex` on `BumpAllocator`
///    (`alloc`) and indexed in `SegmentedVector` (`internedPaths`). Lookup via
///    `PathID` (`getInternedPath()`) is lock-free.
///
/// ### Memory Ownership Semantics
/// - **FileEntry Ownership**: `uniqueShards[i].entries` owns all `FileEntry`
/// allocations via `std::unique_ptr<FileEntry>`.
/// - **DirectoryEntry Ownership**: `directories` (`concurrent_map`) owns all
/// `DirectoryEntry` allocations and caches negative directory lookup errors.
/// - **Interned String Ownership**: `alloc` (`BumpAllocator`) owns all interned
/// path char arrays.
class SLANG_EXPORT FileManager {
public:
    /// @brief Constructs a new FileManager instance.
    ///
    /// Initializes internal path interning structures and sharded mutex/cache
    /// tables.
    /// @param numShards Number of internal mutex/cache shards to allocate. If 0,
    /// auto-detects
    ///                  based on hardware concurrency.
    explicit FileManager(size_t numShards = 0);
    ~FileManager();

    FileManager(const FileManager&) = delete;
    FileManager& operator=(const FileManager&) = delete;

    /// Returns the working directory captured when this FileManager was
    /// constructed (empty if unavailable).
    const std::filesystem::path& getWorkingDirectory() const { return baseCwd; }

    /// Sets whether physical files on disk are treated as volatile.
    /// Intended for long-lived tools (LSP servers, IDEs, watch daemons) where
    /// editors, VCS operations, or code generators may edit, overwrite, or
    /// truncate workspace files while buffers or SyntaxTrees remain live. When
    /// enabled, subsequent file loads bypass `MAP_PRIVATE` `mmap` and read into
    /// private heap buffers so on-disk mutations cannot cause POSIX `SIGBUS`
    /// crashes or torn reads, at the cost of holding source text in private
    /// heap RAM (and making `evictAllPhysicalPages()` a no-op).
    void setFilesVolatile(bool enabled) { filesVolatile.store(enabled, std::memory_order_release); }

    /// Returns true if physical files on disk are treated as volatile.
    bool getFilesVolatile() const { return filesVolatile.load(std::memory_order_acquire); }

    /// @brief Resolves a file path into a FileEntryRef handle, optionally loading
    /// its buffer into memory.
    ///
    /// Executes a multi-stage concurrent lookup pipeline:
    /// 1. Interns `path` into the concurrent path registry.
    /// 2. Checks the lock-free `seenEntries` table via `PathID`.
    /// 3. Performs single-flight read coalescing via `readShards` to prevent
    /// duplicate concurrent I/O.
    /// 4. Issues a single OS stat (`OS::getFileStatus`) to retrieve unique
    /// device/inode ID.
    /// 5. Deduplicates physical file entries in `uniqueShards`.
    /// 6. Loads or memory-maps the buffer via `OS::mapFile` if `loadBuffer` is
    ///    true.
    ///
    /// @param path The relative or absolute path string to open or query.
    /// @param loadBuffer If true, loads or memory-maps the file buffer
    ///                   immediately upon opening.
    /// @return FileEntryRef on success, or std::error_code if the file cannot be
    /// opened or read.
    nonstd::expected<FileEntryRef, std::error_code> getFileRef(std::string_view path,
                                                               bool loadBuffer = true);

    /// Resolves a directory path into a cached DirectoryEntryRef handle, or
    /// caches and returns an error_code if missing or not a directory.
    nonstd::expected<DirectoryEntryRef, std::error_code> getDirectoryRef(std::string_view path);

    /// Indexes the immediate child files and directories of the given directory
    /// entry ref. Returns an error_code if the underlying directory_iterator
    /// failed.
    std::error_code populateDirectory(DirectoryEntryRef dirRef);

    /// Loads and returns the raw text buffer start pointer for a FileEntryRef.
    nonstd::expected<const char*, std::error_code> getBufferForFile(FileEntryRef entry);

    /// Returns the total size in bytes of all loaded file text buffers.
    size_t getTotalAllocatedBytes() const;

    /// Reclaims clean physical RAM pages across file-backed POSIX buffers via
    /// `MemoryBuffer::evictPhysicalPages()` (`madvise(MADV_DONTNEED)`) while
    /// keeping virtual addresses valid. No-op for anonymous, heap, or Windows
    /// buffers.
    void evictAllPhysicalPages();

    /// Interns a path string into the path registry, returning a 32-bit PathID
    /// or error code if the input path is invalid.
    nonstd::expected<PathID, std::error_code> internPath(std::string_view s) const;

    /// Returns the PathID for an already-interned path string, or error code if
    /// not interned or path is invalid.
    nonstd::expected<PathID, std::error_code> getPathID(std::string_view s) const;

    /// @brief Returns the interned path string view for a given PathID.
    /// @param id The interned PathID to look up.
    /// @return The interned string_view corresponding to id, or an empty
    /// string_view if the PathID is invalid (0) or out of bounds.
    std::string_view getInternedPath(PathID id) const;

    /// Returns the estimated memory usage of the path interning pool in bytes.
    size_t getPathInternerMemoryUsage() const;

    /// Returns true if the given file path is cached in the file manager.
    bool isCached(std::string_view path) const;

    /// Returns true if any virtual file (with or without a directory component)
    /// has been registered in this FileManager.
    bool hasVirtualFiles() const {
        return (virtualFileFlags.load(std::memory_order_acquire) & HasAnyVirtualFilesBit) != 0;
    }

    /// Returns true if any virtual file with a directory component has been
    /// registered in this FileManager.
    bool hasVirtualFilesInDirectories() const {
        return (virtualFileFlags.load(std::memory_order_acquire) & HasDirVirtualFilesBit) != 0;
    }

    /// Checks whether a file entry is already cached for the joined path
    /// `dir`/`relPath` (or exact `relPath` if absolute or `dir` is empty) without
    /// touching the filesystem or interning new paths. When the exact path
    /// misses, virtual files are also resolved by normalized path (handling
    /// `.`/`..` segments, duplicate slashes, Windows `\` separators, and
    /// unnormalized virtual registrations). Returns std::nullopt on cache miss or
    /// cached error.
    std::optional<FileEntryRef> lookupCachedFile(std::string_view dir,
                                                 std::string_view relPath) const;

    /// Returns the OS canonical/absolute path string view for a physical file or
    /// directory (or the interned virtual path directly for virtual files).
    /// Lazily cached per entry in `realPath` and interned in the path pool.
    /// WARNING: Performs OS canonicalization on first call for physical entries.
    std::string_view getCanonicalName(FileEntryRef file) const;
    std::string_view getCanonicalName(DirectoryEntryRef dir) const;

    /// Creates a virtual in-memory file entry from a SmallVector or string_view
    /// buffer. Because `seenEntries` is write-once (matching `SourceManager`'s
    /// lookup cache semantics), virtual files must be registered before probing
    /// the same path with `getFileRef`; otherwise a prior cached hit or negative
    /// error causes `createVirtualFile` to return `std::errc::file_exists`. The
    /// caller's exact path string is preserved for `getPath()` and
    /// `getCanonicalName()`, while a normalized lookup alias is indexed when the
    /// path differs from its normalized form.
    nonstd::expected<FileEntryRef, std::error_code> createVirtualFile(std::string_view path,
                                                                      SmallVector<char>&& buffer);
    nonstd::expected<FileEntryRef, std::error_code> createVirtualFile(std::string_view path,
                                                                      std::string_view text);

    /// Invokes the provided callback func(const FileEntry&) for all registered
    /// file entries across all shards.
    template<typename F>
    void forEachEntry(F&& func) const {
        for (size_t i = 0; i < numShards; ++i) {
            std::shared_lock<std::shared_mutex> lock(uniqueShards[i].mutex);
            for (const auto& entryPtr : uniqueShards[i].entries) {
                func(*entryPtr);
            }
        }
    }

private:
    /// Shard structure for physical file deduplication by OS UniqueID (device and
    /// inode).
    struct UniqueShard {
        mutable std::shared_mutex mutex;
        flat_hash_map<UniqueID, FileEntry*> map;
        std::vector<std::unique_ptr<FileEntry>> entries;
    };

    /// Shard structure for single-flight read coalescing.
    struct ReadShard {
        std::mutex mutex;
        std::condition_variable cv;
        flat_hash_set<PathID> inFlightPaths;
        flat_hash_set<UniqueID> inFlightUIDs;
    };

    size_t numShards = 1;
#if defined(SLANG_USE_THREADS)
    uint64_t instanceId = 0;
#endif
    ConcurrentIndexedVector<nonstd::expected<FileEntryRef, std::error_code>, 1024> seenEntries;
    std::unique_ptr<UniqueShard[]> uniqueShards;
    std::unique_ptr<ReadShard[]> readShards;

    mutable std::mutex allocMutex;
    mutable BumpAllocator alloc;
    mutable std::unique_ptr<SegmentedVector<std::string_view, 1024>> internedPaths;

    mutable concurrent_map<std::string_view, PathID> pathLookup;

    static constexpr uint8_t HasDirVirtualFilesBit = 1u << 0;
    static constexpr uint8_t HasNormalizedVirtualFilesBit = 1u << 1;
    static constexpr uint8_t HasAnyVirtualFilesBit = 1u << 2;

    struct TransparentStringHash {
        using is_transparent = void;
        using is_avalanching = void;
        size_t operator()(std::string_view sv) const noexcept {
            return static_cast<size_t>(hash<std::string_view>{}(sv));
        }
    };

    std::atomic<uint64_t> nextVirtualId{1};
    std::atomic<uint8_t> virtualFileFlags{0};
    std::atomic<bool> filesVolatile{false};
    std::filesystem::path baseCwd;
    concurrent_map<std::string, FileEntryRef, TransparentStringHash, std::equal_to<>>
        normalizedVirtualFiles;

    concurrent_map<std::string_view,
                   nonstd::expected<std::unique_ptr<DirectoryEntry>, std::error_code>>
        directories;

    size_t getShardIndex(PathID path) const;
    size_t getShardIndex(UniqueID uid) const;

    std::optional<nonstd::expected<FileEntryRef, std::error_code>> lookupFileEntry(
        PathID path) const;

    void cacheFileEntry(PathID path, nonstd::expected<FileEntryRef, std::error_code> entry);

    nonstd::expected<const char*, std::error_code> loadBufferInternal(FileEntry* entry,
                                                                      std::string_view path);

    template<typename MakeBufferFn>
    nonstd::expected<FileEntryRef, std::error_code> createVirtualFileImpl(
        std::string_view path, MakeBufferFn&& makeBuffer);
};

} // namespace slang
