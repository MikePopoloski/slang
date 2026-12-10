//------------------------------------------------------------------------------
//! @file FileManager.cpp
//! @brief Sharded file manager and buffer allocation implementation
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------

#include "FileManager.h"

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstring>
#include <expected.hpp>
#include <filesystem>
#include <memory>
#include <mutex>
#include <optional>
#if defined(SLANG_USE_THREADS)
#    include <array>
#    include <shared_mutex>
#    include <thread>
#endif
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

#include "slang/text/ContentCache.h"
#include "slang/text/DirectoryEntry.h"
#include "slang/text/FileEntry.h"
#include "slang/text/MemoryBuffer.h"
#include "slang/text/Path.h"
#include "slang/util/Hash.h"
#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/SegmentedVector.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

namespace slang {

namespace {

#if defined(SLANG_USE_THREADS)
// Direct-mapped per-thread cache fronting FileManager::pathLookup so repeated
// internPath() and lookupPathID() calls on hot include paths avoid concurrent hash
// table probes and atomic contention.
//
// Lifetime safety: `interned` points into a specific FileManager's BumpAllocator.
// Callers MUST verify `fmInstanceId == instanceId` before inspecting `interned`.
// Because `instanceId` comes from a monotonic 64-bit counter that is never
// reused, stale entries left on other worker threads after a FileManager is
// destroyed can never match a live instance and are never dereferenced.
struct TlsPathCacheEntry {
    uint64_t fmInstanceId = 0;
    size_t hash = 0;
    std::string_view interned;
    PathID id;
};

// Power-of-two slot count so indexing reduces to `hash & (TlsPathCacheSize - 1)`.
constexpr size_t TlsPathCacheSize = 64;
thread_local std::array<TlsPathCacheEntry, TlsPathCacheSize> tlsPathCache{};
#endif

// Normalizes a virtual file path into a forward-slash lookup key using
// std::filesystem::path::lexically_normal(), stripping any non-root trailing
// separator so virtual aliases match across dot segments and slash styles.
std::string normalizeVirtualKey(const std::filesystem::path& p) {
    auto norm = p.lexically_normal();
#if defined(_WIN32)
    std::string s = norm.generic_string();
#else
    std::string s = getU8Str(norm);
#endif
    s.resize(stripTrailingPathSeparators(s).size());
    return s;
}

} // namespace

FileManager::FileManager(size_t numShards_) {
#if defined(SLANG_USE_THREADS)
    static std::atomic<uint64_t> nextInstanceId{1};
    instanceId = nextInstanceId.fetch_add(1, std::memory_order_relaxed);
    // Over-provision shards at 2x hardware concurrency to reduce hash collisions
    // across concurrent worker threads.
    numShards = numShards_ == 0
                    ? std::max(size_t(1), size_t(std::thread::hardware_concurrency()) * 2)
                    : numShards_;
    uniqueShards = std::make_unique<UniqueShard[]>(numShards);
    readShards = std::make_unique<ReadShard[]>(numShards);
#else
    (void)numShards_;
#endif
    // Capture and canonicalize CWD up front (preserving Windows subst roots) so
    // relative OS lookups, proximate display paths, depfiles, and lazy
    // getCanonicalPath() calls remain deterministic and match OS-canonicalized
    // paths even under Windows directory junctions or subsequent CWD changes.
    baseCwd = std::filesystem::current_path(baseCwdError);
    if (baseCwdError) {
        baseCwd.clear();
    }
    else if (auto canon = slang::canonicalizePath(baseCwd)) {
        baseCwd = std::filesystem::path(*canon).lexically_normal();
    }
    else {
        baseCwd = baseCwd.lexically_normal();
    }
}

FileManager::~FileManager() = default;

nonstd::expected<DirectoryEntryRef, std::error_code> FileManager::getWorkingDirectoryRef() {
    if (baseCwdError)
        return nonstd::make_unexpected(baseCwdError);
    const auto& cwdStr = getU8Str(baseCwd);
    SLANG_ASSERT(!cwdStr.empty());
    return getDirectoryRef(cwdStr);
}

std::filesystem::path FileManager::anchorToCwd(std::string_view path) const {
    SLANG_ASSERT(!path.empty());
    return anchorToCwd(std::filesystem::path(path));
}

#if defined(SLANG_USE_THREADS)
size_t FileManager::getShardIndex(PathID path) const {
    SLANG_ASSERT(path);
    return (path.getId() - 1) % numShards;
}

size_t FileManager::getShardIndex(UniqueID uid) const {
    return hash<UniqueID>{}(uid) % numShards;
}
#endif

const nonstd::expected<FileEntryRef, std::error_code>* FileManager::lookupFileEntry(
    PathID path) const {
    SLANG_ASSERT(path);
    return seenEntries.find(path.getId() - 1);
}

void FileManager::cacheFileEntry(PathID path,
                                 nonstd::expected<FileEntryRef, std::error_code> entry) {
    SLANG_ASSERT(path);
    seenEntries.emplace(path.getId() - 1, std::move(entry));
}

std::error_code FileManager::loadBufferInternal(const FileEntry& entry, std::string_view path) {
    SLANG_ASSERT(!path.empty());

    // Fast-path: Check if a prior load attempt permanently failed (callers already
    // verified `!ref.isOpen()` before invoking loadBufferInternal).
    if (entry.bufferLoadFailed.load(std::memory_order_acquire)) {
        return entry.bufferLoadError;
    }

#if defined(SLANG_USE_THREADS)
    // Single-flight read coalescing: Prevent multiple threads from
    // opening/mapping the same UniqueID concurrently.
    size_t readIdx = getShardIndex(entry.uniqueId);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightUIDs.contains(entry.uniqueId)) {
            readShards[readIdx].cv.wait(lock);
        }

        // Re-check after waking: another thread may have finished or failed.
        if (entry.getContentCache() != nullptr) {
            return {};
        }
        if (entry.bufferLoadFailed.load(std::memory_order_acquire)) {
            return entry.bufferLoadError;
        }
        readShards[readIdx].inFlightUIDs.insert(entry.uniqueId);
    }

    // Ensure inFlightUIDs entry is removed and waiting threads are notified upon
    // exit.
    ScopeGuard guard([&, readIdx]() {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        readShards[readIdx].inFlightUIDs.erase(entry.uniqueId);
        readShards[readIdx].cv.notify_all();
    });
#endif

    // Perform blocking file I/O with the shard lock released so unrelated files
    // proceed concurrently (critical on high-latency filesystems such as NFS).
    std::filesystem::path fsPath = (path == "-") ? std::filesystem::path(path) : anchorToCwd(path);
    auto bufRes = MemoryBuffer::mapFile(fsPath, filesVolatile.load(std::memory_order_acquire));
    if (!bufRes) {
        // Store bufferLoadError before releasing bufferLoadFailed so readers
        // observing true via acquire load see the completed error code.
        entry.bufferLoadError = bufRes.error();
        entry.bufferLoadFailed.store(true, std::memory_order_release);
        return bufRes.error();
    }

    // Transfer ownership into ownedCache before publishing the raw pointer via
    // release store so lock-free readers see a fully constructed ContentCache.
    auto cache = std::make_unique<ContentCache>(std::move(*bufRes));
    entry.ownedCache = std::move(cache);
    entry.contentCache.store(entry.ownedCache.get(), std::memory_order_release);

    return {};
}

nonstd::expected<FileEntryRef, std::error_code> FileManager::getFileRef(std::string_view path,
                                                                        bool loadBuffer) {
    SLANG_ASSERT(!path.empty());

    // Intern the transient input path to obtain a 32-bit PathID and a stable
    // string_view backed by the path registry.
    auto [pathID, internedPath] = internPathEntry(path);
    SLANG_ASSERT(pathID);

    // 1. Fast-path: Check the lock-free seenEntries table.
    if (const auto* seen = lookupFileEntry(pathID)) {
        if (!seen->has_value()) {
            return nonstd::make_unexpected(seen->error());
        }

        FileEntryRef ref = **seen;
        if (loadBuffer && !ref.isOpen()) {
            if (auto ec = loadBufferInternal(*ref.getFileEntry(), ref.getPath())) {
                return nonstd::make_unexpected(ec);
            }
        }

        return ref;
    }

#if defined(SLANG_USE_THREADS)
    // 2. Single-flight read coalescing: Wait if another thread is currently
    // processing pathID.
    size_t readIdx = getShardIndex(pathID);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightPaths.contains(pathID)) {
            readShards[readIdx].cv.wait(lock);
        }

        if (const auto* seen = lookupFileEntry(pathID)) {
            if (!seen->has_value()) {
                return nonstd::make_unexpected(seen->error());
            }

            FileEntryRef ref = **seen;
            if (loadBuffer && !ref.isOpen()) {
                // Release this PathID's shard lock before loadBufferInternal()
                // acquires the UniqueID's shard lock to avoid self-deadlock on
                // shard collision or lock-order inversion across two shards.
                lock.unlock();
                if (auto ec = loadBufferInternal(*ref.getFileEntry(), ref.getPath())) {
                    return nonstd::make_unexpected(ec);
                }
            }

            return ref;
        }

        // Cache miss & race winner: This thread performs OS stat/read.
        readShards[readIdx].inFlightPaths.insert(pathID);
    }

    ScopeGuard guard([&, readIdx, pathID]() {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        readShards[readIdx].inFlightPaths.erase(pathID);
        readShards[readIdx].cv.notify_all();
    });
#endif

    FileStatus status{};
    DirectoryEntryRef directoryRef;
    if (internedPath != "-") {
        auto ec = OS::getFileStatus(anchorToCwd(internedPath), status);
        if (ec) {
            cacheFileEntry(pathID, nonstd::make_unexpected(ec));
            return nonstd::make_unexpected(ec);
        }

        if (status.isDirectory) {
            auto directoryEc = std::make_error_code(std::errc::is_a_directory);
            cacheFileEntry(pathID, nonstd::make_unexpected(directoryEc));
            return nonstd::make_unexpected(directoryEc);
        }

        std::string directoryPath = getU8Str(std::filesystem::path(internedPath).parent_path());
        if (!directoryPath.empty()) {
            if (auto directoryRes = getDirectoryRef(directoryPath)) {
                directoryRef = *directoryRes;
            }
        }
        else if (auto cwdRes = getWorkingDirectoryRef()) {
            directoryRef = *cwdRes;
        }
    }
    else if (auto cwdRes = getWorkingDirectoryRef()) {
        // Stdin ("-") resolves local includes relative to the captured working directory.
        directoryRef = *cwdRes;
    }

    // Deduplicate regular physical files by OS UniqueID; assign synthetic IDs to
    // stdin ("-"), FIFOs, pipes, and non-regular devices so streams never
    // collide on (0, 0) or shared dummy inodes.
    const bool deduplicateByUID = internedPath != "-" && status.isRegular &&
                                  (status.uniqueId.device != 0 || status.uniqueId.inode != 0);
    UniqueID entryId = deduplicateByUID
                           ? status.uniqueId
                           : UniqueID{UINT64_MAX,
                                      nextVirtualId.fetch_add(1, std::memory_order_relaxed)};

    auto& shard = getUniqueShard(entryId);
    FileEntry* entry = nullptr;
    {
#if defined(SLANG_USE_THREADS)
        std::unique_lock<std::shared_mutex> lock(shard.mutex);
#endif
        if (deduplicateByUID) {
            auto it = shard.map.find(entryId);
            if (it != shard.map.end()) {
                entry = it->second;
            }
        }
        if (!entry) {
            auto newEntry = std::make_unique<FileEntry>(entryId, status.modTime, status.fileSize);
            entry = newEntry.get();
            // Transfer ownership into entries before indexing in map so a vector reallocation
            // failure cannot leave a dangling raw pointer in shard.map.
            shard.entries.push_back(std::move(newEntry));
            if (deduplicateByUID) {
                // Roll back the appended entry if map insertion throws so entries and map
                // stay consistent without leaking an unindexed FileEntry.
                ScopeGuard rollback([&] { shard.entries.pop_back(); });
                shard.map[entryId] = entry;
                rollback.release();
            }
        }
    }

    // Keep pathID in inFlightPaths while loading so concurrent misses on the same
    // path wait for publication; loadBufferInternal() separately uses inFlightUIDs
    // to coalesce distinct path aliases pointing to the same physical inode.
    FileEntryRef ref(entry, internedPath, directoryRef);
    std::error_code loadEc;
    if (loadBuffer && !ref.isOpen()) {
        loadEc = loadBufferInternal(*entry, internedPath);
    }

    // Always publish the statted FileEntryRef so metadata-only callers
    // (loadBuffer=false) still succeed even if reading the buffer failed; the load
    // error is separately cached on FileEntry::bufferLoadFailed.
    cacheFileEntry(pathID, ref);
    if (loadEc) {
        return nonstd::make_unexpected(loadEc);
    }
    return ref;
}

nonstd::expected<DirectoryEntryRef, std::error_code> FileManager::getDirectoryRef(
    std::string_view directoryPath) {
    SLANG_ASSERT(!directoryPath.empty());

    std::optional<nonstd::expected<DirectoryEntryRef, std::error_code>> cached;
    auto extractCached = [&](const auto& item) {
        if (item.second.has_value()) {
            cached = DirectoryEntryRef(item.second->get());
        }
        else {
            cached = nonstd::make_unexpected(item.second.error());
        }
    };

    // Fast-path: Check concurrent directory cache before querying the OS.
    if (directories.cvisit(directoryPath, extractCached)) {
        SLANG_ASSERT(cached.has_value());
        return *cached;
    }

    // Intern the directory path to obtain a stable string_view key in the path
    // interner pool that outlives the caller's transient path.
    std::string_view internedPath = getInternedPath(directoryPath);
    SLANG_ASSERT(!internedPath.empty());

    // Use OS::getFileStatus() instead of std::filesystem::is_directory(p, ec):
    // per C++ [fs.op.status], fs::status() clears `ec` on file_type::not_found,
    // which would misreport missing directories as ENOTDIR instead of ENOENT.
    FileStatus status{};
    auto ec = OS::getFileStatus(anchorToCwd(internedPath), status);
    if (ec || !status.isDirectory) {
        auto err = ec ? ec : std::make_error_code(std::errc::not_a_directory);
        if (!directories.try_emplace_or_cvisit(internedPath, nonstd::make_unexpected(err),
                                               extractCached)) {
            SLANG_ASSERT(cached.has_value());
            return *cached;
        }

        return nonstd::make_unexpected(err);
    }

    // Deduplicate physical directories by OS UniqueID (device + inode) so distinct
    // path spellings or symlinks targeting the same directory share one DirectoryEntry
    // and its lazily populated child-name index, while preserving each requested
    // spelling on its pointer-sized DirectoryEntryRef::MapEntry alias.
    const bool deduplicateByUID = status.uniqueId.device != 0 || status.uniqueId.inode != 0;
    DirectoryEntry* directoryPtr = nullptr;
    {
#if defined(SLANG_USE_THREADS)
        std::lock_guard<std::mutex> lock(uniqueDirMutex);
#endif
        if (deduplicateByUID) {
            auto it = uniqueDirectories.find(status.uniqueId);
            if (it != uniqueDirectories.end()) {
                directoryPtr = it->second;
            }
        }
        if (!directoryPtr) {
            auto newDirectory = std::make_unique<DirectoryEntry>(status.uniqueId, status.modTime);
            directoryPtr = newDirectory.get();
            uniqueDirectoryEntries.push_back(std::move(newDirectory));
            if (deduplicateByUID) {
                ScopeGuard rollback([&] { uniqueDirectoryEntries.pop_back(); });
                uniqueDirectories[status.uniqueId] = directoryPtr;
                rollback.release();
            }
        }
    }

    auto alias = std::make_unique<DirectoryEntryRef::MapEntry>(
        DirectoryEntryRef::MapEntry{internedPath, directoryPtr});
    const DirectoryEntryRef::MapEntry* aliasPtr = alias.get();
    if (!directories.try_emplace_or_cvisit(internedPath, std::move(alias), extractCached)) {
        SLANG_ASSERT(cached.has_value());
        return *cached;
    }

    return DirectoryEntryRef(aliasPtr);
}

size_t FileManager::getMemoryUsage() const {
    size_t total = 0;
    for (const auto& shard : getUniqueShards()) {
#if defined(SLANG_USE_THREADS)
        std::shared_lock<std::shared_mutex> lock(shard.mutex);
#endif
        for (const auto& entryPtr : shard.entries) {
            if (const ContentCache* cache = entryPtr->getContentCache()) {
                total += cache->buffer->getAllocatedSize();
                total += cache->getLineOffsetsMemoryUsage();
            }
        }
    }
    total += getPathInternerMemoryUsage();
    return total;
}

void FileManager::evictAllPhysicalPages() {
    for (const auto& shard : getUniqueShards()) {
#if defined(SLANG_USE_THREADS)
        std::shared_lock<std::shared_mutex> lock(shard.mutex);
#endif
        for (const auto& entryPtr : shard.entries) {
            if (const ContentCache* cache = entryPtr->getContentCache()) {
                cache->buffer->evictPhysicalPages();
            }
        }
    }
}

std::pair<PathID, std::string_view> FileManager::lookupPathEntry(std::string_view path) const {
    SLANG_ASSERT(!path.empty());

#if defined(SLANG_USE_THREADS)
    // Fast-path 0: Thread-local direct-mapped path cache.
    const size_t h = static_cast<size_t>(hash<std::string_view>{}(path));
    auto& tlsSlot = tlsPathCache[h & (TlsPathCacheSize - 1)];
    if (tlsSlot.fmInstanceId == instanceId && tlsSlot.hash == h && tlsSlot.interned == path) {
        return {tlsSlot.id, tlsSlot.interned};
    }
#endif

    // Fast-path 1: Concurrent bucket-locked lookup via concurrent_map::cvisit.
    std::string_view foundInterned;
    PathID foundId;
    bool found = pathLookup.cvisit(path, [&](auto& item) {
        foundInterned = item.first;
        foundId = item.second;
    });
    if (found) {
#if defined(SLANG_USE_THREADS)
        tlsSlot = {instanceId, h, foundInterned, foundId};
#endif
        return {foundId, foundInterned};
    }
    return {{}, {}};
}

std::pair<PathID, std::string_view> FileManager::internPathEntry(std::string_view path) const {
    SLANG_ASSERT(!path.empty());

    if (auto existing = lookupPathEntry(path); existing.first) {
        return existing;
    }

#if defined(SLANG_USE_THREADS)
    const size_t h = static_cast<size_t>(hash<std::string_view>{}(path));
    auto& tlsSlot = tlsPathCache[h & (TlsPathCacheSize - 1)];
#endif

    // Slow-path: Acquire lock for allocation and interning.
#if defined(SLANG_USE_THREADS)
    std::lock_guard<std::mutex> lock(allocMutex);
#endif

    // Re-check after acquiring allocMutex to handle concurrent races.
    std::string_view foundInterned;
    PathID foundId;
    bool found = pathLookup.cvisit(path, [&](auto& item) {
        foundInterned = item.first;
        foundId = item.second;
    });
    if (found) {
#if defined(SLANG_USE_THREADS)
        tlsSlot = {instanceId, h, foundInterned, foundId};
#endif
        return {foundId, foundInterned};
    }

    // Allocate permanent null-terminated storage in BumpAllocator so `interned`
    // outlives the caller's transient input view `path`.
    char* buf = reinterpret_cast<char*>(alloc.allocate(path.size() + 1, 1));
    std::memcpy(buf, path.data(), path.size());
    buf[path.size()] = '\0';

    // Publish into internedPaths BEFORE inserting into pathLookup so any thread
    // obtaining `id` via pathLookup immediately sees a published slot in
    // getInternedPath(). Offset by +1 to reserve PathID(0) as invalid.
    std::string_view interned(buf, path.size());
    size_t idx = internedPaths.emplace_back_indexed(interned).first;
    PathID id(static_cast<uint32_t>(idx + 1));
    bool inserted = pathLookup.emplace(interned, id);
    SLANG_ASSERT(inserted);
    (void)inserted;
#if defined(SLANG_USE_THREADS)
    tlsSlot = {instanceId, h, interned, id};
#endif
    return {id, interned};
}

PathID FileManager::internPath(std::string_view path) const {
    return internPathEntry(path).first;
}

PathID FileManager::lookupPathID(std::string_view path) const {
    return lookupPathEntry(path).first;
}

std::string_view FileManager::getInternedPath(PathID id) const {
    SLANG_ASSERT(id);
    // Non-zero PathIDs are only issued after publishing into internedPaths.
    const auto* interned = internedPaths.find(id.getId() - 1);
    SLANG_ASSERT(interned != nullptr);
    return *interned;
}

std::string_view FileManager::getInternedPath(std::string_view path) const {
    return internPathEntry(path).second;
}

size_t FileManager::getPathInternerMemoryUsage() const {
#if defined(SLANG_USE_THREADS)
    std::lock_guard<std::mutex> lock(allocMutex);
#endif
    // Add ~16 bytes per pathLookup entry to approximate concurrent_map bucket
    // and metadata overhead.
    return alloc.getTotalBytesAllocated() + internedPaths.size() * sizeof(std::string_view) +
           pathLookup.size() * (sizeof(std::string_view) + sizeof(PathID) + 16);
}

bool FileManager::isCached(std::string_view path) const {
    SLANG_ASSERT(!path.empty());
    if (PathID pathID = lookupPathID(path)) {
        return lookupFileEntry(pathID) != nullptr;
    }
    return false;
}

std::optional<FileEntryRef> FileManager::lookupVirtualFile(std::string_view directoryPath,
                                                           std::string_view relPath) const {
    SLANG_ASSERT(!relPath.empty());
    if (!hasVirtualFiles())
        return std::nullopt;

    auto lookupExactVirtual = [&](std::string_view p) -> std::optional<FileEntryRef> {
        PathID id = lookupPathID(p);
        if (!id)
            return std::nullopt;
        const auto* seen = lookupFileEntry(id);
        if (!seen || !seen->has_value() || !(*seen)->isVirtualFile())
            return std::nullopt;
        return **seen;
    };

    auto lookupNormalizedVirtual = [&](std::string_view p) -> std::optional<FileEntryRef> {
        if ((virtualFileFlags.load(std::memory_order_acquire) & HasNormalizedVirtualFilesBit) ==
            0) {
            return std::nullopt;
        }
        std::optional<FileEntryRef> found;
        normalizedVirtualFiles.cvisit(p, [&](const auto& item) { found = item.second; });
        return found;
    };

    SmallVector<char, 256> joinedBuf;
    std::string_view raw = relPath;
    if (!isAbsolutePath(relPath) && !directoryPath.empty()) {
        joinPathInto(directoryPath, relPath, joinedBuf);
        raw = std::string_view(joinedBuf.data(), joinedBuf.size());
    }

    // First probe exact virtual registrations, then normalize via std::filesystem::path
    // to match dot-normalized or slash-normalized virtual aliases without letting
    // physical cache entries shadow virtual files.
    if (auto exact = lookupExactVirtual(raw)) {
        return exact;
    }

    std::filesystem::path rawPath(raw);
    std::string normalized = normalizeVirtualKey(rawPath);
    if (normalized != raw) {
        if (auto norm = lookupExactVirtual(normalized)) {
            return norm;
        }
    }

    if (auto normAlias = lookupNormalizedVirtual(normalized)) {
        return normAlias;
    }

    // If a relative probe missed direct virtual lookup, also probe the
    // baseCwd-anchored key so relative directory probes match virtual files
    // registered under their absolute path.
    if (!baseCwd.empty() && !rawPath.has_root_path()) {
        std::string anchored = normalizeVirtualKey(baseCwd / std::filesystem::path(normalized));
        if (anchored != raw && anchored != normalized) {
            if (auto anchoredExact = lookupExactVirtual(anchored)) {
                return anchoredExact;
            }
            if (auto anchoredNorm = lookupNormalizedVirtual(anchored)) {
                return anchoredNorm;
            }
        }
    }

    return std::nullopt;
}

nonstd::expected<std::string, std::error_code> FileManager::canonicalizePath(
    const std::filesystem::path& path) const {
    SLANG_ASSERT(!path.empty());
    return slang::canonicalizePath(anchorToCwd(path));
}

std::string_view FileManager::getCanonicalPath(FileEntryRef file) const {
    SLANG_ASSERT(file);

    std::string_view targetPath = file.getPath();
    if (file.isVirtualFile() || targetPath == "-")
        return targetPath;

    // Key cached canonical paths by PathID rather than FileEntry so hard links
    // sharing a physical inode retain their respective canonical paths while
    // symlinks still resolve via weakly_canonical().
    PathID pathID = lookupPathID(targetPath);
    SLANG_ASSERT(pathID);
    const size_t cacheIdx = pathID.getId() - 1;

    // Fast-path: Lock-free probe of the per-PathID canonical path cache.
    if (const auto* cached = canonicalPaths.find(cacheIdx))
        return *cached;

#if defined(SLANG_USE_THREADS)
    // Single-flight coalescing via ReadShard::inFlightCanon (distinct from
    // inFlightUIDs so slow or blocking buffer loads never stall canonicalization)
    // while releasing the shard lock across weakly_canonical() syscalls.
    const size_t readIdx = getShardIndex(pathID);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightCanon.contains(pathID)) {
            readShards[readIdx].cv.wait(lock);
        }

        if (const auto* cached = canonicalPaths.find(cacheIdx))
            return *cached;

        readShards[readIdx].inFlightCanon.insert(pathID);
    }

    ScopeGuard guard([&, readIdx, pathID]() {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        readShards[readIdx].inFlightCanon.erase(pathID);
        readShards[readIdx].cv.notify_all();
    });
#endif

    auto resolvedBuf = slang::canonicalizePath(anchorToCwd(targetPath));
    // Fall back to targetPath without caching on OS canonicalization failure so
    // transient errors do not poison canonicalPaths.
    if (!resolvedBuf)
        return targetPath;

    std::string_view canonicalPath = getInternedPath(*resolvedBuf);
    SLANG_ASSERT(!canonicalPath.empty());
    return canonicalPaths.emplace(cacheIdx, canonicalPath);
}

nonstd::expected<FileEntryRef, std::error_code> FileManager::createVirtualFile(
    std::string_view path, std::string_view text) {
    SLANG_ASSERT(!path.empty());

    auto [pathID, internedPath] = internPathEntry(path);
    SLANG_ASSERT(pathID);

    if (lookupFileEntry(pathID) != nullptr) {
        return nonstd::make_unexpected(std::make_error_code(std::errc::file_exists));
    }

#if defined(SLANG_USE_THREADS)
    // Single-flight synchronization on inFlightPaths so racing createVirtualFile
    // and getFileRef calls on the same path serialize cleanly and only one wins.
    size_t readIdx = getShardIndex(pathID);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightPaths.contains(pathID)) {
            readShards[readIdx].cv.wait(lock);
        }

        if (lookupFileEntry(pathID) != nullptr) {
            return nonstd::make_unexpected(std::make_error_code(std::errc::file_exists));
        }
        readShards[readIdx].inFlightPaths.insert(pathID);
    }

    ScopeGuard guard([&, readIdx, pathID]() {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        readShards[readIdx].inFlightPaths.erase(pathID);
        readShards[readIdx].cv.notify_all();
    });
#endif

    UniqueID uid{UINT64_MAX, nextVirtualId.fetch_add(1, std::memory_order_relaxed)};
    auto modTime = std::filesystem::file_time_type();

    auto virtBuf = MemoryBuffer::createVirtual(text);
    auto cache = std::make_unique<ContentCache>(std::move(virtBuf));

    DirectoryEntryRef directoryRef;
    std::filesystem::path fsPath(path);
    std::string directoryPath = getU8Str(fsPath.parent_path());
    if (!directoryPath.empty()) {
        if (auto directoryRes = getDirectoryRef(directoryPath)) {
            directoryRef = *directoryRes;
        }
    }

    auto& shard = getUniqueShard(uid);
    FileEntry* entry = nullptr;
    {
#if defined(SLANG_USE_THREADS)
        std::unique_lock<std::shared_mutex> lock(shard.mutex);
#endif
        auto newEntry = std::make_unique<FileEntry>(
            uid, modTime, static_cast<uint64_t>(cache->buffer->getBufferSize()));
        newEntry->ownedCache = std::move(cache);
        newEntry->contentCache.store(newEntry->ownedCache.get(), std::memory_order_release);

        entry = newEntry.get();
        shard.entries.push_back(std::move(newEntry));
    }

    // Populate normalizedVirtualFiles and publish virtualFileFlags in a single
    // release RMW BEFORE caching into seenEntries so concurrent readers observing
    // the entry already see its virtual flags and normalized aliases.
    FileEntryRef ref(entry, internedPath, directoryRef);
    uint8_t newFlags = HasAnyVirtualFilesBit;

    std::string normalized = normalizeVirtualKey(fsPath);
    if (normalized != path) {
        normalizedVirtualFiles.try_emplace(normalized, ref);
        newFlags |= HasNormalizedVirtualFilesBit;
    }
    if (!baseCwd.empty() && !fsPath.has_root_path()) {
        std::string anchored = normalizeVirtualKey(baseCwd / std::filesystem::path(normalized));
        if (anchored != path && anchored != normalized) {
            normalizedVirtualFiles.try_emplace(std::move(anchored), ref);
            newFlags |= HasNormalizedVirtualFilesBit;
        }
    }

    virtualFileFlags.fetch_or(newFlags, std::memory_order_release);
    cacheFileEntry(pathID, ref);
    return ref;
}

bool FileManager::populateDirectory(DirectoryEntryRef directoryRef) {
    SLANG_ASSERT(directoryRef);

    // Double-checked locking on populateState ensures each directory is indexed
    // at most once; childNames is written before the release store to
    // populateState.
    const DirectoryEntry* entry = directoryRef.getDirectoryEntry();
    auto state = entry->populateState.load(std::memory_order_acquire);
    if (state == DirectoryEntry::PopulateState::Populated)
        return true;
    if (state == DirectoryEntry::PopulateState::Failed)
        return false;

    std::lock_guard<std::mutex> lock(entry->populateMutex);
    state = entry->populateState.load(std::memory_order_acquire);
    if (state == DirectoryEntry::PopulateState::Populated)
        return true;
    if (state == DirectoryEntry::PopulateState::Failed)
        return false;

    std::error_code ec;
    std::filesystem::directory_iterator it(anchorToCwd(directoryRef.getPath()), ec);
    if (ec) {
        entry->populateState.store(DirectoryEntry::PopulateState::Failed,
                                   std::memory_order_release);
        return false;
    }

    // Collect child filenames into a temporary flat buffer so DirectoryEntry owns its
    // own contiguous storage without interning unrelated basenames into PathID / pathLookup
    // or thrashing tlsPathCache.
    std::string flatStorage;
    std::vector<size_t> nameLengths;
    for (; !ec && it != std::filesystem::directory_iterator(); it.increment(ec)) {
        std::string filename = getU8Str(it->path().filename());
        if (!filename.empty()) {
            flatStorage.append(filename);
            nameLengths.push_back(filename.size());
        }
    }

    if (ec) {
        entry->populateState.store(DirectoryEntry::PopulateState::Failed,
                                   std::memory_order_release);
        return false;
    }

    std::unique_ptr<char[]> storage;
    std::vector<std::string_view> names;
    if (!flatStorage.empty()) {
        storage = std::make_unique<char[]>(flatStorage.size());
        std::memcpy(storage.get(), flatStorage.data(), flatStorage.size());
        names.reserve(nameLengths.size());
        size_t offset = 0;
        for (size_t len : nameLengths) {
            names.emplace_back(storage.get() + offset, len);
            offset += len;
        }
        std::ranges::sort(names, detail::PathEntryLess{});
    }

    entry->childNameStorage = std::move(storage);
    entry->childNames = std::move(names);
    entry->populateState.store(DirectoryEntry::PopulateState::Populated, std::memory_order_release);
    return true;
}

} // namespace slang
