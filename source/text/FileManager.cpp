//------------------------------------------------------------------------------
//! @file FileManager.cpp
//! @brief Sharded file manager and buffer allocation implementation
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------

#include "slang/text/FileManager.h"

#include <array>
#include <atomic>
#include <cctype>
#include <cstdint>
#include <cstring>
#include <filesystem>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <string>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <expected.hpp>
#include <string_view>
#include <system_error>
#include <utility>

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

#if defined(SLANG_USE_THREADS)
namespace {

struct TlsPathCacheEntry {
    uint64_t fmInstanceId = 0;
    size_t hash = 0;
    std::string_view interned;
    PathID id;
};

constexpr size_t TlsPathCacheSize = 64;
thread_local std::array<TlsPathCacheEntry, TlsPathCacheSize> tlsPathCache{};

} // namespace
#endif

FileManager::FileManager(size_t numShards_) {
#if defined(SLANG_USE_THREADS)
    static std::atomic<uint64_t> nextInstanceId{1};
    instanceId = nextInstanceId.fetch_add(1, std::memory_order_relaxed);
    numShards = numShards_ == 0
                    ? std::max(size_t(1), size_t(std::thread::hardware_concurrency()) * 2)
                    : numShards_;
#else
    SLANG_ASSERT(numShards_ <= 1 && "Threads are disabled; numShards must be <= 1");
    (void)numShards_;
    numShards = 1;
#endif
    std::error_code cwdEc;
    this->baseCwd = std::filesystem::current_path(cwdEc);
    if (cwdEc)
        this->baseCwd.clear();
    uniqueShards = std::make_unique<UniqueShard[]>(numShards);
    readShards = std::make_unique<ReadShard[]>(numShards);
    internedPaths = std::make_unique<SegmentedVector<std::string_view, 1024>>();
}

FileManager::~FileManager() {
#if defined(SLANG_USE_THREADS)
    for (auto& slot : tlsPathCache) {
        if (slot.fmInstanceId == instanceId) {
            slot = {};
        }
    }
#endif
}

size_t FileManager::getShardIndex(PathID path) const {
    SLANG_ASSERT(path);
    if (!path)
        return 0;
    return (path.getId() - 1) % numShards;
}

size_t FileManager::getShardIndex(UniqueID uid) const {
    return hash<UniqueID>{}(uid) % numShards;
}

std::optional<nonstd::expected<FileEntryRef, std::error_code>> FileManager::lookupFileEntry(
    PathID path) const {
    SLANG_ASSERT(path);
    if (!path)
        return std::nullopt;
    if (const auto* entry = seenEntries.find(path.getId() - 1)) {
        return *entry;
    }
    return std::nullopt;
}

void FileManager::cacheFileEntry(PathID path,
                                 nonstd::expected<FileEntryRef, std::error_code> entry) {
    SLANG_ASSERT(path);
    if (!path)
        return;
    seenEntries.emplace(path.getId() - 1, std::move(entry));
}

nonstd::expected<const char*, std::error_code> FileManager::loadBufferInternal(
    FileEntry* entry, std::string_view path) {
    if (!entry || path.empty()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }

    // Fast-path: Check if the buffer is already loaded or permanently failed.
    ContentCache* existingCache = entry->getContentCache();
    if (existingCache && existingCache->buffer) {
        return existingCache->buffer->getBufferStart();
    }
    if (entry->bufferLoadFailed.load(std::memory_order_acquire)) {
        return nonstd::unexpected(entry->bufferLoadError);
    }

    // Single-flight read coalescing: Prevent multiple threads from
    // opening/mapping the same UniqueID concurrently.
    size_t readIdx = getShardIndex(entry->uniqueId);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightUIDs.contains(entry->uniqueId)) {
            readShards[readIdx].cv.wait(lock);
        }

        // Re-check after waking: another thread may have finished or failed.
        existingCache = entry->getContentCache();
        if (existingCache && existingCache->buffer) {
            return existingCache->buffer->getBufferStart();
        }
        if (entry->bufferLoadFailed.load(std::memory_order_acquire)) {
            return nonstd::unexpected(entry->bufferLoadError);
        }
        readShards[readIdx].inFlightUIDs.insert(entry->uniqueId);
    }

    // Ensure inFlightUIDs entry is removed and waiting threads are notified upon
    // exit.
    ScopeGuard guard([&, readIdx]() {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        readShards[readIdx].inFlightUIDs.erase(entry->uniqueId);
        readShards[readIdx].cv.notify_all();
    });

    // Map or read physical file from disk via OS::mapFile.
    auto bufRes = MemoryBuffer::mapFile(std::filesystem::path(path),
                                        filesVolatile.load(std::memory_order_acquire));
    if (!bufRes) {
        entry->bufferLoadError = bufRes.error();
        entry->bufferLoadFailed.store(true, std::memory_order_release);
        return nonstd::unexpected(bufRes.error());
    }

    // Construct ContentCache and publish raw pointer via release store to
    // contentCache atomic.
    auto cache = std::make_unique<ContentCache>(std::move(*bufRes));
    const char* start = cache->buffer->getBufferStart();
    entry->ownedCache = std::move(cache);
    entry->contentCache.store(entry->ownedCache.get(), std::memory_order_release);

    return start;
}

nonstd::expected<FileEntryRef, std::error_code> FileManager::getFileRef(std::string_view path,
                                                                        bool loadBuffer) {
    if (path.empty()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }

    // Trade the transient/temporary input path for a 32-bit PathID and a stable
    // interned string_view pointer in the path registry.
    auto pathIDRes = internPath(path);
    if (!pathIDRes) {
        return nonstd::unexpected(pathIDRes.error());
    }
    PathID pathID = *pathIDRes;
    std::string_view pathView = getInternedPath(pathID);

    // 1. Fast-path: Check the lock-free seenEntries table.
    if (auto seen = lookupFileEntry(pathID)) {
        if (!seen->has_value()) {
            return nonstd::unexpected(seen->error());
        }
        FileEntryRef ref = **seen;
        if (loadBuffer && ref.getBuffer() == nullptr) {
            auto bufRes = loadBufferInternal(ref.getFileEntry(), ref.getPath());
            if (!bufRes.has_value()) {
                return nonstd::unexpected(bufRes.error());
            }
        }
        return ref;
    }

    // 2. Single-flight read coalescing: Wait if another thread is currently
    // processing pathID.
    size_t readIdx = getShardIndex(pathID);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightPaths.contains(pathID)) {
            readShards[readIdx].cv.wait(lock);
        }

        if (auto seen = lookupFileEntry(pathID)) {
            if (!seen->has_value()) {
                return nonstd::unexpected(seen->error());
            }
            FileEntryRef ref = **seen;
            if (loadBuffer && ref.getBuffer() == nullptr) {
                lock.unlock();
                auto bufRes = loadBufferInternal(ref.getFileEntry(), ref.getPath());
                if (!bufRes.has_value()) {
                    return nonstd::unexpected(bufRes.error());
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

    FileStatus status{};
    DirectoryEntryRef dirRef;
    if (pathView != "-") {
        std::string pathStr(pathView);
        std::filesystem::path fsPath(pathStr);
        auto ec = OS::getFileStatus(fsPath, status);
        if (ec) {
            cacheFileEntry(pathID, nonstd::unexpected(ec));
            return nonstd::unexpected(ec);
        }
        if (status.isDirectory) {
            auto dirEc = std::make_error_code(std::errc::is_a_directory);
            cacheFileEntry(pathID, nonstd::unexpected(dirEc));
            return nonstd::unexpected(dirEc);
        }

        std::string_view dirPath = split(pathView).first;
        if (!dirPath.empty()) {
            if (auto dirRes = getDirectoryRef(dirPath)) {
                dirRef = *dirRes;
            }
        }
    }

    // Deduplicate regular physical files by OS UniqueID; assign synthetic IDs to
    // stdin ("-"), FIFOs, pipes, and non-regular devices so streams never
    // collide on (0, 0) or shared dummy inodes.
    const bool deduplicateByUID = pathView != "-" && status.isRegular &&
                                  (status.uniqueId.device != 0 || status.uniqueId.inode != 0);
    UniqueID entryId = deduplicateByUID
                           ? status.uniqueId
                           : UniqueID{UINT64_MAX,
                                      nextVirtualId.fetch_add(1, std::memory_order_relaxed)};

    size_t uniqueIdx = getShardIndex(entryId);
    FileEntry* entry = nullptr;
    {
        std::unique_lock<std::shared_mutex> lock(uniqueShards[uniqueIdx].mutex);
        if (deduplicateByUID) {
            auto it = uniqueShards[uniqueIdx].map.find(entryId);
            if (it != uniqueShards[uniqueIdx].map.end()) {
                entry = it->second;
                if (dirRef) {
                    const DirectoryEntry* expectedNull = nullptr;
                    entry->dir.compare_exchange_strong(expectedNull, dirRef.getDirEntry(),
                                                       std::memory_order_release,
                                                       std::memory_order_relaxed);
                }
            }
        }
        if (!entry) {
            auto newEntry = std::make_unique<FileEntry>(entryId, status.modTime, status.fileSize,
                                                        dirRef.getDirEntry());
            entry = newEntry.get();
            uniqueShards[uniqueIdx].map[entryId] = entry;
            uniqueShards[uniqueIdx].entries.push_back(std::move(newEntry));
        }
    }

    FileEntryRef ref(entry, pathView, dirRef);
    if (loadBuffer && ref.getBuffer() == nullptr) {
        auto bufRes = loadBufferInternal(entry, pathView);
        if (!bufRes.has_value()) {
            auto err = nonstd::unexpected(bufRes.error());
            cacheFileEntry(pathID, err);
            return err;
        }
    }

    cacheFileEntry(pathID, ref);
    return ref;
}

nonstd::expected<DirectoryEntryRef, std::error_code> FileManager::getDirectoryRef(
    std::string_view path) {
    if (path.empty()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }

    std::optional<nonstd::expected<DirectoryEntryRef, std::error_code>> cached;
    auto extractCached = [&](const auto& item) {
        if (item.second.has_value()) {
            cached = DirectoryEntryRef(item.second->get());
        }
        else {
            cached = nonstd::unexpected(item.second.error());
        }
    };

    // Fast-path: Check concurrent directory cache before querying the OS.
    if (directories.cvisit(path, extractCached) && cached.has_value()) {
        return *cached;
    }

    // Intern the directory path to obtain a stable string_view key in the path
    // interner pool that outlives the caller's transient path.
    auto pathIDRes = internPath(path);
    if (!pathIDRes) {
        return nonstd::unexpected(pathIDRes.error());
    }
    std::string_view pathView = getInternedPath(*pathIDRes);

    std::error_code ec;
    std::filesystem::path fsPath(pathView);
    if (!std::filesystem::is_directory(fsPath, ec) || ec) {
        auto err = ec ? ec : std::make_error_code(std::errc::not_a_directory);
        if (!directories.emplace(pathView, nonstd::unexpected(err))) {
            directories.cvisit(pathView, extractCached);
            if (cached.has_value())
                return *cached;
        }
        return nonstd::unexpected(err);
    }

    auto newDir = std::make_unique<DirectoryEntry>(pathView);
    DirectoryEntry* dirPtr = newDir.get();
    if (!directories.emplace(pathView, std::move(newDir))) {
        directories.cvisit(pathView, extractCached);
        if (cached.has_value())
            return *cached;
    }
    return DirectoryEntryRef(dirPtr);
}

nonstd::expected<const char*, std::error_code> FileManager::getBufferForFile(
    FileEntryRef entryRef) {
    if (!entryRef || !entryRef.getFileEntry()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }
    return loadBufferInternal(entryRef.getFileEntry(), entryRef.getPath());
}

size_t FileManager::getTotalAllocatedBytes() const {
    size_t total = 0;
    for (size_t i = 0; i < numShards; ++i) {
        std::shared_lock<std::shared_mutex> lock(uniqueShards[i].mutex);
        for (const auto& entryPtr : uniqueShards[i].entries) {
            if (ContentCache* cache = entryPtr->getContentCache()) {
                if (cache->buffer) {
                    total += cache->buffer->getAllocatedSize();
                }
            }
        }
    }
    return total;
}

void FileManager::evictAllPhysicalPages() {
    for (size_t i = 0; i < numShards; ++i) {
        std::shared_lock<std::shared_mutex> lock(uniqueShards[i].mutex);
        for (const auto& entryPtr : uniqueShards[i].entries) {
            if (ContentCache* cache = entryPtr->getContentCache()) {
                if (cache->buffer) {
                    cache->buffer->evictPhysicalPages();
                }
            }
        }
    }
}

nonstd::expected<PathID, std::error_code> FileManager::internPath(std::string_view s) const {
    if (s.empty()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }

#if defined(SLANG_USE_THREADS)
    // Fast-path 0: Thread-local direct-mapped path cache.
    const size_t h = static_cast<size_t>(hash<std::string_view>{}(s));
    auto& tlsSlot = tlsPathCache[h & (TlsPathCacheSize - 1)];
    if (tlsSlot.fmInstanceId == instanceId && tlsSlot.hash == h && tlsSlot.interned == s) {
        return tlsSlot.id;
    }
#endif

    // Fast-path 1: Concurrent bucket-locked lookup via concurrent_map::cvisit.
    {
        std::string_view foundInterned;
        PathID foundId;
        bool found = pathLookup.cvisit(s, [&](auto& item) {
            foundInterned = item.first;
            foundId = item.second;
        });
        if (found) {
#if defined(SLANG_USE_THREADS)
            tlsSlot = {instanceId, h, foundInterned, foundId};
#endif
            return foundId;
        }
    }

    // Slow-path: Acquire lock for allocation and interning.
    std::lock_guard<std::mutex> lock(allocMutex);

    // Re-check after acquiring allocMutex to handle concurrent races.
    std::string_view foundInterned;
    PathID foundId;
    bool found = pathLookup.cvisit(s, [&](auto& item) {
        foundInterned = item.first;
        foundId = item.second;
    });
    if (found) {
#if defined(SLANG_USE_THREADS)
        tlsSlot = {instanceId, h, foundInterned, foundId};
#endif
        return foundId;
    }

    // Allocate permanent string buffer in BumpAllocator (with null terminator).
    char* buf = reinterpret_cast<char*>(alloc.allocate(s.size() + 1, 1));
    std::memcpy(buf, s.data(), s.size());
    buf[s.size()] = '\0';

    std::string_view interned(buf, s.size());
    auto [idx, _] = internedPaths->emplace_back_indexed(interned);
    PathID id(static_cast<uint32_t>(idx + 1));
    pathLookup.emplace(interned, id);
#if defined(SLANG_USE_THREADS)
    tlsSlot = {instanceId, h, interned, id};
#endif
    return id;
}

nonstd::expected<PathID, std::error_code> FileManager::getPathID(std::string_view s) const {
    if (s.empty()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }
#if defined(SLANG_USE_THREADS)
    const size_t h = static_cast<size_t>(hash<std::string_view>{}(s));
    auto& tlsSlot = tlsPathCache[h & (TlsPathCacheSize - 1)];
    if (tlsSlot.fmInstanceId == instanceId && tlsSlot.hash == h && tlsSlot.interned == s) {
        return tlsSlot.id;
    }
#endif

    std::string_view foundInterned;
    PathID foundId;
    bool found = pathLookup.cvisit(s, [&](auto& item) {
        foundInterned = item.first;
        foundId = item.second;
    });
    if (found) {
#if defined(SLANG_USE_THREADS)
        tlsSlot = {instanceId, h, foundInterned, foundId};
#endif
        return foundId;
    }
    return nonstd::unexpected(std::make_error_code(std::errc::no_such_file_or_directory));
}

std::string_view FileManager::getInternedPath(PathID id) const {
    uint32_t idx = id.getId();
    if (idx == 0 || !internedPaths)
        return {};
    if (const auto* view = internedPaths->find(idx - 1)) {
        return *view;
    }
    return {};
}

size_t FileManager::getPathInternerMemoryUsage() const {
    std::lock_guard<std::mutex> lock(allocMutex);
    return alloc.getTotalBytesAllocated() +
           (internedPaths ? internedPaths->size() * sizeof(std::string_view) : 0) +
           pathLookup.size() * (sizeof(std::string_view) + sizeof(PathID) + 16);
}

bool FileManager::isCached(std::string_view path) const {
    if (path.empty())
        return false;
    if (auto pathID = getPathID(path); pathID.has_value()) {
        return lookupFileEntry(*pathID).has_value();
    }
    return false;
}

namespace {

bool hasDotPathSegment(std::string_view p, bool windowsPaths = kDefaultWindowsPaths) {
    if (windowsPaths && p.size() >= 2 && p[1] == ':' &&
        std::isalpha(static_cast<unsigned char>(p[0]))) {
        p.remove_prefix(2);
    }
    auto isSep = [windowsPaths](char c) { return c == '/' || (windowsPaths && c == '\\'); };
    size_t pos = 0;
    while ((pos = p.find('.', pos)) != std::string_view::npos) {
        if (pos == 0 || isSep(p[pos - 1])) {
            size_t end = pos + 1;
            if (end < p.size() && p[end] == '.') {
                ++end;
            }
            if (end == p.size() || isSep(p[end])) {
                return true;
            }
        }
        ++pos;
    }
    return false;
}

bool needsVirtualNormalization(std::string_view p, bool windowsPaths = kDefaultWindowsPaths) {
    if (windowsPaths && p.find('\\') != std::string_view::npos) {
        return true;
    }
    if (hasDotPathSegment(p, windowsPaths)) {
        return true;
    }
    const bool isUnc = windowsPaths && p.size() >= 2 && p[0] == '/' && p[1] == '/' &&
                       (p.size() == 2 || p[2] != '/');
    if (p.find("//", isUnc ? 2 : 0) != std::string_view::npos) {
        return true;
    }
    if (p.size() > 1 && p.back() == '/') {
        if (isUnc && p.size() == 2)
            return false;
        if (windowsPaths && p.size() == 3 && p[1] == ':' &&
            std::isalpha(static_cast<unsigned char>(p[0]))) {
            return false;
        }
        return true;
    }
    return false;
}

} // namespace

std::optional<FileEntryRef> FileManager::lookupCachedFile(std::string_view dir,
                                                          std::string_view relPath) const {
    if (relPath.empty())
        return std::nullopt;

    auto lookupExact = [&](std::string_view p) -> std::optional<FileEntryRef> {
        auto idRes = getPathID(p);
        if (!idRes)
            return std::nullopt;
        auto seen = lookupFileEntry(*idRes);
        if (!seen || !seen->has_value())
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

    std::string joined;
    std::string_view raw = relPath;
    if (!isAbsolute(relPath) && !dir.empty()) {
        joined = join(dir, relPath);
        raw = joined;
    }

    if (auto exact = lookupExact(raw)) {
        return exact;
    }

    if (needsVirtualNormalization(raw)) {
        std::string normalized(raw);
        removeDotPaths(normalized);
        if (normalized != raw) {
            if (auto norm = lookupExact(normalized); norm && norm->isVirtualFile()) {
                return norm;
            }
            return lookupNormalizedVirtual(normalized);
        }
    }

    return lookupNormalizedVirtual(raw);
}

namespace {

#if defined(_WIN32)
bool sameWindowsRootName(const std::filesystem::path& a, const std::filesystem::path& b) {
    auto normalize = [](wchar_t ch) -> wchar_t {
        if (ch == L'/')
            return L'\\';
        if (ch >= L'A' && ch <= L'Z') {
            return static_cast<wchar_t>(ch - L'A' + L'a');
        }
        return ch;
    };
    const auto rootA = a.root_name();
    const auto rootB = b.root_name();
    const auto& ra = rootA.native();
    const auto& rb = rootB.native();
    if (ra.size() != rb.size())
        return false;
    for (size_t i = 0; i < ra.size(); ++i) {
        if (normalize(ra[i]) != normalize(rb[i]))
            return false;
    }
    return true;
}
#endif

std::string canonicalizePhysicalPath(std::string_view targetPath,
                                     const std::filesystem::path& baseCwd, bool& ok) {
    ok = false;
    std::error_code ec;
    std::filesystem::path fsPath(targetPath);
    if (!fsPath.is_absolute() && !baseCwd.empty()) {
        fsPath = baseCwd / fsPath;
    }
    auto canon = std::filesystem::weakly_canonical(fsPath, ec);
    if (ec)
        return {};
#if defined(_WIN32)
    // Preserve subst drive roots when canonicalization changes root_name()
    // (matches Clang FileManager::getCanonicalName).
    std::error_code absEc;
    auto absPath = std::filesystem::absolute(fsPath, absEc);
    if (!absEc && !sameWindowsRootName(canon, absPath)) {
        canon = absPath.lexically_normal();
    }
#endif
    ok = true;
    return getU8Str(canon);
}

} // namespace

std::string_view FileManager::getCanonicalName(FileEntryRef file) const {
    if (!file || !file.getFileEntry())
        return "";
    FileEntry* entry = file.getFileEntry();

    // Fast-path: Lock-free atomic acquire load of cached realPath pointer.
    const char* cached = entry->realPath.load(std::memory_order_acquire);
    if (cached) {
        return std::string_view(cached);
    }

    // Virtual in-memory files and stdin ("-") keep their assigned path rather
    // than resolving against disk.
    std::string_view targetPath = file.getPath();
    std::string resolvedBuf;
    if (!entry->isVirtual && targetPath != "-") {
        bool ok = false;
        resolvedBuf = canonicalizePhysicalPath(targetPath, baseCwd, ok);
        if (ok) {
            targetPath = resolvedBuf;
        }
    }

    auto canonIdRes = internPath(targetPath);
    if (!canonIdRes)
        return "";
    std::string_view canonView = getInternedPath(*canonIdRes);

    // Store interned const char* pointer into realPath with release semantics.
    entry->realPath.store(canonView.data(), std::memory_order_release);
    return canonView;
}

std::string_view FileManager::getCanonicalName(DirectoryEntryRef dir) const {
    if (!dir || !dir.getDirEntry())
        return "";
    const DirectoryEntry* entry = dir.getDirEntry();

    // Fast-path: Lock-free atomic acquire load of cached realPath pointer.
    const char* cached = entry->realPath.load(std::memory_order_acquire);
    if (cached) {
        return std::string_view(cached);
    }

    std::string_view targetPath = dir.getName();
    bool ok = false;
    std::string resolvedBuf = canonicalizePhysicalPath(targetPath, baseCwd, ok);
    if (ok) {
        targetPath = resolvedBuf;
    }

    auto canonIdRes = internPath(targetPath);
    if (!canonIdRes)
        return "";
    std::string_view canonView = getInternedPath(*canonIdRes);

    // Store interned const char* pointer into realPath with release semantics.
    entry->realPath.store(canonView.data(), std::memory_order_release);
    return canonView;
}

template<typename MakeBufferFn>
nonstd::expected<FileEntryRef, std::error_code> FileManager::createVirtualFileImpl(
    std::string_view path, MakeBufferFn&& makeBuffer) {
    if (path.empty()) {
        return nonstd::unexpected(std::make_error_code(std::errc::invalid_argument));
    }
    auto pathIDRes = internPath(path);
    if (!pathIDRes) {
        return nonstd::unexpected(pathIDRes.error());
    }
    PathID pathID = *pathIDRes;

    if (lookupFileEntry(pathID).has_value()) {
        return nonstd::unexpected(std::make_error_code(std::errc::file_exists));
    }

    // Single-flight synchronization on inFlightPaths so racing createVirtualFile
    // and getFileRef calls on the same path serialize cleanly and only one wins.
    size_t readIdx = getShardIndex(pathID);
    {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        while (readShards[readIdx].inFlightPaths.contains(pathID)) {
            readShards[readIdx].cv.wait(lock);
        }

        if (lookupFileEntry(pathID).has_value()) {
            return nonstd::unexpected(std::make_error_code(std::errc::file_exists));
        }
        readShards[readIdx].inFlightPaths.insert(pathID);
    }

    ScopeGuard guard([&, readIdx, pathID]() {
        std::unique_lock<std::mutex> lock(readShards[readIdx].mutex);
        readShards[readIdx].inFlightPaths.erase(pathID);
        readShards[readIdx].cv.notify_all();
    });

    UniqueID uid{UINT64_MAX, nextVirtualId.fetch_add(1, std::memory_order_relaxed)};
    auto modTime = std::filesystem::file_time_type();

    auto virtBuf = makeBuffer();
    auto cache = std::make_unique<ContentCache>(std::move(virtBuf));

    DirectoryEntryRef dirRef;
    std::string_view dirPath = split(path).first;
    if (!dirPath.empty()) {
        if (auto dirRes = getDirectoryRef(dirPath)) {
            dirRef = *dirRes;
        }
    }

    size_t uniqueIdx = getShardIndex(uid);
    FileEntry* entry = nullptr;
    {
        std::unique_lock<std::shared_mutex> lock(uniqueShards[uniqueIdx].mutex);
        auto newEntry = std::make_unique<FileEntry>(
            uid, modTime, cache->buffer ? cache->buffer->getBufferSize() : 0, dirRef.getDirEntry());
        newEntry->isVirtual = true;
        newEntry->ownedCache = std::move(cache);
        newEntry->contentCache.store(newEntry->ownedCache.get(), std::memory_order_release);

        entry = newEntry.get();
        uniqueShards[uniqueIdx].map[uid] = entry;
        uniqueShards[uniqueIdx].entries.push_back(std::move(newEntry));
    }

    FileEntryRef ref(entry, getInternedPath(pathID), dirRef);
    uint8_t newFlags = HasAnyVirtualFilesBit;
    if (!dirPath.empty()) {
        newFlags |= HasDirVirtualFilesBit;
    }
    virtualFileFlags.fetch_or(newFlags, std::memory_order_release);
    if (needsVirtualNormalization(path)) {
        std::string normalized(path);
        removeDotPaths(normalized);
        if (normalized != path) {
            normalizedVirtualFiles.try_emplace(std::move(normalized), ref);
            virtualFileFlags.fetch_or(HasNormalizedVirtualFilesBit, std::memory_order_release);
        }
    }
    cacheFileEntry(pathID, ref);
    return ref;
}

nonstd::expected<FileEntryRef, std::error_code> FileManager::createVirtualFile(
    std::string_view path, SmallVector<char>&& buffer) {
    return createVirtualFileImpl(path,
                                 [&]() { return MemoryBuffer::createVirtual(std::move(buffer)); });
}

nonstd::expected<FileEntryRef, std::error_code> FileManager::createVirtualFile(
    std::string_view path, std::string_view text) {
    return createVirtualFileImpl(path, [&]() { return MemoryBuffer::createVirtual(text); });
}

std::error_code FileManager::populateDirectory(DirectoryEntryRef dirRef) {
    if (!dirRef || !dirRef.getDirEntry()) {
        return std::make_error_code(std::errc::invalid_argument);
    }
    DirectoryEntry* entry = const_cast<DirectoryEntry*>(dirRef.getDirEntry());
    auto state = entry->populateState.load(std::memory_order_acquire);
    if (state == DirectoryEntry::PopulateState::Populated)
        return {};
    if (state == DirectoryEntry::PopulateState::Failed)
        return entry->populateError;

    std::lock_guard<std::mutex> lock(entry->populateMutex);
    state = entry->populateState.load(std::memory_order_acquire);
    if (state == DirectoryEntry::PopulateState::Populated)
        return {};
    if (state == DirectoryEntry::PopulateState::Failed)
        return entry->populateError;

    std::error_code ec;
    std::filesystem::directory_iterator it(entry->path, ec);
    if (ec) {
        entry->populateError = ec;
        entry->populateState.store(DirectoryEntry::PopulateState::Failed,
                                   std::memory_order_release);
        return ec;
    }

    std::vector<std::string_view> names;
    for (; !ec && it != std::filesystem::directory_iterator(); it.increment(ec)) {
        std::string filename = getU8Str(it->path().filename());
        auto nameIDRes = internPath(filename);
        if (nameIDRes) {
            names.push_back(getInternedPath(*nameIDRes));
        }
    }
    if (ec) {
        entry->populateError = ec;
        entry->populateState.store(DirectoryEntry::PopulateState::Failed,
                                   std::memory_order_release);
        return ec;
    }

    std::ranges::sort(names, detail::PathEntryLess{});
    entry->containedPaths = std::move(names);
    entry->populateState.store(DirectoryEntry::PopulateState::Populated, std::memory_order_release);
    return {};
}

} // namespace slang
