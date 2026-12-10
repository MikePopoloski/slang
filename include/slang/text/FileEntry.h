//------------------------------------------------------------------------------
//! @file FileEntry.h
//! @brief File entry representations for FileManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <string_view>
#include <system_error>

#include "slang/text/ContentCache.h"
#include "slang/text/DirectoryEntry.h"
#include "slang/util/OS.h"
#include "slang/util/Util.h"

namespace slang {

class FileManager;

/// @brief Deduplicated physical or virtual file entity owned by FileManager.
///
/// Physical files are deduplicated by OS UniqueID (device and inode), so distinct
/// paths or symlinks targeting the same file share one FileEntry. Atomic fields
/// (`contentCache`, `bufferLoadFailed`) allow lock-free concurrent reads via
/// acquire/release ordering.
class FileEntry {
public:
    FileEntry(UniqueID uniqueId, std::filesystem::file_time_type modTime,
              uint64_t fileSize = 0) noexcept :
        uniqueId(uniqueId), modTime(modTime), fileSize(fileSize) {}
    ~FileEntry() = default;

    FileEntry(const FileEntry&) = delete;
    FileEntry& operator=(const FileEntry&) = delete;
    FileEntry(FileEntry&&) = delete;
    FileEntry& operator=(FileEntry&&) = delete;

    /// Returns the OS unique identifier (device and inode) for this file.
    UniqueID getUniqueID() const noexcept { return uniqueId; }

    /// Returns the loaded ContentCache pointer, or nullptr if not yet loaded.
    const ContentCache* getContentCache() const noexcept {
        return contentCache.load(std::memory_order_acquire);
    }

    /// Returns the loaded buffer size in bytes, or the stat size if not yet loaded.
    uint64_t getSize() const noexcept {
        const ContentCache* cache = getContentCache();
        return cache ? static_cast<uint64_t>(cache->buffer->getBufferSize()) : fileSize;
    }

    /// Returns a view of the loaded text buffer.
    ///
    /// @note Requires `isOpen()` to be true.
    std::string_view getBufferView() const {
        const ContentCache* cache = getContentCache();
        // FileEntry buffer must be loaded before querying getBufferView().
        SLANG_ASSERT(cache != nullptr);
        return cache->getBufferView();
    }

    /// Returns the file's modification timestamp.
    std::filesystem::file_time_type getModificationTime() const noexcept { return modTime; }

    /// Returns true if this entry is backed by a virtual in-memory buffer.
    bool isVirtualFile() const noexcept {
        const ContentCache* cache = getContentCache();
        return cache && cache->buffer->isVirtualFile();
    }

    /// Returns true if the file buffer is currently loaded.
    bool isOpen() const noexcept { return getContentCache() != nullptr; }

private:
    friend class FileManager;

    UniqueID uniqueId{0, 0};
    std::filesystem::file_time_type modTime;
    uint64_t fileSize = 0;

    // Records a permanent buffer load failure (e.g. EACCES) after a successful stat
    // so repeat requests do not re-probe disk. FileManager serializes writes under its
    // ReadShard single-flight state and writes bufferLoadError before release-storing
    // bufferLoadFailed = true; readers must acquire-load bufferLoadFailed before reading
    // bufferLoadError.
    mutable std::atomic<bool> bufferLoadFailed{false};
    mutable std::error_code bufferLoadError;

    // Atomic view of ownedCache once loaded. FileManager serializes population under its
    // ReadShard single-flight state (or at virtual-file creation) and assigns ownedCache
    // before release-storing contentCache; ownedCache is never reset or reassigned after
    // publication.
    mutable std::atomic<const ContentCache*> contentCache{nullptr};
    mutable std::unique_ptr<ContentCache> ownedCache;
};

/// @brief Lightweight value handle pairing a FileEntry with the path used to open it.
///
/// Allows multiple include spellings or symlinks referring to the same physical file
/// to share one FileEntry while retaining each caller's requested path for diagnostics.
class FileEntryRef {
public:
    FileEntryRef() = default;
    FileEntryRef(not_null<const FileEntry*> entry, std::string_view requestedPath,
                 DirectoryEntryRef directoryRef = {}) :
        entry(entry), requestedPath(requestedPath), directoryRef(directoryRef) {}

    const FileEntry* getFileEntry() const noexcept { return entry; }

    const FileEntry* operator->() const {
        SLANG_ASSERT(entry != nullptr);
        return entry;
    }

    explicit operator bool() const noexcept { return entry != nullptr; }

    /// Returns the path string used when opening or registering this file.
    std::string_view getPath() const {
        SLANG_ASSERT(entry != nullptr);
        return requestedPath;
    }

    /// Returns the parent directory for this handle's requested path, or an empty
    /// DirectoryEntryRef if unavailable (for example, for virtual files or bare paths).
    DirectoryEntryRef getDirectory() const {
        SLANG_ASSERT(entry != nullptr);
        return directoryRef;
    }

    /// Returns the loaded buffer size in bytes, or the stat size if unloaded.
    uint64_t getSize() const {
        SLANG_ASSERT(entry != nullptr);
        return entry->getSize();
    }

    /// Returns a view of the loaded text buffer.
    ///
    /// @note Requires `isOpen()` to be true.
    std::string_view getBufferView() const {
        SLANG_ASSERT(entry != nullptr);
        return entry->getBufferView();
    }

    /// Returns true if the underlying entry is a virtual file.
    bool isVirtualFile() const {
        SLANG_ASSERT(entry != nullptr);
        return entry->isVirtualFile();
    }

    /// Returns true if the underlying file buffer is loaded.
    bool isOpen() const {
        SLANG_ASSERT(entry != nullptr);
        return entry->isOpen();
    }

private:
    const FileEntry* entry = nullptr;
    std::string_view requestedPath;
    DirectoryEntryRef directoryRef;
};

} // namespace slang
