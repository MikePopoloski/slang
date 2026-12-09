//------------------------------------------------------------------------------
//! @file FileEntry.h
//! @brief File entry representations for FileManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <filesystem>
#include <memory>
#include <string_view>
#include <system_error>

#include "slang/slang_export.h"
#include "slang/text/ContentCache.h"
#include "slang/text/DirectoryEntry.h"
#include "slang/util/OS.h"
#include "slang/util/Util.h"

namespace slang {

class FileManager;

/// @brief Represents a cached, deduplicated physical or virtual file entity
/// owned by FileManager.
///
/// `FileEntry` represents the single underlying physical file (deduplicated by
/// OS device and inode numbers, i.e., `slang::UniqueID`) or a virtual in-memory
/// file buffer created programmatically.
///
/// ### Differentiating FileEntry vs FileEntryRef
/// - **FileEntry**: Heavyweight, unique file entity owned exclusively by
/// `FileManager` (stored in
///   `FileManager::uniqueShards`). It manages the underlying file metadata
///   (`uniqueId`, `modTime`), parent `DirectoryEntry`, lazy canonical path
///   (`realPath`), and the loaded `ContentCache`.
/// - **FileEntryRef**: Lightweight, 32-byte value handle storing a `FileEntry*`
/// along with a caller's
///   specific `requestedPath` (e.g. `"foo/bar.h"` vs `"../bar.h"`) and
///   `DirectoryEntryRef`. This allows different include paths or relative paths
///   referring to the same underlying file to share a single `FileEntry` while
///   retaining their distinct path representations for diagnostic and
///   line-directive reporting.
///
/// ### Thread Safety and Concurrency Guarantees
/// - **Thread-Safe Atomic Access**: `realPath` (`std::atomic<const char*>`) and
/// `contentCache`
///   (`std::atomic<ContentCache*>`) are accessed concurrently by multiple
///   reader threads using acquire/release semantics without mutex locking.
/// - **Write Synchronization**: Initial creation and insertion into
/// `FileManager::uniqueShards` is
///   guarded by sharded mutexes. Subsequent buffer loading is coalesced via
///   single-flight wait loops in `FileManager::loadBufferInternal`.
///
/// ### Memory Ownership Semantics
/// - **Owned by FileManager**: `FileManager` owns `FileEntry` via
/// `std::unique_ptr<FileEntry>`.
/// - **Content Cache Ownership**: `ownedCache`
/// (`std::unique_ptr<ContentCache>`) owns the buffer and
///   line-break offset table. `contentCache` is an atomic raw pointer pointing
///   to `ownedCache.get()`, allowing lock-free acquire loads by reader threads
///   while `ownedCache` handles deletion.
/// - **Parent Directory View**: `dir` is a raw pointer to a `DirectoryEntry`
/// owned by `FileManager`.
struct SLANG_EXPORT FileEntry {
    /// OS filesystem unique ID (device and inode numbers from stat, or virtual ID
    /// pair).
    UniqueID uniqueId{0, 0};

    /// Last modification timestamp on disk at the time of stat.
    std::filesystem::file_time_type modTime;

    /// Size of the file in bytes retrieved during stat.
    size_t fileSize = 0;

    /// True if this entry was created in-memory rather than loaded from disk.
    bool isVirtual = false;

    /// Pointer to parent directory entry owned by FileManager (nullptr if root or
    /// untracked).
    std::atomic<const DirectoryEntry*> dir{nullptr};

    /// Tracks permanent initial buffer load failure (e.g., EACCES) when stat
    /// succeeded so repeat requests do not repeatedly probe disk.
    mutable std::atomic<bool> bufferLoadFailed{false};
    mutable std::error_code bufferLoadError;

    /// @brief Cached OS canonical/absolute path string pointer (populated lazily
    /// on getCanonicalName request).
    ///
    /// Points to a null-terminated interned string in FileManager's path
    /// registry. Storing a 64-bit raw pointer allows lock-free 1-cycle atomic
    /// acquire/release loads without needing a reference to the underlying
    /// FileManager.
    mutable std::atomic<const char*> realPath{nullptr};

    /// @brief Atomic acquire/release pointer to loaded ContentCache.
    ///
    /// Points to `ownedCache.get()` once buffer loading completes. Readers fetch
    /// this pointer lock-free using `std::memory_order_acquire`.
    mutable std::atomic<ContentCache*> contentCache{nullptr};

    /// Owns the ContentCache allocation for lifetime management.
    mutable std::unique_ptr<ContentCache> ownedCache;

    FileEntry() = default;

    /// Constructs a FileEntry with the given unique ID, modification time,
    /// file size, and optional parent directory.
    FileEntry(UniqueID uniqueId, std::filesystem::file_time_type modTime, size_t fileSize = 0,
              const DirectoryEntry* dir = nullptr);

    ~FileEntry() = default;

    FileEntry(const FileEntry&) = delete;
    FileEntry& operator=(const FileEntry&) = delete;
    FileEntry(FileEntry&&) = delete;
    FileEntry& operator=(FileEntry&&) = delete;

    /// Returns the unique OS filesystem ID or virtual ID of this file.
    UniqueID getUniqueID() const { return uniqueId; }

    /// Returns a DirectoryEntryRef handle to the parent directory.
    DirectoryEntryRef getDir() const {
        return DirectoryEntryRef(dir.load(std::memory_order_acquire));
    }

    /// Returns the cached canonical/real path string view for this file, or empty
    /// view if not yet resolved.
    std::string_view getRealPath() const;

    /// Returns the loaded ContentCache pointer via an acquire atomic load, or
    /// nullptr if not yet loaded.
    ContentCache* getContentCache() const { return contentCache.load(std::memory_order_acquire); }

    /// Returns a pointer to the start of the file text buffer, or nullptr if not
    /// loaded.
    const char* getBuffer() const;

    /// Returns the size in bytes of the file text buffer if loaded, or on-disk
    /// size if not yet loaded.
    size_t getSize() const;

    /// Returns a string_view of the loaded file text buffer, or empty view if not
    /// loaded.
    std::string_view getBufferView() const;

    /// Returns a string_view of the loaded file text buffer including its
    /// trailing null byte, or empty view if not loaded.
    std::string_view getBufferViewWithNull() const;

    /// Returns the modification timestamp of the file.
    std::filesystem::file_time_type getModificationTime() const { return modTime; }

    /// Returns true if this entry is a virtual in-memory file.
    bool isVirtualFile() const { return isVirtual; }

    /// Returns true if the file buffer is currently loaded into memory.
    bool isOpen() const;
};

/// @brief Lightweight reference handle around a cached FileEntry pointer,
/// requested path alias, and parent DirectoryEntryRef.
///
/// `FileEntryRef` is the primary value-type handle passed through `FileManager`
/// and `SourceManager`. It encapsulates:
/// 1. `entry` (8-byte pointer): Points to the deduplicated physical/virtual
/// `FileEntry`.
/// 2. `requestedPath` (16-byte string_view): Retains the exact path string used
/// by the caller
///    (e.g., `"foo/bar.h"` vs `"../bar.h"`), allowing multiple include
///    directives pointing to the same physical file on disk to maintain
///    distinct relative path framing for diagnostics without heap allocation.
/// 3. `dirRef` (8-byte DirectoryEntryRef): Reference handle to the parent
/// directory of `requestedPath`.
class SLANG_EXPORT FileEntryRef {
public:
    /// Constructs a null FileEntryRef.
    FileEntryRef() = default;

    /// Constructs a FileEntryRef binding a FileEntry pointer to a requested path
    /// and directory reference.
    FileEntryRef(FileEntry* entry, std::string_view requestedPath, DirectoryEntryRef dirRef = {}) :
        entry(entry), requestedPath(requestedPath), dirRef(dirRef) {}

    /// Returns the underlying FileEntry raw pointer.
    FileEntry* getFileEntry() const { return entry; }

    /// Arrow operator for accessing members of the underlying FileEntry.
    FileEntry* operator->() const { return entry; }

    /// Dereference operator for accessing the underlying FileEntry.
    FileEntry& operator*() const { return *entry; }

    /// Explicit boolean conversion returning true if this handle references a
    /// valid FileEntry.
    explicit operator bool() const { return entry != nullptr; }

    /// Returns the exact path string used when requesting or opening this file.
    std::string_view getPath() const { return requestedPath; }

    /// Returns the cached canonical/real path string view for the underlying
    /// file, or empty view if not resolved.
    /// To load the canonical path string, call `FileManager::getCanonicalName`.
    std::string_view getRealPath() const;

    /// Returns the parent directory reference associated with the requestedPath.
    DirectoryEntryRef getDir() const { return dirRef; }

    /// Equality comparison based on underlying FileEntry pointer identity.
    bool operator==(const FileEntryRef& other) const { return entry == other.entry; }

    /// Inequality comparison based on underlying FileEntry pointer identity.
    bool operator!=(const FileEntryRef& other) const { return entry != other.entry; }

    /// Less-than comparison for set/map ordering based on FileEntry pointer
    /// address.
    bool operator<(const FileEntryRef& other) const { return entry < other.entry; }

    /// Returns a pointer to the start of the loaded file text buffer, or nullptr
    /// if not loaded.
    const char* getBuffer() const;

    /// Returns the size in bytes of the loaded file text buffer, the on-disk
    /// size from stat if not yet loaded, or 0 if this reference is null.
    size_t getSize() const;

    /// Returns a string_view of the loaded file text buffer, or empty view if not
    /// loaded.
    std::string_view getBufferView() const;

    /// Returns a string_view of the loaded file text buffer including its
    /// trailing null byte, or empty view if not loaded.
    std::string_view getBufferViewWithNull() const;

    /// Returns true if the underlying entry is a virtual file.
    bool isVirtualFile() const;

    /// Returns true if the underlying file buffer is loaded.
    bool isOpen() const;

private:
    /// Pointer to the underlying deduplicated physical or virtual FileEntry.
    FileEntry* entry = nullptr;

    /// The exact path string used when requesting or opening this file.
    std::string_view requestedPath;

    /// Cached parent directory reference associated with requestedPath.
    DirectoryEntryRef dirRef;
};

} // namespace slang
