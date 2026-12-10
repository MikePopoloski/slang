//------------------------------------------------------------------------------
//! @file DirectoryEntry.h
//! @brief Directory entry representation for FileManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <filesystem>
#include <memory>
#include <mutex>
#include <string_view>
#include <vector>

#include "slang/util/OS.h"
#include "slang/util/Util.h"

namespace slang {

class FileManager;

namespace detail {

// Comparator for sorting and binary-searching cached directory child names.
// Uses ASCII case-insensitive ordering on Windows and macOS to match typical
// host filesystem behavior (avoiding false-negative include misses; on
// case-sensitive volumes a false positive simply falls through to stat),
// and exact byte ordering on other platforms.
struct PathEntryLess {
    bool operator()(std::string_view a, std::string_view b) const noexcept {
#if defined(_WIN32) || defined(__APPLE__)
        const size_t minLen = std::min(a.size(), b.size());
        for (size_t i = 0; i < minLen; ++i) {
            unsigned char ca = static_cast<unsigned char>(a[i]);
            unsigned char cb = static_cast<unsigned char>(b[i]);
            if (ca >= 'A' && ca <= 'Z')
                ca = static_cast<unsigned char>(ca - 'A' + 'a');
            if (cb >= 'A' && cb <= 'Z')
                cb = static_cast<unsigned char>(cb - 'A' + 'a');
            if (ca != cb)
                return ca < cb;
        }
        return a.size() < b.size();
#else
        return a < b;
#endif
    }
};

} // namespace detail

/// @brief Deduplicated physical directory entry owned by FileManager.
///
/// Physical directories are deduplicated by OS UniqueID (device and inode), so distinct
/// path spellings or symlinks targeting the same directory share one DirectoryEntry and
/// its lazily populated, sorted list of immediate child names for in-memory include
/// filtering.
class DirectoryEntry {
public:
    explicit DirectoryEntry(UniqueID uniqueId = {},
                            std::filesystem::file_time_type modTime = {}) noexcept :
        uniqueId(uniqueId), modTime(modTime) {}
    ~DirectoryEntry() = default;

    DirectoryEntry(const DirectoryEntry&) = delete;
    DirectoryEntry& operator=(const DirectoryEntry&) = delete;
    DirectoryEntry(DirectoryEntry&&) = delete;
    DirectoryEntry& operator=(DirectoryEntry&&) = delete;

    /// Returns the OS unique identifier (device and inode) for this directory.
    UniqueID getUniqueID() const noexcept { return uniqueId; }

    /// Returns the directory's modification timestamp captured at lookup time.
    std::filesystem::file_time_type getModificationTime() const noexcept { return modTime; }

    /// Returns true if child indexing succeeded and contains() may be called.
    bool isIndexAvailable() const noexcept {
        return populateState.load(std::memory_order_acquire) == PopulateState::Populated;
    }

    /// Returns true if negative filtering via contains() is sound for @a name on the host OS.
    ///
    /// Rejects empty names, dot entries (`"."`, `".."`), embedded NUL bytes (`'\0'`), and names
    /// containing path separators (`/` on all platforms; `\`, `:` on Windows) so directory-index
    /// filtering never runs on rooted, drive-prefixed, multi-component, or NUL-truncated names.
    /// - **Windows:** Also rejects trailing `.` / `' '` and `'~'` (8.3 short-name aliases).
    /// - **Windows / macOS:** Rejects non-ASCII bytes (`>= 0x80`) because `PathEntryLess` folds
    ///   ASCII case only, avoiding false-negative `ENOENT` under case or Unicode differences.
    static bool canFilterName(std::string_view name) noexcept {
        if (name.empty() || name == "." || name == "..")
            return false;
        // C-string OS APIs truncate at embedded NUL while string_view does not; bypass
        // negative filtering so embedded-NUL names fall through to the OS.
        // Windows reserved DOS device names (NUL, CON, etc.) are not expected in SV includes.
        if (name.find('\0') != std::string_view::npos)
            return false;
#if defined(_WIN32)
        if (name.back() == '.' || name.back() == ' ')
            return false;
        if (name.find_first_of("/\\:~") != std::string_view::npos)
            return false;
#else
        if (name.find('/') != std::string_view::npos)
            return false;
#endif
#if defined(_WIN32) || defined(__APPLE__)
        for (char c : name) {
            if (static_cast<unsigned char>(c) >= 0x80)
                return false;
        }
#endif
        return true;
    }

    /// Returns true if this on-disk directory index contains an entry named @a name.
    ///
    /// @note Callers must observe `isIndexAvailable() == true` (or `populateDirectory() == true`,
    /// which performs the required acquire synchronization on `populateState`) before calling
    /// `contains()`, because the internal `SLANG_ASSERT(isIndexAvailable())` is compiled out in
    /// Release builds. Excludes virtual files; callers should bypass negative filtering whenever
    /// `!canFilterName(name)` or when virtual files exist in this directory.
    bool contains(std::string_view name) const {
        // Caller must observe isIndexAvailable() == true before querying containment.
        SLANG_ASSERT(isIndexAvailable());
        return std::ranges::binary_search(childNames, name, detail::PathEntryLess{});
    }

private:
    friend class FileManager;

    UniqueID uniqueId{0, 0};
    std::filesystem::file_time_type modTime;

    // Contiguous backing buffer owned by this DirectoryEntry storing the UTF-8 child
    // filename bytes referenced by childNames. Declared before childNames so childNames
    // is destroyed first. Populated at most once under populateMutex before release-storing
    // PopulateState::Populated.
    mutable std::unique_ptr<char[]> childNameStorage;
    mutable std::vector<std::string_view> childNames;

    /// Child-index population state: Unpopulated -> Populated | Failed.
    enum class PopulateState : uint8_t { Unpopulated, Populated, Failed };
    mutable std::atomic<PopulateState> populateState{PopulateState::Unpopulated};
    mutable std::mutex populateMutex;
};

/// @brief Pointer-sized value handle pairing a requested directory path with a DirectoryEntry.
///
/// Allows multiple path spellings or symlinks referring to the same physical directory
/// to share one DirectoryEntry while preserving each caller's requested path spelling
/// without increasing the size of FileEntryRef or SourceManager::FileInfo.
class DirectoryEntryRef {
public:
    /// Stable alias node owned by FileManager pairing a requested path with its
    /// deduplicated DirectoryEntry.
    struct MapEntry {
        std::string_view path;
        const DirectoryEntry* entry = nullptr;
    };

    DirectoryEntryRef() = default;
    explicit DirectoryEntryRef(not_null<const MapEntry*> mapEntry) : mapEntry(mapEntry) {
        SLANG_ASSERT(mapEntry->entry != nullptr);
    }

    const DirectoryEntry* getDirectoryEntry() const noexcept {
        return mapEntry ? mapEntry->entry : nullptr;
    }

    const DirectoryEntry* operator->() const {
        SLANG_ASSERT(mapEntry != nullptr);
        return mapEntry->entry;
    }

    explicit operator bool() const noexcept { return mapEntry != nullptr; }

    /// Returns the directory path as originally requested.
    std::string_view getPath() const {
        SLANG_ASSERT(mapEntry != nullptr);
        return mapEntry->path;
    }

private:
    const MapEntry* mapEntry = nullptr;
};

} // namespace slang
