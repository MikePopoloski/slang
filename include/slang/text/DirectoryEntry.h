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
#include <mutex>
#include <string_view>
#include <system_error>
#include <vector>

#include "slang/slang_export.h"
#include "slang/util/Util.h"

namespace slang {

namespace detail {

struct PathEntryLess {
    bool operator()(std::string_view a, std::string_view b) const noexcept {
#if defined(_WIN32) || defined(__APPLE__)
        const size_t minLen = std::min(a.size(), b.size());
        for (size_t i = 0; i < minLen; ++i) {
            unsigned char ca = static_cast<unsigned char>(a[i]);
            unsigned char cb = static_cast<unsigned char>(b[i]);
            if (ca >= 'A' && ca <= 'Z') {
                ca = static_cast<unsigned char>(ca + ('a' - 'A'));
            }
            if (cb >= 'A' && cb <= 'Z') {
                cb = static_cast<unsigned char>(cb + ('a' - 'A'));
            }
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

/// @brief Cached physical or logical directory entry managed by FileManager.
///
/// DirectoryEntry represents a unique directory path in the filesystem or
/// virtual workspace. It stores a string view pointing to an interned path
/// string whose lifetime is tied to the parent FileManager's path interner
/// pool.
///
/// ### Differentiating DirectoryEntry vs DirectoryEntryRef
/// - **DirectoryEntry**: The heavyweight, unique directory entity created and
/// owned
///   by `FileManager`. It is stored in `FileManager::directories` and its
///   pointer is stable throughout the lifetime of the `FileManager`.
/// - **DirectoryEntryRef**: A lightweight, non-owning 8-byte reference handle
/// wrapping
///   a `const DirectoryEntry*`. It is passed by value and provides
///   zero-allocation access to directory metadata.
///
/// ### Thread Safety and Ownership
/// - **Ownership**: Owned exclusively by `FileManager` in a concurrent
/// directory map.
/// - **Concurrency**: `path` is immutable after construction. `containedPaths`
///   is populated at most once under `populateMutex` and published via
///   `populateState` using acquire/release ordering; `realPath` is lazily
///   populated via atomic acquire/release pointer store.
struct SLANG_EXPORT DirectoryEntry {
    /// The interned path string representing this directory.
    std::string_view path;

    /// Contained directory and file names stored in a sorted vector rather than
    /// a hash set. Because directories are indexed once (upfront or lazily) and
    /// queried many times during compilation, a sorted vector provides:
    /// 1. A single contiguous memory allocation (zero node/bucket heap overhead).
    /// 2. High CPU cache-line locality during `std::ranges::binary_search`.
    std::vector<std::string_view> containedPaths;

    /// Population state machine: Unpopulated -> Populated | Failed.
    enum class PopulateState : uint8_t { Unpopulated, Populated, Failed };
    std::atomic<PopulateState> populateState{PopulateState::Unpopulated};
    std::error_code populateError;
    mutable std::mutex populateMutex;

    /// Cached OS canonical/absolute path string pointer (populated lazily on
    /// `FileManager::getCanonicalName` request; points into `FileManager`'s
    /// path interner pool).
    mutable std::atomic<const char*> realPath{nullptr};

    DirectoryEntry() = default;

    /// Constructs a DirectoryEntry with the given interned path view.
    explicit DirectoryEntry(std::string_view path) : path(path) {}

    /// Returns the path string view of this directory.
    std::string_view getName() const { return path; }

    /// Returns true if directory child indexing succeeded and `contains()` can be
    /// queried.
    bool isIndexAvailable() const noexcept {
        return populateState.load(std::memory_order_acquire) == PopulateState::Populated;
    }

    /// Returns true if this directory contains the given file or subdirectory
    /// name.
    bool contains(std::string_view name) const {
        SLANG_ASSERT(isIndexAvailable() &&
                     "DirectoryEntry must be populated before contains() is called");
        return std::ranges::binary_search(containedPaths, name, detail::PathEntryLess{});
    }
};

/// @brief Lightweight non-owning reference wrapper around a DirectoryEntry
/// pointer.
///
/// DirectoryEntryRef provides a convenient, copyable handle for passing
/// directory references without managing raw pointer lifetimes or allocating
/// heap memory. If null, queries default to empty path views.
class SLANG_EXPORT DirectoryEntryRef {
public:
    /// Constructs a null DirectoryEntryRef.
    DirectoryEntryRef() = default;

    /// Constructs a DirectoryEntryRef wrapping the given DirectoryEntry pointer.
    explicit DirectoryEntryRef(const DirectoryEntry* entry) : entry(entry) {}

    /// Returns the underlying raw DirectoryEntry pointer (or nullptr).
    const DirectoryEntry* getDirEntry() const { return entry; }

    /// Arrow operator for accessing members of the underlying DirectoryEntry.
    const DirectoryEntry* operator->() const { return entry; }

    /// Dereference operator for accessing the underlying DirectoryEntry.
    const DirectoryEntry& operator*() const { return *entry; }

    /// Explicit boolean conversion returning true if this handle references a
    /// valid entry.
    explicit operator bool() const { return entry != nullptr; }

    /// Returns the directory path, or an empty view if the reference is null.
    std::string_view getName() const { return entry ? entry->getName() : ""; }

private:
    /// Pointer to the underlying DirectoryEntry owned by FileManager.
    const DirectoryEntry* entry = nullptr;
};

} // namespace slang
