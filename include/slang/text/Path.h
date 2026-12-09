//------------------------------------------------------------------------------
//! @file Path.h
//! @brief Path utilities and identifiers
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <compare>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <string>
#include <string_view>
#include <utility>

#include "slang/slang_export.h"
#include "slang/util/Util.h"

namespace slang {

class FileManager;

/// @brief Lightweight 32-bit integer handle representing an interned path
/// string in FileManager.
///
/// `PathID` is an opaque 32-bit handle allocated by
/// `FileManager::internPath()`. It serves as a compact, cheap-to-copy
/// substitute for `std::string_view` or `std::string` throughout the file and
/// source management subsystems.
///
/// ### Concurrency and Performance Rationale
/// 1. **32-Bit Lock-Free Atomic Operations**: Unlike `std::string_view` (which
/// is 16 bytes: pointer + size),
///    a 32-bit `PathID` integer can be read and updated atomically using
///    standard single-word atomic operations.
/// 2. **Memory Footprint**: Reduces storage overhead from 16 bytes
/// (`string_view`) or 32 bytes (`string`) down
///    to 4 bytes per path reference.
/// 3. **Fast Equality and Hashing**: Enables fast 32-bit integer comparisons
/// and hash table lookups without
///    string comparisons or memory dereferences.
struct SLANG_EXPORT PathID {
    /// Constructs an invalid/null PathID (id = 0).
    constexpr PathID() = default;

    /// Equality comparison.
    bool operator==(const PathID& rhs) const { return id == rhs.id; }
    /// Inequality comparison.
    bool operator!=(const PathID& rhs) const { return id != rhs.id; }
    /// Less-than comparison for set/map ordering.
    bool operator<(const PathID& rhs) const { return id < rhs.id; }
    /// Three-way comparison operator.
    std::strong_ordering operator<=>(const PathID& rhs) const { return id <=> rhs.id; }
    /// Explicit boolean conversion; returns true if this handle represents a
    /// valid interned path (id != 0).
    explicit operator bool() const { return id != 0; }
    /// Returns the underlying raw 32-bit integer identifier.
    constexpr uint32_t getId() const { return id; }

private:
    friend class FileManager;
    uint32_t id = 0;
    constexpr explicit PathID(uint32_t val) : id(val) {}
};

#if defined(_WIN32)
inline constexpr bool kDefaultWindowsPaths = true;
#else
inline constexpr bool kDefaultWindowsPaths = false;
#endif

/// @brief Splits a path into parent directory path and file name components.
///
/// Returns a pair of string views `{dirPath, fileName}` using `/` separators
/// (or `/` and `\` plus Windows drive roots when @p windowsPaths is true).
/// If no separator is present, `dirPath` is empty and `fileName` is the full
/// input path.
SLANG_EXPORT std::pair<std::string_view, std::string_view> split(
    std::string_view path, bool windowsPaths = kDefaultWindowsPaths);

/// @brief Joins a directory path and relative path.
///
/// If @p relPath is an absolute path or @p dirPath is empty, returns @p
/// relPath. Otherwise, @p dirPath and @p relPath are concatenated separated by
/// `/` if needed.
///
/// @param dirPath Parent directory path view.
/// @param relPath Relative file or directory path view.
/// @return Joined path string.
SLANG_EXPORT std::string join(std::string_view dirPath, std::string_view relPath,
                              bool windowsPaths = kDefaultWindowsPaths);

/// @brief Removes dot segments (`.` and `..`) in-place from a null-terminated
/// path buffer.
///
/// @param path Pointer to the mutable char array containing the path.
/// @param len In/out parameter set to the original length on entry and updated
/// to new length on return.
/// @param removeDotDot If true (default), `..` parent directory segments are
/// collapsed.
/// @param windowsPaths If true, enables Windows drive letter and UNC prefix
/// handling.
SLANG_EXPORT void removeDotPaths(char* path, size_t& len, bool removeDotDot = true,
                                 bool windowsPaths = kDefaultWindowsPaths);

/// @brief Removes dot segments (`.` and `..`) in-place from a std::string.
SLANG_EXPORT void removeDotPaths(std::string& path, bool removeDotDot = true,
                                 bool windowsPaths = kDefaultWindowsPaths);

/// @brief Returns true if the given path is an absolute filesystem path.
///
/// On POSIX systems, returns true if the path starts with `/`.
/// On Windows systems (or when @p windowsPaths is true), returns true for
/// rooted drive paths (e.g. `C:/`, `C:\`), rooted `/` or `\`, and UNC paths
/// (`\\server\share`), but false for drive-relative paths (`C:foo`).
SLANG_EXPORT bool isAbsolute(std::string_view p, bool windowsPaths = kDefaultWindowsPaths);

/// @brief Returns the first path component of a relative or absolute path.
/// E.g. "foo/bar/file.sv" -> "foo", "/foo/bar/file.sv" -> "/",
///      "file.sv" -> "file.sv".
SLANG_EXPORT std::string_view getFirstPathComponent(std::string_view path,
                                                    bool windowsPaths = kDefaultWindowsPaths);

} // namespace slang

namespace std {
/// Specialization of std::hash for slang::PathID to enable use in standard
/// unordered containers.
template<>
struct hash<slang::PathID> {
    size_t operator()(const slang::PathID& id) const noexcept {
        return std::hash<uint32_t>{}(id.getId());
    }
};
} // namespace std
