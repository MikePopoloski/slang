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
#include <expected.hpp>
#include <filesystem>
#include <functional>
#include <string>
#include <string_view>
#include <system_error>

#include "slang/slang_export.h"

namespace slang {

class FileManager;
template<typename T>
class SmallVectorBase;

/// @brief Opaque 32-bit handle representing an interned path string in FileManager.
///
/// A default-constructed PathID has value 0 and represents an invalid path.
struct SLANG_EXPORT PathID {
    constexpr PathID() = default;

    constexpr auto operator<=>(const PathID&) const noexcept = default;

    /// Returns true if this handle refers to a valid interned path (id != 0).
    constexpr explicit operator bool() const noexcept { return id != 0; }

    /// Returns the underlying 32-bit integer identifier.
    constexpr uint32_t getId() const noexcept { return id; }

private:
    friend class FileManager;
    uint32_t id = 0;
    constexpr explicit PathID(uint32_t val) : id(val) {}
};

/// @brief Joins @a dirPath and @a relPath into @a out (clearing any prior contents).
///
/// Returns @a relPath unchanged if it is absolute or if @a dirPath is empty, and returns
/// @a dirPath unchanged if @a relPath is empty (without appending a trailing separator).
/// On POSIX this writes directly into caller-provided buffer storage without temporary heap
/// allocations; on Windows non-empty joins delegate to `std::filesystem::path::operator/`.
///
/// @note @a dirPath and @a relPath must not alias storage owned by @a out.
/// @param dirPath Base directory path.
/// @param relPath Relative (or absolute) path to join onto @a dirPath.
/// @param out Output buffer populated with the joined path.
SLANG_EXPORT void joinPathInto(std::string_view dirPath, std::string_view relPath,
                               SmallVectorBase<char>& out);

/// @brief Returns true if @a p is an absolute path for the host platform.
///
/// Matches `std::filesystem::path::is_absolute()` for standard POSIX and Win32 paths:
/// - **POSIX:** checks for a leading `/`.
/// - **Windows absolute paths:**
///   - rooted drive paths (`C:/`, `C:\`)
///   - UNC paths (`\\server\share`, `//server/share`)
///   - verbatim/device paths (`\\?\...`, `\\.\...`)
/// - **Windows relative paths:**
///   - drive-less rooted paths (`\foo`, `/foo`)
///   - NT object-namespace paths (`\??\...`)
///   - drive-relative paths (`C:foo`)
///
/// @param p Path string to test.
/// @returns True if @a p is absolute on the host platform.
SLANG_EXPORT bool isAbsolutePath(std::string_view p);

/// @brief Returns the first component of @a path.
///
/// Examples:
/// - **POSIX / general:**
///   - `"foo/bar/file.sv"` -> `"foo"`
///   - `"/foo/bar"` -> `"/"`
///   - `"file.sv"` -> `"file.sv"`
/// - **Windows:**
///   - `"C:\foo\bar"` -> `"C:\"`
///   - `"C:foo\bar"` -> `"C:"`
///   - `"\\server\share\a"` -> `"\\"`
///
/// @param path Path string to inspect.
/// @returns Non-owning view of the leading path component.
SLANG_EXPORT std::string_view getFirstPathComponent(std::string_view path);

/// @brief Returns @a path with any non-root trailing path separators removed.
///
/// Preserves root paths:
/// - **POSIX:** `/`
/// - **Windows:** `/`, `\`, `//`, `\\`, `C:/`, `C:\`, `\\?\`, `\\.\`, `\\?\C:\`, `\\.\C:\`
///
/// @param path Path string to trim.
/// @returns Non-owning view of @a path without trailing non-root separators.
SLANG_EXPORT std::string_view stripTrailingPathSeparators(std::string_view path);

/// @brief Removes redundant `.` components and duplicate separators from @a path without
/// collapsing `<dir>/..` pairs.
///
/// Preserving `..` components avoids corrupting paths that traverse out of symlinks on POSIX
/// (matching Clang's `llvm::sys::path::remove_dots(..., /*remove_dot_dot=*/false)`).
///
/// @param path Filesystem path to clean.
/// @returns Cleaned filesystem path with single-dot segments removed and `..` preserved.
SLANG_EXPORT std::filesystem::path removeSingleDots(const std::filesystem::path& path);

/// @brief Canonicalizes a filesystem path, preserving Windows `subst` drive roots.
///
/// Uses `std::filesystem::weakly_canonical()` so paths deleted from disk after opening
/// still resolve to a normalized path.
/// - **Windows:** If canonicalization remaps `root_name()` (for example across a `subst`
///   drive or from a verbatim `\\?\` prefix), falls back to
///   `std::filesystem::absolute(path).lexically_normal()` (matching Clang's
///   `FileManager::getCanonicalName`) to preserve the original root.
///
/// @param path Filesystem path to canonicalize (typically already anchored against a
///             working directory).
/// @returns Canonical UTF-8 path string, or an error code if @a path is empty
///          (`std::errc::invalid_argument`) or OS canonicalization fails.
SLANG_EXPORT nonstd::expected<std::string, std::error_code> canonicalizePath(
    const std::filesystem::path& path);

} // namespace slang

namespace std {
template<>
struct hash<slang::PathID> {
    size_t operator()(const slang::PathID& id) const noexcept {
        return std::hash<uint32_t>{}(id.getId());
    }
};
} // namespace std
