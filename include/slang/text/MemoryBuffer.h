//------------------------------------------------------------------------------
//! @file MemoryBuffer.h
//! @brief Memory-mapped and in-memory buffer representation for FileManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <expected.hpp>
#include <filesystem>
#include <memory>
#include <string_view>
#include <system_error>

#include "slang/slang_export.h"
#include "slang/util/SmallVector.h"
#include "slang/util/Util.h"

namespace slang {

/// @brief Represents a null-terminated memory buffer for source files or
/// virtual in-memory buffers.
///
/// `MemoryBuffer` encapsulates a contiguous block of text memory for a source
/// file loaded from disk via `OS::mapFile` (hybrid file-backed `mmap` or
/// anonymous/heap fallback) or allocated on the heap for virtual/generated
/// text.
///
/// ### Thread Safety and Ownership
/// - **Ownership**: Move-only, non-copyable owning buffer managed via
///   `std::unique_ptr<MemoryBuffer>`.
/// - **Concurrency**: Immutable after creation. Read-only methods
///   (`getBufferStart`, `getBufferSize`, `getBufferView`) are safe to invoke
///   concurrently from any number of reader threads without synchronization.
/// - **Page Reclaim**: `evictPhysicalPages()` forwards to
///   `OS::reclaimPhysicalPages()` to issue `madvise(MADV_DONTNEED)` on
///   file-backed POSIX mappings without unmapping virtual addresses (assuming
///   mapped files are not modified on disk during compilation). No-op for
///   anonymous, heap, and virtual buffers or on Windows.
class SLANG_EXPORT MemoryBuffer {
public:
    MemoryBuffer() = default;
    ~MemoryBuffer();

    MemoryBuffer(const MemoryBuffer&) = delete;
    MemoryBuffer& operator=(const MemoryBuffer&) = delete;

    MemoryBuffer(MemoryBuffer&& other) noexcept;
    MemoryBuffer& operator=(MemoryBuffer&& other) noexcept;

    /// Returns a pointer to the beginning of the null-terminated buffer.
    const char* getBufferStart() const { return data; }

    /// Returns a pointer to one byte past the end of the source text (pointing to
    /// the null terminator).
    const char* getBufferEnd() const { return data + size; }

    /// Returns the size in bytes of the source text, excluding the null
    /// terminator.
    size_t getBufferSize() const { return size; }

    /// Returns the total allocated memory size in bytes (file size for direct
    /// mappings, or text size plus null/fallback padding).
    size_t getAllocatedSize() const { return allocSize; }

    /// Returns a std::string_view spanning the source text buffer (excluding the
    /// trailing null terminator).
    std::string_view getBufferView() const {
        return data ? std::string_view(data, size) : std::string_view();
    }

    /// Returns a std::string_view spanning the source text plus its mandatory
    /// trailing null terminator (`size + 1` bytes), as required by Lexer and
    /// SourceManager.
    std::string_view getBufferViewWithNull() const {
        return data ? std::string_view(data, size + 1) : std::string_view();
    }

    /// Returns true if this buffer was created from in-memory text rather than
    /// mapped from disk.
    bool isVirtualFile() const { return isVirtual; }

    /// Returns true if this buffer is backed by an OS memory-mapped region.
    bool isMemoryMapped() const { return isFileMapped; }

    /// Reclaims physical RAM pages on file-backed POSIX mappings via
    /// `OS::reclaimPhysicalPages()` (`madvise(MADV_DONTNEED)`) without
    /// invalidating the virtual address range. No-op for virtual, empty, or
    /// exact page-multiple fallback buffers, and on Windows.
    void evictPhysicalPages() const;

    /// Maps a physical file into memory (or falls back to reading into an
    /// anonymous/heap buffer) via `OS::mapFile`. When @a isVolatile is true,
    /// bypasses `mmap` and reads into a private heap buffer.
    static nonstd::expected<std::unique_ptr<MemoryBuffer>, std::error_code> mapFile(
        const std::filesystem::path& path, bool isVolatile = false);

    /// Creates a virtual buffer from an in-memory string or vector, ensuring null
    /// termination.
    static std::unique_ptr<MemoryBuffer> createVirtual(SmallVector<char>&& text);
    static std::unique_ptr<MemoryBuffer> createVirtual(std::string_view text);

private:
    /// Pointer to the allocated text buffer. Guaranteed to be null-terminated
    /// (`data[size] == '\0'`).
    const char* data = nullptr;

    /// Length of text in bytes (excluding null terminator).
    size_t size = 0;

    /// Total allocated size in bytes (equal to `size` for file-backed mappings,
    /// or `size` plus null/fallback padding).
    size_t allocSize = 0;

    /// True if allocated on the C++ heap (`delete[]`) rather than obtained via
    /// `OS::mapFile`.
    bool isVirtual = false;

    /// True if backed by a file-backed `MAP_PRIVATE` mapping whose pages can
    /// be reclaimed safely via `madvise(MADV_DONTNEED)`.
    bool isFileMapped = false;

    MemoryBuffer(const char* data, size_t size, size_t allocSize, bool isVirtual,
                 bool isFileMapped = false) :
        data(data), size(size), allocSize(allocSize), isVirtual(isVirtual),
        isFileMapped(isFileMapped) {}
};

} // namespace slang
