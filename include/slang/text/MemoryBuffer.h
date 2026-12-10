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
#include "slang/util/Util.h"

namespace slang {

/// @brief Non-copyable, non-movable owning buffer for null-terminated source text.
///
/// Holds either a file loaded via OS::mapFile() (memory-mapped or heap-allocated)
/// or an in-memory virtual buffer. Immutable after creation and safe to read
/// concurrently without synchronization.
class SLANG_EXPORT MemoryBuffer {
public:
    ~MemoryBuffer();

    MemoryBuffer(const MemoryBuffer&) = delete;
    MemoryBuffer& operator=(const MemoryBuffer&) = delete;
    MemoryBuffer(MemoryBuffer&&) = delete;
    MemoryBuffer& operator=(MemoryBuffer&&) = delete;

    /// Returns a pointer to the start of the null-terminated buffer.
    const char* getBufferStart() const { return data.get(); }

    /// Returns the text length in bytes, excluding the trailing null terminator.
    size_t getBufferSize() const { return size; }

    /// Returns the total allocated size in bytes, including any null-terminator padding.
    size_t getAllocatedSize() const { return allocSize; }

    /// Returns a view of the source text, excluding the trailing null terminator.
    std::string_view getBufferView() const { return {data.get(), size}; }

    /// Returns true if this buffer was created from in-memory text rather than loaded from disk.
    bool isVirtualFile() const { return isVirtual; }

    /// Returns true if this buffer is backed by a file memory mapping.
    bool isMemoryMapped() const { return isFileMapped; }

    /// Advises the OS to reclaim clean physical pages backing this buffer while keeping
    /// its virtual address range valid.
    ///
    /// @note No-op for non-mapped buffers or unsupported platforms.
    void evictPhysicalPages() const;

    /// Loads @a path via `OS::mapFile()`.
    ///
    /// @param path File path to open, or `"-"` for standard input.
    /// @param isVolatile If true, forces a private heap copy rather than memory-mapping.
    /// @return The loaded MemoryBuffer, or an error code on failure.
    static nonstd::expected<std::unique_ptr<MemoryBuffer>, std::error_code> mapFile(
        const std::filesystem::path& path, bool isVolatile = false);

    /// @brief Creates a null-terminated virtual buffer from in-memory text.
    ///
    /// Strips at most one trailing `'\0'` byte if already present in @a text so
    /// `getBufferSize()` counts only content bytes while guaranteeing a single
    /// trailing null terminator at `getBufferStart()[getBufferSize()]`.
    ///
    /// @param text In-memory text to copy into the virtual buffer.
    /// @return Owning pointer to the newly created virtual MemoryBuffer.
    static std::unique_ptr<MemoryBuffer> createVirtual(std::string_view text);

private:
    not_null<const char*> data;
    size_t size = 0;
    size_t allocSize = 0;
    bool isVirtual = false;
    bool isFileMapped = false;

    MemoryBuffer(not_null<const char*> data, size_t size, size_t allocSize, bool isVirtual,
                 bool isFileMapped = false) :
        data(data), size(size), allocSize(allocSize), isVirtual(isVirtual),
        isFileMapped(isFileMapped) {
        SLANG_ASSERT(allocSize > 0);
    }
};

} // namespace slang
