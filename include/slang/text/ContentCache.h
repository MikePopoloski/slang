//------------------------------------------------------------------------------
//! @file ContentCache.h
//! @brief ContentCache representation for FileManager and SourceManager
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <memory>
#include <mutex>
#include <string_view>
#include <utility>
#include <vector>

#include "slang/slang_export.h"
#include "slang/text/MemoryBuffer.h"
#include "slang/util/Util.h"

namespace slang {

/// @brief Container for a loaded MemoryBuffer and its lazy line-break offset
/// table.
///
/// `ContentCache` encapsulates a loaded source file's text buffer (`buffer`)
/// alongside an offset index
/// (`lineOffsets`) used by `SourceManager` for rapid line and column number
/// translation.
///
/// ### Differentiating MemoryBuffer vs ContentCache
/// - **MemoryBuffer**: Low-level buffer managing null-terminated character
///   storage, hybrid `OS::mapFile` loading, and page reclamation.
/// - **ContentCache**: Container owned by `FileEntry` pairing a
///   `MemoryBuffer` with a lazily-computed `lineOffsets` table for
///   O(log N) line/column lookups.
///
/// ### Thread Safety and Ownership
/// - **Ownership**: `buffer` is owned via `std::unique_ptr<MemoryBuffer>`. The
/// `ContentCache` object itself is
///   owned by `FileEntry::ownedCache` in `FileManager`.
/// - **Concurrency**: `buffer` is immutable once initialized and can be read
/// concurrently without locks.
///   `lineOffsets` is lazily populated once per `ContentCache` under
///   `lineOffsetsOnce` (`std::once_flag`).
struct SLANG_EXPORT ContentCache {
    /// Owning pointer to the raw null-terminated file memory buffer.
    std::unique_ptr<MemoryBuffer> buffer;

    ContentCache() = default;

    /// Constructs a ContentCache wrapping the given MemoryBuffer.
    explicit ContentCache(std::unique_ptr<MemoryBuffer> buf) : buffer(std::move(buf)) {}

    /// Ensures `lineOffsets` is populated using `compute(bufferView,
    /// lineOffsets)` and returns a thread-safe const reference to it.
    template<typename ComputeFn>
    const std::vector<size_t>& ensureLineOffsets(ComputeFn&& compute) const {
        std::call_once(lineOffsetsOnce, [&] {
            std::vector<size_t> computed;
            compute(getBufferView(), computed);
            lineOffsets = std::move(computed);
            lineOffsetsCapacityBytes.store(lineOffsets.capacity() * sizeof(size_t),
                                           std::memory_order_release);
        });
        return lineOffsets;
    }

    /// Returns the allocated capacity of `lineOffsets` in bytes (0 if not yet
    /// computed). Thread-safe and lock-free.
    size_t getLineOffsetsMemoryUsage() const {
        return lineOffsetsCapacityBytes.load(std::memory_order_acquire);
    }

    /// Returns a raw pointer to the underlying MemoryBuffer (or nullptr).
    const MemoryBuffer* getBuffer() const { return buffer.get(); }

    /// Returns a string_view spanning the underlying buffer text, or empty view
    /// if null.
    std::string_view getBufferView() const {
        return buffer ? buffer->getBufferView() : std::string_view();
    }

    /// Returns a string_view spanning the underlying buffer text plus its
    /// trailing null terminator (`size + 1` bytes), or empty view if null.
    std::string_view getBufferViewWithNull() const {
        return buffer ? buffer->getBufferViewWithNull() : std::string_view();
    }

private:
    /// Cached line-break byte offsets for fast O(log N) line/column coordinate
    /// translation.
    mutable std::vector<size_t> lineOffsets;

    /// Synchronization primitive guarding one-time initialization of
    /// `lineOffsets`.
    mutable std::once_flag lineOffsetsOnce;

    /// Allocated capacity of `lineOffsets` in bytes, published atomically inside
    /// `ensureLineOffsets` so memory-usage queries remain lock-free and
    /// race-free.
    mutable std::atomic<size_t> lineOffsetsCapacityBytes{0};
};

} // namespace slang
