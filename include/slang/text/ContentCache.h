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

#include "slang/text/MemoryBuffer.h"
#include "slang/util/Util.h"

namespace slang {

/// @brief Pairs a loaded MemoryBuffer with a lazily computed line-offset table.
///
/// The underlying MemoryBuffer is immutable after construction. Line-break offsets
/// are computed lazily at most once when first requested by ensureLineOffsets(),
/// allowing lock-free concurrent reads of the buffer.
struct ContentCache {
    /// Owning pointer to the immutable null-terminated source buffer (always non-null).
    const std::unique_ptr<const MemoryBuffer> buffer;

    explicit ContentCache(std::unique_ptr<const MemoryBuffer> buf) : buffer(std::move(buf)) {
        SLANG_ASSERT(buffer != nullptr);
    }

    ContentCache(const ContentCache&) = delete;
    ContentCache& operator=(const ContentCache&) = delete;
    ContentCache(ContentCache&&) = delete;
    ContentCache& operator=(ContentCache&&) = delete;

    /// Lazily populates the line-offset table using @a compute(bufferView, offsets).
    ///
    /// @note Thread-safe and exception-safe; computes the table at most once using
    /// double-checked locking (avoiding std::call_once, whose pthread_once TSan
    /// interceptor lacks exception-unwind cleanup on Linux/libstdc++).
    /// @return Const reference to the populated line-offset table.
    template<typename ComputeFn>
    const std::vector<size_t>& ensureLineOffsets(ComputeFn&& compute) const {
        if (lineOffsetsReady.load(std::memory_order_acquire))
            return lineOffsets;

        std::lock_guard<std::mutex> lock(lineOffsetsMutex);
        if (!lineOffsetsReady.load(std::memory_order_relaxed)) {
            std::vector<size_t> computed;
            std::forward<ComputeFn>(compute)(getBufferView(), computed);
            lineOffsets = std::move(computed);
            lineOffsetsCapacityBytes.store(lineOffsets.capacity() * sizeof(size_t),
                                           std::memory_order_release);
            lineOffsetsReady.store(true, std::memory_order_release);
        }
        return lineOffsets;
    }

    /// Returns the allocated capacity of the line-offset table in bytes, or 0 if not yet computed.
    size_t getLineOffsetsMemoryUsage() const {
        return lineOffsetsCapacityBytes.load(std::memory_order_acquire);
    }

    /// Returns a view of the buffer text.
    std::string_view getBufferView() const { return buffer->getBufferView(); }

private:
    mutable std::vector<size_t> lineOffsets;
    mutable std::mutex lineOffsetsMutex;
    mutable std::atomic<bool> lineOffsetsReady{false};
    mutable std::atomic<size_t> lineOffsetsCapacityBytes{0};
};

} // namespace slang
