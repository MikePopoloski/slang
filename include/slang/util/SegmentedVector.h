//------------------------------------------------------------------------------
//! @file SegmentedVector.h
//! @brief Generic thread-safe lock-free segmented array
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <algorithm>
#include <atomic>
#include <cstdint>
#include <memory>
#include <new>
#include <stdexcept>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <utility>

#include "slang/util/Util.h"

namespace slang {

namespace detail {

/// Two-level lazy chunk pointer table (`L1Size * L2Size >= MaxChunks`).
/// Allocates only `L1Size` atomic pointers up front (2 KB for 65,536 chunks)
/// and lazily CAS-allocates `ChunkBlock`s and `Chunk`s on first touch.
template<typename Chunk, size_t MaxChunks>
struct SegmentedChunkTable {
    static constexpr size_t L2Size = 256;
    static constexpr size_t L1Size = (MaxChunks + L2Size - 1) / L2Size;

    struct ChunkBlock {
        std::atomic<Chunk*> slots[L2Size]{};
    };

    std::unique_ptr<std::atomic<ChunkBlock*>[]> dir = std::make_unique<std::atomic<ChunkBlock*>[]>(
        L1Size);

    const Chunk* find(size_t chunkIdx) const {
        if (chunkIdx >= MaxChunks)
            return nullptr;
        size_t l1 = chunkIdx / L2Size;
        size_t l2 = chunkIdx % L2Size;
        ChunkBlock* block = dir[l1].load(std::memory_order_acquire);
        if (!block)
            return nullptr;
        return block->slots[l2].load(std::memory_order_acquire);
    }

    Chunk* findMutable(size_t chunkIdx) { return const_cast<Chunk*>(find(chunkIdx)); }

    Chunk* getOrCreate(size_t chunkIdx) {
        if (chunkIdx >= MaxChunks) {
            SLANG_THROW(std::length_error("Segmented container capacity exceeded"));
        }

        size_t l1 = chunkIdx / L2Size;
        size_t l2 = chunkIdx % L2Size;
        ChunkBlock* block = dir[l1].load(std::memory_order_acquire);
        if (!block) {
            auto newBlock = std::make_unique<ChunkBlock>();
            ChunkBlock* expected = nullptr;
            if (dir[l1].compare_exchange_strong(expected, newBlock.get(), std::memory_order_release,
                                                std::memory_order_acquire)) {
                block = newBlock.release();
            }
            else {
                block = expected;
            }
        }

        Chunk* chunk = block->slots[l2].load(std::memory_order_acquire);
        if (!chunk) {
            auto newChunk = std::make_unique<Chunk>();
            Chunk* expected = nullptr;
            if (block->slots[l2].compare_exchange_strong(expected, newChunk.get(),
                                                         std::memory_order_release,
                                                         std::memory_order_acquire)) {
                chunk = newChunk.release();
            }
            else {
                chunk = expected;
            }
        }
        return chunk;
    }

    template<typename DestroyChunkFn>
    void destroyAll(DestroyChunkFn&& destroyChunk) {
        for (size_t l1 = 0; l1 < L1Size; ++l1) {
            ChunkBlock* block = dir[l1].load(std::memory_order_relaxed);
            if (!block)
                continue;
            size_t l2Limit = std::min(L2Size, MaxChunks - l1 * L2Size);
            for (size_t l2 = 0; l2 < l2Limit; ++l2) {
                Chunk* chunk = block->slots[l2].load(std::memory_order_relaxed);
                if (!chunk)
                    continue;
                destroyChunk(chunk);
                delete chunk;
            }
            delete block;
        }
    }
};

} // namespace detail

/// @brief A lock-free, thread-safe, append-only segmented vector.
///
/// Unlike standard vector implementations, `SegmentedVector` never reallocates
/// or copies existing memory blocks when growing. It divides storage into
/// fixed-size chunks indexed by a two-level lazy chunk directory. This
/// guarantees that:
/// 1. **Pointer and Reference Stability**: Pointers and references stored in
///    earlier chunks are never invalidated or moved when new elements are
///    pushed concurrently by other threads.
/// 2. **Lock-Free Concurrency**: Readers can safely access elements via
///    `operator[]` or `find()` using per-slot atomic acquire loads without
///    acquiring mutexes, reader locks, or spinning on prior writers.
/// 3. **Per-Slot Publication**: Elements are constructed via placement-new
///    and published individually by a per-slot atomic release flag, eliminating
///    head-of-line blocking across concurrent appenders.
///
/// @note If the constructor of `T` invoked by `emplace_back` throws, the slot
/// remains unpublished (`constructed == 0`) so concurrent readers skip it and
/// the destructor will not invoke `~T()` on that slot.
///
/// @tparam T Element type.
/// @tparam ChunkSize Number of elements per chunk array (default 1024).
/// @tparam MaxChunks Maximum number of chunks supported (default 65536).
template<typename T, size_t ChunkSize = 1024, size_t MaxChunks = 65536>
class SegmentedVector {
    /// @brief Raw uninitialized memory block holding up to ChunkSize elements of
    /// type T and per-slot publication flags.
    struct Chunk {
        alignas(T) char data[sizeof(T) * ChunkSize];
        std::atomic<uint8_t> constructed[ChunkSize]{};

        T* get(size_t idx) { return reinterpret_cast<T*>(data + idx * sizeof(T)); }
        const T* get(size_t idx) const {
            return reinterpret_cast<const T*>(data + idx * sizeof(T));
        }
    };

    detail::SegmentedChunkTable<Chunk, MaxChunks> table;

    /// Atomic count of reserved element slots (incremented during
    /// emplace_back_indexed reservation).
    alignas(64) std::atomic<size_t> reservedSize = 0;

public:
    SegmentedVector() = default;

    /// Destroys all constructed elements and frees all allocated chunk blocks.
    ~SegmentedVector() {
        table.destroyAll([](Chunk* chunk) {
            for (size_t e = 0; e < ChunkSize; ++e) {
                if (chunk->constructed[e].load(std::memory_order_relaxed)) {
                    chunk->get(e)->~T();
                }
            }
        });
    }

    SegmentedVector(const SegmentedVector&) = delete;
    SegmentedVector& operator=(const SegmentedVector&) = delete;

    /// @brief Constructs a new element in-place and returns its reserved
    /// index alongside a reference to the constructed element.
    template<typename... Args>
    std::pair<size_t, T&> emplace_back_indexed(Args&&... args) {
        size_t idx = reservedSize.fetch_add(1, std::memory_order_relaxed);
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        Chunk* chunk = table.getOrCreate(chunkIdx);

        T* ptr = chunk->get(elemIdx);
        new (ptr) T(std::forward<Args>(args)...);
        chunk->constructed[elemIdx].store(1, std::memory_order_release);

        return {idx, *ptr};
    }

    /// @brief Constructs a new element in-place at the end of the vector.
    template<typename... Args>
    T& emplace_back(Args&&... args) {
        return emplace_back_indexed(std::forward<Args>(args)...).second;
    }

    /// Appends a copy of val.
    void push_back(const T& val) { emplace_back(val); }
    /// Appends val by moving.
    void push_back(T&& val) { emplace_back(std::move(val)); }

    /// @brief Returns a const pointer to the element at the given index, or
    /// nullptr if not yet published or out of bounds.
    ///
    /// Safe to call concurrently without locking and without reading
    /// `reservedSize`. Uses acquire loads on chunk directory and slot state.
    const T* find(size_t idx) const {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        const Chunk* chunk = table.find(chunkIdx);
        if (!chunk || !chunk->constructed[elemIdx].load(std::memory_order_acquire))
            return nullptr;
        return chunk->get(elemIdx);
    }

    /// @brief Returns a const reference to the element at index `idx`. Asserts if
    /// not published or out of bounds.
    const T& operator[](size_t idx) const {
        const T* ptr = find(idx);
        SLANG_ASSERT(ptr != nullptr);
        return *ptr;
    }

    /// @brief Returns a mutable pointer to the element at the given index, or
    /// nullptr if not yet published or out of bounds.
    /// @warning Resolving the element address is lock-free, but mutating the
    /// element concurrently with other readers or writers requires external
    /// synchronization (or atomic members inside `T`).
    T* find_mutable(size_t idx) {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        Chunk* chunk = table.findMutable(chunkIdx);
        if (!chunk || !chunk->constructed[elemIdx].load(std::memory_order_acquire))
            return nullptr;
        return chunk->get(elemIdx);
    }

    /// @brief Returns a mutable reference to the element at index `idx`. Asserts
    /// if not published or out of bounds.
    /// @warning Resolving the element address is lock-free, but mutating the
    /// element concurrently with other readers or writers requires external
    /// synchronization (or atomic members inside `T`).
    T& operator[](size_t idx) {
        T* ptr = find_mutable(idx);
        SLANG_ASSERT(ptr != nullptr);
        return *ptr;
    }

    /// Returns the reserved slot upper bound. Concurrent readers should probe
    /// elements via `find(idx)` rather than assuming every index `< size()` is
    /// already published.
    size_t size() const {
        return std::min(reservedSize.load(std::memory_order_acquire), ChunkSize * MaxChunks);
    }
    /// Returns true if size() is 0.
    bool empty() const { return size() == 0; }
};

/// @brief A lock-free, sparse-friendly, thread-safe indexed segmented vector.
///
/// Designed for dense or arbitrary 0-based integer indices (such as interned
/// `PathID` tables) populated out of order by concurrent worker threads.
/// Each slot maintains a three-state atomic flag (`0 = empty`,
/// `1 = constructing`, `2 = published`) so readers can inspect `find(idx)`
/// completely lock-free without acquiring any mutex.
template<typename T, size_t ChunkSize = 1024, size_t MaxChunks = 65536>
class ConcurrentIndexedVector {
    struct Chunk {
        alignas(T) char data[sizeof(T) * ChunkSize];
        std::atomic<uint8_t> state[ChunkSize]{};

        T* get(size_t idx) { return reinterpret_cast<T*>(data + idx * sizeof(T)); }
        const T* get(size_t idx) const {
            return reinterpret_cast<const T*>(data + idx * sizeof(T));
        }
    };

    detail::SegmentedChunkTable<Chunk, MaxChunks> table;

public:
    ConcurrentIndexedVector() = default;

    ~ConcurrentIndexedVector() {
        table.destroyAll([](Chunk* chunk) {
            for (size_t e = 0; e < ChunkSize; ++e) {
                if (chunk->state[e].load(std::memory_order_relaxed) == 2) {
                    chunk->get(e)->~T();
                }
            }
        });
    }

    ConcurrentIndexedVector(const ConcurrentIndexedVector&) = delete;
    ConcurrentIndexedVector& operator=(const ConcurrentIndexedVector&) = delete;

    /// @brief Returns a const pointer to the published element at `idx`, or
    /// nullptr if not yet published or out of bounds. Lock-free.
    const T* find(size_t idx) const {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        const Chunk* chunk = table.find(chunkIdx);
        if (!chunk || chunk->state[elemIdx].load(std::memory_order_acquire) != 2)
            return nullptr;
        return chunk->get(elemIdx);
    }

    /// @brief Inserts or returns the existing element at `idx` in a thread-safe
    /// manner. If multiple threads race on `idx`, exactly one constructs `T`
    /// while contenders wait for publication and return the winning element.
    template<typename... Args>
    const T& emplace(size_t idx, Args&&... args) {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;
        Chunk* chunk = table.getOrCreate(chunkIdx);

        while (true) {
            uint8_t state = chunk->state[elemIdx].load(std::memory_order_acquire);
            if (state == 2)
                return *chunk->get(elemIdx);

            if (state == 0 && chunk->state[elemIdx].compare_exchange_strong(
                                  state, 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                T* ptr = chunk->get(elemIdx);
#if __cpp_exceptions
                try {
                    new (ptr) T(std::forward<Args>(args)...);
                }
                catch (...) {
                    chunk->state[elemIdx].store(0, std::memory_order_release);
                    throw;
                }
#else
                new (ptr) T(std::forward<Args>(args)...);
#endif
                chunk->state[elemIdx].store(2, std::memory_order_release);
                return *ptr;
            }

#if defined(SLANG_USE_THREADS)
            std::this_thread::yield();
#endif
        }
    }
};

} // namespace slang
