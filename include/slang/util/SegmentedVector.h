//------------------------------------------------------------------------------
//! @file SegmentedVector.h
//! @brief Concurrent pointer-stable segmented containers with lock-free reads
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <memory>
#include <new>
#include <stdexcept>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <type_traits>
#include <utility>

#include "slang/util/Util.h"

namespace slang {

namespace detail {

struct SegmentedVectorTestAccess;

// Two-level lazy chunk pointer table (L1Size * L2Size >= MaxChunks).
// Allocates only L1Size atomic pointers up front and CAS-allocates ChunkBlocks
// and Chunks on first touch.
template<typename Chunk, size_t MaxChunks>
struct SegmentedChunkTable {
    static_assert(MaxChunks > 0, "MaxChunks must be positive");
    static constexpr size_t L2Size = 256;
    static constexpr size_t L1Size = (MaxChunks - 1) / L2Size + 1;

    struct ChunkBlock {
        std::atomic<Chunk*> slots[L2Size]{};
    };

    std::unique_ptr<std::atomic<ChunkBlock*>[]> dir = std::make_unique<std::atomic<ChunkBlock*>[]>(
        L1Size);

    const Chunk* find(size_t chunkIdx) const noexcept {
        if (chunkIdx >= MaxChunks)
            return nullptr;

        size_t l1 = chunkIdx / L2Size;
        size_t l2 = chunkIdx % L2Size;

        ChunkBlock* block = dir[l1].load(std::memory_order_acquire);
        if (!block)
            return nullptr;

        return block->slots[l2].load(std::memory_order_acquire);
    }

    Chunk* findMutable(size_t chunkIdx) noexcept { return const_cast<Chunk*>(find(chunkIdx)); }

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

/// @brief Lock-free, append-only segmented vector with pointer stability.
///
/// Elements are stored in fixed-size chunks indexed by a lazily allocated two-level
/// directory, so growth never moves existing elements or invalidates pointers.
/// Writers reserve indices atomically and publish each slot individually with
/// release semantics, allowing lock-free concurrent reads via find() or find_mutable().
///
/// @note If `T`'s constructor throws (in `emplace_back()`, `emplace_back_indexed()`,
/// or `push_back()`) or chunk allocation throws `std::bad_alloc`, the reserved slot
/// remains unpublished permanently: `find()` returns `nullptr` for that index,
/// `size()` still counts the reserved index (keeping `empty() == false`), and the
/// slot is never destroyed on teardown.
///
/// @tparam T Element type.
/// @tparam ChunkSize Number of elements per chunk (default 1024).
/// @tparam MaxChunks Maximum number of chunks supported (default 65536).
template<typename T, size_t ChunkSize = 1024, size_t MaxChunks = 65536>
class SegmentedVector {
    static_assert(ChunkSize > 0 && MaxChunks > 0, "ChunkSize and MaxChunks must be positive");
    // Leave upper-half size_t headroom so concurrent fetch_add(1) overshoot before
    // fetch_sub(1) rollback cannot wrap reservedSize around to 0.
    static_assert(MaxChunks <= (std::numeric_limits<size_t>::max() / 2) / ChunkSize,
                  "Segmented container capacity exceeds safe size_t headroom");
    static constexpr size_t MaxCapacity = ChunkSize * MaxChunks;

#ifdef _MSC_VER
#    pragma warning(push)
// C4324: structure was padded due to alignment specifier.
// Expected when Chunk::data uses alignas(T) and trailing per-slot atomic
// metadata requires tail padding to alignof(T).
#    pragma warning(disable : 4324)
#endif
    struct Chunk {
        // User-provided empty constructor intentionally leaves `data` uninitialized
        // under std::make_unique<Chunk>() while zero-initializing slot flags.
        Chunk() noexcept {}
        alignas(T) std::byte data[sizeof(T) * ChunkSize];
        std::atomic<uint8_t> constructed[ChunkSize]{};

        void* rawSlot(size_t idx) noexcept { return data + idx * sizeof(T); }
        T* get(size_t idx) noexcept {
            return std::launder(reinterpret_cast<T*>(data + idx * sizeof(T)));
        }
        const T* get(size_t idx) const noexcept {
            return std::launder(reinterpret_cast<const T*>(data + idx * sizeof(T)));
        }
    };
#ifdef _MSC_VER
#    pragma warning(pop)
#endif

    detail::SegmentedChunkTable<Chunk, MaxChunks> table;
    std::atomic<size_t> reservedSize = 0;

public:
    using value_type = T;
    using size_type = size_t;

    SegmentedVector() = default;

    ~SegmentedVector() {
        if constexpr (std::is_trivially_destructible_v<T>) {
            table.destroyAll([](Chunk*) {});
        }
        else {
            table.destroyAll([](Chunk* chunk) {
                for (size_t e = 0; e < ChunkSize; ++e) {
                    if (chunk->constructed[e].load(std::memory_order_relaxed)) {
                        chunk->get(e)->~T();
                    }
                }
            });
        }
    }

    SegmentedVector(const SegmentedVector&) = delete;
    SegmentedVector& operator=(const SegmentedVector&) = delete;

    /// Constructs a new element in-place and returns `{index, ref}`.
    ///
    /// @throws std::length_error If capacity (`ChunkSize * MaxChunks`) is exceeded.
    /// @warning The slot is published before returning; mutating the returned reference
    /// concurrently with readers requires external synchronization (or atomic members in T).
    template<typename... Args>
    std::pair<size_t, T&> emplace_back_indexed(Args&&... args) {
        if (reservedSize.load(std::memory_order_relaxed) >= MaxCapacity) {
            SLANG_THROW(std::length_error("Segmented container capacity exceeded"));
        }
        size_t idx = reservedSize.fetch_add(1, std::memory_order_relaxed);
        if (idx >= MaxCapacity) {
            reservedSize.fetch_sub(1, std::memory_order_relaxed);
            SLANG_THROW(std::length_error("Segmented container capacity exceeded"));
        }
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        Chunk* chunk = table.getOrCreate(chunkIdx);

        T* ptr = ::new (chunk->rawSlot(elemIdx)) T(std::forward<Args>(args)...);
        chunk->constructed[elemIdx].store(1, std::memory_order_release);

        return {idx, *ptr};
    }

    /// Constructs a new element in-place at the end of the vector.
    ///
    /// @throws std::length_error If capacity (`ChunkSize * MaxChunks`) is exceeded.
    /// @warning The slot is published before returning; mutating the returned reference
    /// concurrently with readers requires external synchronization (or atomic members in T).
    template<typename... Args>
    T& emplace_back(Args&&... args) {
        return emplace_back_indexed(std::forward<Args>(args)...).second;
    }

    /// Appends a copy of @a val.
    ///
    /// @throws std::length_error If capacity (`ChunkSize * MaxChunks`) is exceeded.
    void push_back(const T& val) { emplace_back(val); }

    /// Appends @a val by moving.
    ///
    /// @throws std::length_error If capacity (`ChunkSize * MaxChunks`) is exceeded.
    void push_back(T&& val) { emplace_back(std::move(val)); }

    /// Returns a pointer to the element at @a idx, or nullptr if unpublished or out of bounds.
    /// Lock-free and safe to call concurrently with writers.
    [[nodiscard]] const T* find(size_t idx) const noexcept {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        const Chunk* chunk = table.find(chunkIdx);
        if (!chunk || !chunk->constructed[elemIdx].load(std::memory_order_acquire))
            return nullptr;

        return chunk->get(elemIdx);
    }

    /// Returns a mutable pointer to the element at @a idx, or nullptr if unpublished or out of
    /// bounds.
    ///
    /// @warning Address lookup is lock-free, but mutating the element concurrently requires
    /// external synchronization (or atomic members in T).
    [[nodiscard]] T* find_mutable(size_t idx) noexcept {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        Chunk* chunk = table.findMutable(chunkIdx);
        if (!chunk || !chunk->constructed[elemIdx].load(std::memory_order_acquire))
            return nullptr;

        return chunk->get(elemIdx);
    }

    /// Returns an upper bound on reserved slots.
    /// Callers must probe slots with find() rather than assuming every index below
    /// size() is published (indices may still be constructing concurrently or may be
    /// permanently unpublished after a throwing append).
    [[nodiscard]] size_t size() const noexcept {
        return std::min(reservedSize.load(std::memory_order_relaxed), MaxCapacity);
    }

    /// Returns true if no slots have been reserved.
    [[nodiscard]] bool empty() const noexcept { return size() == 0; }
};

/// @brief Segmented vector supporting lock-free reads and sparse concurrent indexed insertion.
///
/// Intended for integer-keyed lookup tables (such as interned ID caches) populated
/// concurrently in arbitrary index order. Each slot uses a three-state atomic
/// machine (`0 = empty`, `1 = constructing`, `2 = published`) so readers can
/// query find() without locks, racing writers serialize construction attempts on
/// each slot, and at most one successful construction publishes per slot (a throwing
/// constructor rolls back to empty so another caller may retry).
///
/// @tparam T Element type.
/// @tparam ChunkSize Number of elements per chunk (default 1024).
/// @tparam MaxChunks Maximum number of chunks supported (default 65536).
template<typename T, size_t ChunkSize = 1024, size_t MaxChunks = 65536>
class ConcurrentIndexedVector {
    static_assert(ChunkSize > 0 && MaxChunks > 0, "ChunkSize and MaxChunks must be positive");
    static_assert(MaxChunks <= std::numeric_limits<size_t>::max() / ChunkSize,
                  "Segmented container capacity overflows size_t");

#ifdef _MSC_VER
#    pragma warning(push)
// C4324: structure was padded due to alignment specifier.
// Expected when Chunk::data uses alignas(T) and trailing per-slot atomic
// metadata requires tail padding to alignof(T).
#    pragma warning(disable : 4324)
#endif
    struct Chunk {
        // User-provided empty constructor intentionally leaves `data` uninitialized
        // under std::make_unique<Chunk>() while zero-initializing slot states.
        Chunk() noexcept {}
        alignas(T) std::byte data[sizeof(T) * ChunkSize];
        std::atomic<uint8_t> state[ChunkSize]{};

        void* rawSlot(size_t idx) noexcept { return data + idx * sizeof(T); }
        T* get(size_t idx) noexcept {
            return std::launder(reinterpret_cast<T*>(data + idx * sizeof(T)));
        }
        const T* get(size_t idx) const noexcept {
            return std::launder(reinterpret_cast<const T*>(data + idx * sizeof(T)));
        }
    };
#ifdef _MSC_VER
#    pragma warning(pop)
#endif

    detail::SegmentedChunkTable<Chunk, MaxChunks> table;

    friend struct detail::SegmentedVectorTestAccess;

    template<bool AllowThreads, typename... Args>
    const T& emplaceImpl(size_t idx, Args&&... args) {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        Chunk* chunk = table.getOrCreate(chunkIdx);

        while (true) {
            uint8_t state = chunk->state[elemIdx].load(std::memory_order_acquire);
            if (state == 2)
                return *chunk->get(elemIdx);

            if (state == 0) {
                if (chunk->state[elemIdx].compare_exchange_strong(
                        state, 1, std::memory_order_acq_rel, std::memory_order_acquire)) {
                    T* ptr = nullptr;

#if __cpp_exceptions
                    try {
                        ptr = ::new (chunk->rawSlot(elemIdx)) T(std::forward<Args>(args)...);
                    }
                    catch (...) {
                        chunk->state[elemIdx].store(0, std::memory_order_release);
                        throw;
                    }
#else
                    ptr = ::new (chunk->rawSlot(elemIdx)) T(std::forward<Args>(args)...);
#endif

                    chunk->state[elemIdx].store(2, std::memory_order_release);
                    return *ptr;
                }
                // CAS failure loads the current state with acquire semantics; if a
                // competing writer already finished publishing (state == 2), return
                // the published element immediately without yielding.
                if (state == 2)
                    return *chunk->get(elemIdx);
            }

            if constexpr (AllowThreads) {
#if defined(SLANG_USE_THREADS)
                std::this_thread::yield();
#else
                SLANG_UNREACHABLE;
#endif
            }
            else {
                SLANG_THROW(std::logic_error("Re-entrant emplace on the same index"));
            }
        }
    }

public:
    using value_type = T;
    using size_type = size_t;

    ConcurrentIndexedVector() = default;

    ~ConcurrentIndexedVector() {
        if constexpr (std::is_trivially_destructible_v<T>) {
            table.destroyAll([](Chunk*) {});
        }
        else {
            table.destroyAll([](Chunk* chunk) {
                for (size_t e = 0; e < ChunkSize; ++e) {
                    if (chunk->state[e].load(std::memory_order_relaxed) == 2) {
                        chunk->get(e)->~T();
                    }
                }
            });
        }
    }

    ConcurrentIndexedVector(const ConcurrentIndexedVector&) = delete;
    ConcurrentIndexedVector& operator=(const ConcurrentIndexedVector&) = delete;

    /// Returns a pointer to the published element at @a idx, or nullptr if unpublished
    /// or out of bounds. Lock-free.
    [[nodiscard]] const T* find(size_t idx) const noexcept {
        size_t chunkIdx = idx / ChunkSize;
        size_t elemIdx = idx % ChunkSize;

        const Chunk* chunk = table.find(chunkIdx);
        if (!chunk || chunk->state[elemIdx].load(std::memory_order_acquire) != 2)
            return nullptr;

        return chunk->get(elemIdx);
    }

    /// Inserts an element at @a idx if empty, or returns the existing published element.
    ///
    /// @throws std::length_error If @a idx is at least `ChunkSize * MaxChunks`.
    /// @note Under contention, one caller at a time constructs `T` while contenders
    /// spin-yield for publication; if construction throws, the slot rolls back to empty
    /// so another caller may retry. Constructors must be short, non-blocking, and must
    /// not re-entrantly call `emplace()` on the same @a idx (re-entrancy livelocks
    /// indefinitely when `SLANG_USE_THREADS` is enabled, and throws `std::logic_error`
    /// or aborts under `-fno-exceptions` when `SLANG_USE_THREADS` is disabled).
    template<typename... Args>
    const T& emplace(size_t idx, Args&&... args) {
#if defined(SLANG_USE_THREADS)
        return emplaceImpl<true>(idx, std::forward<Args>(args)...);
#else
        return emplaceImpl<false>(idx, std::forward<Args>(args)...);
#endif
    }
};

} // namespace slang
