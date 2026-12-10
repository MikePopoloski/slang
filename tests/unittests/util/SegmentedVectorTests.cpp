// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <atomic>
#if defined(SLANG_USE_THREADS)
#    include <chrono>
#endif
#include <cstdint>
#include <limits>
#include <memory>
#include <stdexcept>
#include <string>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <type_traits>
#include <vector>

#include "slang/util/SegmentedVector.h"

namespace slang::detail {
struct SegmentedVectorTestAccess {
    template<typename Vec, typename... Args>
    static decltype(auto) emplaceSingleThreaded(Vec& vec, size_t idx, Args&&... args) {
        return vec.template emplaceImpl<false>(idx, std::forward<Args>(args)...);
    }
};
} // namespace slang::detail

namespace {

#ifdef _MSC_VER
#    pragma warning(push)
#    pragma warning(disable : 4324)
#endif
struct alignas(64) OverAlignedItem {
    int id = 0;
    std::string label;

    OverAlignedItem(int id_, std::string label_) : id(id_), label(std::move(label_)) {}
};
#ifdef _MSC_VER
#    pragma warning(pop)
#endif

struct TrackedObject {
    int value = 0;
    std::atomic<int>* liveCount = nullptr;
    std::atomic<int>* dtorCount = nullptr;

    TrackedObject(int v, std::atomic<int>* live, std::atomic<int>* dtors) :
        value(v), liveCount(live), dtorCount(dtors) {
        if (liveCount)
            liveCount->fetch_add(1, std::memory_order_relaxed);
    }

    TrackedObject(const TrackedObject&) = delete;
    TrackedObject& operator=(const TrackedObject&) = delete;

    ~TrackedObject() {
        if (liveCount)
            liveCount->fetch_sub(1, std::memory_order_relaxed);
        if (dtorCount)
            dtorCount->fetch_add(1, std::memory_order_relaxed);
    }
};

} // namespace

TEST_CASE("SegmentedVector - basic operations, pointer stability, and mutability") {
    using Vec = SegmentedVector<std::string, 4, 32>;
    static_assert(std::is_same_v<Vec::value_type, std::string>);
    static_assert(std::is_same_v<Vec::size_type, size_t>);
    using IdxVec = ConcurrentIndexedVector<std::string, 4, 32>;
    static_assert(std::is_same_v<IdxVec::value_type, std::string>);
    static_assert(std::is_same_v<IdxVec::size_type, size_t>);

    Vec vec;
    CHECK(vec.empty());
    CHECK(vec.size() == 0);
    CHECK(vec.find(0) == nullptr);
    CHECK(vec.find_mutable(0) == nullptr);

    std::string first = "elem_0";
    vec.push_back(first);
    vec.push_back(std::string("elem_1"));
    auto& ref2 = vec.emplace_back(size_t(4), 'x');
    auto [idx3, ref3] = vec.emplace_back_indexed("elem_3");

    CHECK(!vec.empty());
    CHECK(vec.size() == 4);
    CHECK(ref2 == "xxxx");
    CHECK(idx3 == 3);
    CHECK(ref3 == "elem_3");

    // Capture raw pointers before growing across many chunk boundaries.
    const std::string* ptr0 = vec.find(0);
    const std::string* ptr3 = vec.find(3);
    REQUIRE(ptr0 != nullptr);
    REQUIRE(ptr3 != nullptr);

    for (int i = 4; i < 64; ++i) {
        vec.push_back("elem_" + std::to_string(i));
    }

    CHECK(vec.size() == 64);
    CHECK(vec.find(0) == ptr0);
    CHECK(vec.find(3) == ptr3);
    CHECK(*ptr0 == "elem_0");
    CHECK(*ptr3 == "elem_3");

    // Mutable accessors update in place without invalidating addresses.
    std::string* mut0 = vec.find_mutable(0);
    REQUIRE(mut0 == ptr0);
    *mut0 = "updated_0";
    REQUIRE(vec.find(0) != nullptr);
    CHECK(*vec.find(0) == "updated_0");

    std::string* mut10 = vec.find_mutable(10);
    REQUIRE(mut10 != nullptr);
    *mut10 = "updated_10";
    const auto& constVec = vec;
    REQUIRE(constVec.find(10) != nullptr);
    CHECK(*constVec.find(10) == "updated_10");
    CHECK(constVec.find(64) == nullptr);
    CHECK(constVec.find(10000) == nullptr);
}

TEST_CASE("SegmentedVector - move-only, over-aligned, and destructor-tracked types") {
    // Move-only elements (std::unique_ptr)
    {
        SegmentedVector<std::unique_ptr<int>, 4, 8> ptrVec;
        for (int i = 0; i < 12; ++i) {
            ptrVec.push_back(std::make_unique<int>(i * 7));
        }

        CHECK(ptrVec.size() == 12);
        for (size_t i = 0; i < 12; ++i) {
            const auto* slot = ptrVec.find(i);
            REQUIRE(slot != nullptr);
            REQUIRE(*slot != nullptr);
            CHECK(**slot == static_cast<int>(i) * 7);
        }
    }

    // Over-aligned elements preserve required alignment across chunk slots.
    {
        SegmentedVector<OverAlignedItem, 4, 8> alignedVec;
        for (int i = 0; i < 10; ++i) {
            auto& item = alignedVec.emplace_back(i, "item_" + std::to_string(i));
            CHECK((reinterpret_cast<uintptr_t>(&item) % alignof(OverAlignedItem)) == 0);
        }

        for (size_t i = 0; i < 10; ++i) {
            const auto* item = alignedVec.find(i);
            REQUIRE(item != nullptr);
            CHECK((reinterpret_cast<uintptr_t>(item) % alignof(OverAlignedItem)) == 0);
            CHECK(item->id == static_cast<int>(i));
            CHECK(item->label == "item_" + std::to_string(i));
        }
    }

    // Exact destructor accounting across multiple chunks.
    {
        std::atomic<int> live{0};
        std::atomic<int> dtors{0};
        {
            SegmentedVector<TrackedObject, 4, 8> tracked;
            for (int i = 0; i < 17; ++i) {
                tracked.emplace_back(i, &live, &dtors);
            }
            CHECK(live.load() == 17);
            CHECK(dtors.load() == 0);
        }
        CHECK(live.load() == 0);
        CHECK(dtors.load() == 17);
    }
}

TEST_CASE("SegmentedVector and ConcurrentIndexedVector - capacity bounds") {
    SegmentedVector<int, 4, 2> smallVec;
    for (int i = 0; i < 8; ++i) {
        smallVec.push_back(i);
    }

    CHECK(smallVec.size() == 8);
    REQUIRE(smallVec.find(7) != nullptr);
    CHECK(*smallVec.find(7) == 7);
    CHECK(smallVec.find(8) == nullptr);
    CHECK(smallVec.find(999) == nullptr);

    ConcurrentIndexedVector<int, 4, 2> smallIdxVec;
    CHECK(smallIdxVec.emplace(7, 77) == 77);
    CHECK(smallIdxVec.find(7) != nullptr);
    CHECK(smallIdxVec.find(8) == nullptr);
    CHECK(smallIdxVec.find(999) == nullptr);

#if __cpp_exceptions
    CHECK_THROWS_AS(smallVec.push_back(99), std::length_error);
    CHECK(smallVec.size() == 8);
    REQUIRE(smallVec.find(7) != nullptr);
    CHECK(*smallVec.find(7) == 7);

    CHECK_THROWS_AS(smallIdxVec.emplace(8, 88), std::length_error);
    CHECK(*smallIdxVec.find(7) == 77);
#endif
}

TEST_CASE("ConcurrentIndexedVector - idempotent emplace and sparse destructor accounting") {
    std::atomic<int> live{0};
    std::atomic<int> dtors{0};
    {
        ConcurrentIndexedVector<TrackedObject, 4, 16> vec;
        const auto& first = vec.emplace(13, 100, &live, &dtors);
        const auto& second = vec.emplace(13, 200, &live, &dtors);

        CHECK(&first == &second);
        CHECK(first.value == 100);
        CHECK(live.load() == 1);

        const auto& other = vec.emplace(41, 300, &live, &dtors);
        CHECK(other.value == 300);
        CHECK(live.load() == 2);
        CHECK(vec.find(0) == nullptr);
        CHECK(vec.find(12) == nullptr);
        CHECK(vec.find(13) == &first);
        CHECK(vec.find(41) == &other);
    }

    CHECK(live.load() == 0);
    CHECK(dtors.load() == 2);

    // Move-only elements (std::unique_ptr) on ConcurrentIndexedVector
    {
        ConcurrentIndexedVector<std::unique_ptr<int>, 4, 8> ptrVec;
        for (size_t i = 0; i < 12; ++i) {
            const auto& slot = ptrVec.emplace(i * 2,
                                              std::make_unique<int>(static_cast<int>(i * 9)));
            REQUIRE(slot != nullptr);
            CHECK(*slot == static_cast<int>(i * 9));
        }

        // Calling emplace on an already-occupied slot must not move from the losing caller's arg.
        auto losingArg = std::make_unique<int>(999);
        const auto& existingSlot = ptrVec.emplace(4, std::move(losingArg));
        REQUIRE(existingSlot != nullptr);
        CHECK(*existingSlot == 18);
        REQUIRE(losingArg != nullptr); // NOLINT(bugprone-use-after-move)
        CHECK(*losingArg == 999);      // NOLINT(bugprone-use-after-move)

        // SIZE_MAX boundary lookup returns nullptr without overflowing chunk/element arithmetic.
        CHECK(ptrVec.find(std::numeric_limits<size_t>::max()) == nullptr);
        SegmentedVector<int, 4, 8> boundVec;
        CHECK(boundVec.find(std::numeric_limits<size_t>::max()) == nullptr);
#if __cpp_exceptions
        CHECK_THROWS_AS(ptrVec.emplace(std::numeric_limits<size_t>::max(), nullptr),
                        std::length_error);
#endif

        for (size_t i = 0; i < 12; ++i) {
            const auto* found = ptrVec.find(i * 2);
            REQUIRE(found != nullptr);
            REQUIRE(*found != nullptr);
            CHECK(**found == static_cast<int>(i * 9));
            CHECK(ptrVec.find(i * 2 + 1) == nullptr);
        }
    }

    // Over-aligned elements preserve required alignment across ConcurrentIndexedVector slots.
    {
        ConcurrentIndexedVector<OverAlignedItem, 4, 8> alignedVec;
        for (int i = 0; i < 10; ++i) {
            const auto& item = alignedVec.emplace(static_cast<size_t>(i) * 3, i,
                                                  "idx_item_" + std::to_string(i));
            CHECK((reinterpret_cast<uintptr_t>(&item) % alignof(OverAlignedItem)) == 0);
        }

        for (int i = 0; i < 10; ++i) {
            const auto* item = alignedVec.find(static_cast<size_t>(i) * 3);
            REQUIRE(item != nullptr);
            CHECK((reinterpret_cast<uintptr_t>(item) % alignof(OverAlignedItem)) == 0);
            CHECK(item->id == i);
            CHECK(item->label == "idx_item_" + std::to_string(i));
        }
    }
}

TEST_CASE("SegmentedVector and ConcurrentIndexedVector - L1 chunk directory growth") {
    constexpr size_t Count = 300; // Crosses L2Size = 256 boundary.
    SegmentedVector<int, 1, 512> segVec;
    for (size_t i = 0; i < Count; ++i) {
        segVec.push_back(static_cast<int>(i * 3 + 1));
    }

    CHECK(segVec.size() == Count);
    for (size_t i = 0; i < Count; ++i) {
        const int* val = segVec.find(i);
        REQUIRE(val != nullptr);
        CHECK(*val == static_cast<int>(i * 3 + 1));
    }
    CHECK(segVec.find(Count) == nullptr);

    ConcurrentIndexedVector<int, 1, 512> idxVec;
    const std::vector<size_t> sparseIndices = {0, 255, 256, 257, 300, 511};
    for (size_t idx : sparseIndices) {
        idxVec.emplace(idx, static_cast<int>(idx + 42));
    }

    for (size_t idx : sparseIndices) {
        const int* val = idxVec.find(idx);
        REQUIRE(val != nullptr);
        CHECK(*val == static_cast<int>(idx + 42));
    }
    CHECK(idxVec.find(1) == nullptr);
    CHECK(idxVec.find(258) == nullptr);

    // Partial upper L1 block teardown with non-trivial TrackedObject (MaxChunks = 257 -> 1 chunk
    // in L1 block 1) on both SegmentedVector and ConcurrentIndexedVector.
    {
        std::atomic<int> live{0};
        std::atomic<int> dtors{0};
        {
            SegmentedVector<TrackedObject, 2, 257> trackedSeg;
            constexpr size_t PartialTotal = 257 * 2;
            for (size_t i = 0; i < PartialTotal; ++i) {
                trackedSeg.emplace_back(static_cast<int>(i), &live, &dtors);
            }
            CHECK(live.load() == static_cast<int>(PartialTotal));
            CHECK(trackedSeg.find(PartialTotal - 1) != nullptr);
            CHECK(trackedSeg.find(PartialTotal) == nullptr);
        }
        CHECK(live.load() == 0);
        CHECK(dtors.load() == 257 * 2);
    }

    {
        std::atomic<int> live{0};
        std::atomic<int> dtors{0};
        {
            ConcurrentIndexedVector<TrackedObject, 2, 257> trackedIdx;
            const std::vector<size_t> indices = {0, 1, 510, 511, 512, 513};
            for (size_t idx : indices) {
                (void)trackedIdx.emplace(idx, static_cast<int>(idx), &live, &dtors);
            }
            CHECK(live.load() == static_cast<int>(indices.size()));
            CHECK(trackedIdx.find(513) != nullptr);
            CHECK(trackedIdx.find(514) == nullptr);
        }
        CHECK(live.load() == 0);
        CHECK(dtors.load() == 6);
    }
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("SegmentedVector - concurrent emplace_back_indexed and lock-free readers") {
    SegmentedVector<std::pair<int, int>, 64, 64> vec;
    constexpr size_t NumWriters = 16;
    constexpr size_t ItemsPerWriter = 200;
    constexpr size_t TotalItems = NumWriters * ItemsPerWriter;

    std::vector<std::vector<int>> recorded(NumWriters, std::vector<int>(ItemsPerWriter, -1));
    std::atomic<size_t> startBarrier{0};
    std::atomic<bool> writersDone{false};
    std::atomic<bool> readerSawMismatch{false};

    std::vector<std::thread> writers;
    writers.reserve(NumWriters);
    for (size_t t = 0; t < NumWriters; ++t) {
        writers.emplace_back([&, t]() {
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < NumWriters)
                std::this_thread::yield();

            for (size_t k = 0; k < ItemsPerWriter; ++k) {
                int val = static_cast<int>(t * 1000 + k);
                auto [idx, ref] = vec.emplace_back_indexed(val, val * 3 + 7);
                const auto* found = vec.find(idx);
                if (ref.first == val && ref.second == val * 3 + 7 && found != nullptr &&
                    found->first == val && found->second == val * 3 + 7) {
                    recorded[t][k] = static_cast<int>(idx);
                }
            }
        });
    }

    // Concurrent lock-free readers continuously probe slots while writers append.
    std::vector<std::thread> readers;
    readers.reserve(4);
    for (size_t r = 0; r < 4; ++r) {
        readers.emplace_back([&, r]() {
            while (!writersDone.load(std::memory_order_acquire)) {
                size_t upper = vec.size();
                for (size_t i = r; i < upper; i += 4) {
                    if (const auto* item = vec.find(i)) {
                        if (item->second != item->first * 3 + 7) {
                            readerSawMismatch.store(true, std::memory_order_release);
                        }
                    }
                }
            }
        });
    }

    for (auto& th : writers)
        th.join();
    writersDone.store(true, std::memory_order_release);
    for (auto& th : readers)
        th.join();

    CHECK(!readerSawMismatch.load());
    CHECK(vec.size() == TotalItems);

    std::vector<bool> seenIdx(TotalItems, false);
    for (size_t t = 0; t < NumWriters; ++t) {
        for (size_t k = 0; k < ItemsPerWriter; ++k) {
            int idx = recorded[t][k];
            REQUIRE(idx >= 0);
            const auto uidx = static_cast<size_t>(idx);
            REQUIRE(uidx < TotalItems);
            CHECK(!seenIdx[uidx]);
            seenIdx[uidx] = true;

            const auto* found = vec.find(uidx);
            REQUIRE(found != nullptr);
            CHECK(found->first == static_cast<int>(t * 1000 + k));
            CHECK(found->second == found->first * 3 + 7);
        }
    }
}

TEST_CASE("SegmentedVector - concurrent L1 directory growth and find_mutable") {
    struct AtomicSlot {
        int id;
        std::atomic<int> counter;

        explicit AtomicSlot(int id_) : id(id_), counter(0) {}
    };

    // ChunkSize = 2, MaxChunks = 300 -> crosses L2Size = 256 boundary (chunks 255 -> 256+).
    SegmentedVector<AtomicSlot, 2, 300> vec;
    constexpr size_t NumWriters = 8;
    constexpr size_t ItemsPerWriter = 70; // 560 items -> 280 chunks (L1 blocks 0 and 1).
    constexpr size_t TotalItems = NumWriters * ItemsPerWriter;

    std::atomic<size_t> startBarrier{0};
    std::atomic<bool> writersDone{false};
    std::atomic<bool> readerSawInvalid{false};

    std::vector<std::thread> writers;
    writers.reserve(NumWriters);
    for (size_t t = 0; t < NumWriters; ++t) {
        writers.emplace_back([&, t]() {
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < NumWriters)
                std::this_thread::yield();

            for (size_t k = 0; k < ItemsPerWriter; ++k) {
                int id = static_cast<int>(t * ItemsPerWriter + k + 1);
                auto [idx, ref] = vec.emplace_back_indexed(id);
                (void)ref;
                if (AtomicSlot* slot = vec.find_mutable(idx)) {
                    slot->counter.fetch_add(1, std::memory_order_release);
                }
            }
        });
    }

    std::vector<std::thread> readers;
    readers.reserve(4);
    for (size_t r = 0; r < 4; ++r) {
        readers.emplace_back([&, r]() {
            while (!writersDone.load(std::memory_order_acquire)) {
                size_t upper = vec.size();
                for (size_t i = r; i < upper; i += 4) {
                    if (const AtomicSlot* slot = vec.find(i)) {
                        int c = slot->counter.load(std::memory_order_acquire);
                        if (slot->id <= 0 || slot->id > static_cast<int>(TotalItems) || c < 0 ||
                            c > 1) {
                            readerSawInvalid.store(true, std::memory_order_release);
                        }
                    }
                }
            }
        });
    }

    for (auto& th : writers)
        th.join();
    writersDone.store(true, std::memory_order_release);
    for (auto& th : readers)
        th.join();

    CHECK(!readerSawInvalid.load());
    CHECK(vec.size() == TotalItems);
    for (size_t i = 0; i < TotalItems; ++i) {
        const AtomicSlot* slot = vec.find(i);
        REQUIRE(slot != nullptr);
        CHECK(slot->id >= 1);
        CHECK(slot->id <= static_cast<int>(TotalItems));
        CHECK(slot->counter.load(std::memory_order_relaxed) == 1);
    }
    CHECK(vec.find(TotalItems) == nullptr);
}

TEST_CASE("ConcurrentIndexedVector - sparse racing emplace constructs exactly once") {
    struct OnceObject {
        int winnerId = 0;

        OnceObject(int id, std::atomic<int>& ctorCount) : winnerId(id) {
            ctorCount.fetch_add(1, std::memory_order_relaxed);
        }
    };

    ConcurrentIndexedVector<OnceObject, 16, 256> vec;
    constexpr size_t NumThreads = 16;
    constexpr size_t SharedHighIdx = 513;

    std::atomic<size_t> startBarrier{0};
    std::atomic<int> sharedCtorCount{0};
    std::atomic<int> uniqueCtorCount{0};
    std::atomic<bool> writersDone{false};
    std::atomic<bool> readerSawInvalid{false};
    std::vector<int> winners(NumThreads, -1);

    std::vector<std::thread> readers;
    readers.reserve(4);
    for (size_t r = 0; r < 4; ++r) {
        readers.emplace_back([&]() {
            while (!writersDone.load(std::memory_order_acquire)) {
                if (const OnceObject* s = vec.find(SharedHighIdx)) {
                    if (s->winnerId < 100 || s->winnerId >= 100 + static_cast<int>(NumThreads))
                        readerSawInvalid.store(true, std::memory_order_release);
                }
                for (size_t t = 0; t < NumThreads; ++t) {
                    if (const OnceObject* u = vec.find(t * 37)) {
                        if (u->winnerId != static_cast<int>(t) + 1)
                            readerSawInvalid.store(true, std::memory_order_release);
                    }
                }
            }
        });
    }

    std::vector<std::thread> threads;
    threads.reserve(NumThreads);
    for (size_t t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                std::this_thread::yield();

            winners[t] =
                vec.emplace(SharedHighIdx, static_cast<int>(t) + 100, sharedCtorCount).winnerId;
            (void)vec.emplace(t * 37, static_cast<int>(t) + 1, uniqueCtorCount);
        });
    }

    for (auto& th : threads)
        th.join();
    writersDone.store(true, std::memory_order_release);
    for (auto& th : readers)
        th.join();

    CHECK(!readerSawInvalid.load());
    CHECK(sharedCtorCount.load() == 1);
    CHECK(uniqueCtorCount.load() == static_cast<int>(NumThreads));

    const OnceObject* shared = vec.find(SharedHighIdx);
    REQUIRE(shared != nullptr);
    for (size_t t = 0; t < NumThreads; ++t) {
        CHECK(winners[t] == shared->winnerId);
        const OnceObject* unique = vec.find(t * 37);
        REQUIRE(unique != nullptr);
        CHECK(unique->winnerId == static_cast<int>(t) + 1);
    }

    CHECK(vec.find(999999) == nullptr);
}

TEST_CASE("ConcurrentIndexedVector - partial upper L1 table clamping under threads") {
    // ChunkSize = 3 (non-power-of-2), MaxChunks = 257 -> L2Size = 256, upper L1 block has 1 chunk.
    ConcurrentIndexedVector<int, 3, 257> vec;
    constexpr int NumWriters = 8;
    constexpr int NumReaders = 4;
    constexpr int TotalThreads = NumWriters + NumReaders;
    constexpr size_t MaxIdx = 257 * 3 - 1; // 770 (chunk 256, elem 2)

    std::atomic<int> startBarrier{0};
    std::atomic<int> writersDone{0};
    std::atomic<bool> readerMismatch{false};
    std::vector<std::thread> threads;
    for (int t = 0; t < NumWriters; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < TotalThreads)
                std::this_thread::yield();

            // Race across chunk 255 -> 256 boundary (indices 765..770).
            for (size_t idx = 765; idx <= MaxIdx; ++idx) {
                (void)vec.emplace(idx, static_cast<int>(idx * 5 + 1));
            }
            (void)vec.emplace(static_cast<size_t>(t) * 31, static_cast<int>(t * 100));
            writersDone.fetch_add(1, std::memory_order_release);
        });
    }
    // Concurrent find() readers racing with L1 (l1 = 0 -> 1) directory growth.
    for (int r = 0; r < NumReaders; ++r) {
        threads.emplace_back([&]() {
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < TotalThreads)
                std::this_thread::yield();

            while (writersDone.load(std::memory_order_acquire) < NumWriters) {
                for (size_t idx = 765; idx <= MaxIdx; ++idx) {
                    if (const int* val = vec.find(idx)) {
                        if (*val != static_cast<int>(idx * 5 + 1))
                            readerMismatch.store(true, std::memory_order_release);
                    }
                }
            }
        });
    }

    for (auto& th : threads)
        th.join();

    CHECK(!readerMismatch.load());
    for (size_t idx = 765; idx <= MaxIdx; ++idx) {
        const int* val = vec.find(idx);
        REQUIRE(val != nullptr);
        CHECK(*val == static_cast<int>(idx * 5 + 1));
    }
    CHECK(vec.find(MaxIdx + 1) == nullptr);
    CHECK(vec.find(MaxIdx + 100) == nullptr);
#    if __cpp_exceptions
    CHECK_THROWS_AS(vec.emplace(MaxIdx + 1, 0), std::length_error);
#    endif
}
#endif

#if __cpp_exceptions
TEST_CASE("SegmentedVector and ConcurrentIndexedVector - exception safety") {
    struct ThrowProbe {
        int value = 0;
        std::atomic<int>* dtors = nullptr;

        ThrowProbe(int v, bool shouldThrow, std::atomic<int>* dtorCounter) :
            value(v), dtors(dtorCounter) {
            if (shouldThrow) {
                throw std::runtime_error("boom");
            }
        }

        ~ThrowProbe() {
            if (dtors) {
                dtors->fetch_add(1, std::memory_order_relaxed);
            }
        }
    };

    // 1. SegmentedVector leaves failed slot unpublished and skips ~T().
    {
        std::atomic<int> dtors{0};
        {
            SegmentedVector<ThrowProbe, 4, 4> vec;
            auto [idx0, ref0] = vec.emplace_back_indexed(10, false, &dtors);
            CHECK(idx0 == 0);
            CHECK(ref0.value == 10);

            CHECK_THROWS_AS(vec.emplace_back_indexed(20, true, &dtors), std::runtime_error);
            CHECK(vec.find(1) == nullptr);

            auto [idx2, ref2] = vec.emplace_back_indexed(30, false, &dtors);
            CHECK(idx2 == 2);
            CHECK(ref2.value == 30);
            CHECK(vec.size() == 3);

            REQUIRE(vec.find(0) != nullptr);
            CHECK(vec.find(0)->value == 10);
            CHECK(vec.find(1) == nullptr);
            REQUIRE(vec.find(2) != nullptr);
            CHECK(vec.find(2)->value == 30);
        }
        CHECK(dtors.load() == 2);
    }

    // 2. Throwing on slot 0 of an empty SegmentedVector reserves slot 0 without publishing it.
    {
        std::atomic<int> dtors{0};
        {
            SegmentedVector<ThrowProbe, 4, 4> vec;
            CHECK(vec.empty());
            CHECK_THROWS_AS(vec.emplace_back(1, true, &dtors), std::runtime_error);
            CHECK(vec.size() == 1);
            CHECK(!vec.empty());
            CHECK(vec.find(0) == nullptr);

            auto [idx1, ref1] = vec.emplace_back_indexed(2, false, &dtors);
            CHECK(idx1 == 1);
            CHECK(ref1.value == 2);
            CHECK(vec.find(0) == nullptr);
            REQUIRE(vec.find(1) != nullptr);
            CHECK(vec.find(1)->value == 2);
        }
        CHECK(dtors.load() == 1);
    }

    // 3. ConcurrentIndexedVector rolls state back to empty on throw so retry succeeds,
    // including for types with const members (exercising std::launder reuse).
    {
        struct ConstMemberProbe {
            const int value;

            ConstMemberProbe(int v, bool shouldThrow) : value(v) {
                if (shouldThrow) {
                    throw std::runtime_error("const-member-boom");
                }
            }
        };

        std::atomic<int> dtors{0};
        {
            ConcurrentIndexedVector<ThrowProbe, 4, 4> idxVec;
            CHECK_THROWS_AS(idxVec.emplace(1, 99, true, &dtors), std::runtime_error);
            CHECK(idxVec.find(1) == nullptr);

            const auto& published = idxVec.emplace(1, 42, false, &dtors);
            CHECK(published.value == 42);
            REQUIRE(idxVec.find(1) != nullptr);
            CHECK(idxVec.find(1)->value == 42);
        }
        CHECK(dtors.load() == 1);

        ConcurrentIndexedVector<ConstMemberProbe, 4, 4> constVec;
        CHECK_THROWS_AS(constVec.emplace(3, 101, true), std::runtime_error);
        CHECK(constVec.find(3) == nullptr);
        const auto& reused = constVec.emplace(3, 202, false);
        CHECK(reused.value == 202);
        REQUIRE(constVec.find(3) != nullptr);
        CHECK(constVec.find(3)->value == 202);
    }
}

TEST_CASE("ConcurrentIndexedVector - single-threaded re-entrant emplace fails fast (all configs)") {
    struct ReentrantProbe {
        explicit ReentrantProbe(ConcurrentIndexedVector<ReentrantProbe, 4, 4>& vec, size_t idx) {
            (void)slang::detail::SegmentedVectorTestAccess::emplaceSingleThreaded(vec, idx, vec,
                                                                                  idx);
        }
    };

    ConcurrentIndexedVector<ReentrantProbe, 4, 4> vec;
    CHECK_THROWS_AS(slang::detail::SegmentedVectorTestAccess::emplaceSingleThreaded(vec, 2, vec,
                                                                                    size_t(2)),
                    std::logic_error);
    CHECK(vec.find(2) == nullptr);
}

#    if defined(SLANG_USE_THREADS)
TEST_CASE("SegmentedVector - concurrent capacity overshoot rolls back cleanly") {
    constexpr size_t NumThreads = 16;
    std::atomic<int> live{0};
    std::atomic<int> dtors{0};
    {
        SegmentedVector<TrackedObject, 4, 2> vec; // MaxCapacity = 8

        std::atomic<size_t> startBarrier{0};
        std::atomic<size_t> successes{0};
        std::atomic<size_t> lengthErrors{0};

        std::vector<std::thread> threads;
        threads.reserve(NumThreads);
        for (size_t t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                    std::this_thread::yield();

                try {
                    (void)vec.emplace_back(static_cast<int>(t) + 1, &live, &dtors);
                    successes.fetch_add(1, std::memory_order_relaxed);
                }
                catch (const std::length_error&) {
                    lengthErrors.fetch_add(1, std::memory_order_relaxed);
                }
            });
        }

        for (auto& th : threads)
            th.join();

        CHECK(successes.load() == 8);
        CHECK(lengthErrors.load() == NumThreads - 8);
        CHECK(vec.size() == 8);
        CHECK(live.load() == 8);
        CHECK(dtors.load() == 0);

        std::vector<bool> seenValues(NumThreads + 1, false);
        for (size_t i = 0; i < 8; ++i) {
            const TrackedObject* val = vec.find(i);
            REQUIRE(val != nullptr);
            REQUIRE(val->value >= 1);
            REQUIRE(val->value <= static_cast<int>(NumThreads));
            const auto uval = static_cast<size_t>(val->value);
            CHECK(!seenValues[uval]);
            seenValues[uval] = true;
        }
        CHECK(vec.find(8) == nullptr);
    }
    CHECK(live.load() == 0);
    CHECK(dtors.load() == 8);
}

TEST_CASE("SegmentedVector - concurrent throwing constructors with active readers") {
    struct ConcurrentThrowItem {
        int id = 0;
        int checksum = 0;
        std::atomic<int>* dtorCount = nullptr;

        ConcurrentThrowItem(int id_, bool shouldThrow, std::atomic<int>* ctors,
                            std::atomic<int>* dtors) :
            id(id_), checksum(id_ * 17 + 3), dtorCount(dtors) {
            if (shouldThrow) {
                throw std::runtime_error("concurrent ctor throw");
            }
            ctors->fetch_add(1, std::memory_order_relaxed);
        }

        ~ConcurrentThrowItem() {
            if (dtorCount)
                dtorCount->fetch_add(1, std::memory_order_relaxed);
        }
    };

    std::atomic<int> ctorCount{0};
    std::atomic<int> dtorCount{0};
    std::atomic<int> throwCount{0};
    std::atomic<bool> writersDone{false};
    std::atomic<bool> readerSawCorrupt{false};

    {
        SegmentedVector<ConcurrentThrowItem, 8, 64> vec;
        constexpr int NumWriters = 8;
        constexpr int AttemptsPerWriter = 40;

        std::atomic<int> startBarrier{0};
        std::vector<std::thread> readers;
        for (int r = 0; r < 4; ++r) {
            readers.emplace_back([&]() {
                while (!writersDone.load(std::memory_order_acquire)) {
                    size_t upper = vec.size();
                    for (size_t i = 0; i < upper; ++i) {
                        if (const auto* item = vec.find(i)) {
                            if (item->checksum != item->id * 17 + 3)
                                readerSawCorrupt.store(true, std::memory_order_release);
                        }
                    }
                }
            });
        }

        std::vector<std::thread> writers;
        for (int t = 0; t < NumWriters; ++t) {
            writers.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumWriters)
                    std::this_thread::yield();

                for (int k = 0; k < AttemptsPerWriter; ++k) {
                    bool shouldThrow = ((t + k) % 2) == 0;
                    try {
                        (void)vec.emplace_back_indexed(t * 100 + k, shouldThrow, &ctorCount,
                                                       &dtorCount);
                    }
                    catch (const std::runtime_error&) {
                        throwCount.fetch_add(1, std::memory_order_relaxed);
                    }
                }
            });
        }

        for (auto& th : writers)
            th.join();
        writersDone.store(true, std::memory_order_release);
        for (auto& th : readers)
            th.join();

        CHECK(!readerSawCorrupt.load());
        CHECK(vec.size() == static_cast<size_t>(NumWriters * AttemptsPerWriter));
        CHECK(ctorCount.load() == (NumWriters * AttemptsPerWriter) / 2);
        CHECK(throwCount.load() == (NumWriters * AttemptsPerWriter) / 2);

        size_t published = 0;
        for (size_t i = 0; i < vec.size(); ++i) {
            if (const auto* item = vec.find(i)) {
                CHECK(item->checksum == item->id * 17 + 3);
                ++published;
            }
        }
        CHECK(published == static_cast<size_t>(ctorCount.load()));
    }

    CHECK(dtorCount.load() == ctorCount.load());
}

TEST_CASE("ConcurrentIndexedVector - contender progresses when winner ctor throws") {
    struct ContendProbe {
        int value = 0;
        std::atomic<int>* dtors = nullptr;

        ContendProbe(int v, bool shouldThrow, std::atomic<int>* dtorCounter,
                     std::atomic<bool>* entered, std::atomic<bool>* releaseThrow) :
            value(v), dtors(dtorCounter) {
            if (shouldThrow) {
                entered->store(true, std::memory_order_release);
                while (!releaseThrow->load(std::memory_order_acquire)) {
                    std::this_thread::yield();
                }
                throw std::runtime_error("winner aborted");
            }
        }

        ~ContendProbe() {
            if (dtors) {
                dtors->fetch_add(1, std::memory_order_relaxed);
            }
        }
    };

    std::atomic<int> dtors{0};
    {
        ConcurrentIndexedVector<ContendProbe, 16, 16> vec;
        std::atomic<bool> entered{false};
        std::atomic<int> contendersReady{0};
        std::atomic<bool> releaseThrow{false};
        std::atomic<bool> done{false};
        std::atomic<bool> winnerThrew{false};
        std::atomic<bool> readerSawInvalid{false};
        std::atomic<int> contenderValue0{0};
        std::atomic<int> contenderValue1{0};

        std::thread reader([&]() {
            while (!done.load(std::memory_order_acquire)) {
                if (const ContendProbe* p = vec.find(5)) {
                    if (p->value != 222)
                        readerSawInvalid.store(true, std::memory_order_release);
                }
            }
        });

        std::thread winner([&]() {
            try {
                (void)vec.emplace(5, 111, true, &dtors, &entered, &releaseThrow);
            }
            catch (const std::runtime_error&) {
                winnerThrew.store(true, std::memory_order_release);
            }
        });

        while (!entered.load(std::memory_order_acquire)) {
            std::this_thread::yield();
        }

        std::thread contender0([&]() {
            contendersReady.fetch_add(1, std::memory_order_release);
            const auto& val = vec.emplace(5, 222, false, &dtors, &entered, &releaseThrow);
            contenderValue0.store(val.value, std::memory_order_release);
        });
        std::thread contender1([&]() {
            contendersReady.fetch_add(1, std::memory_order_release);
            const auto& val = vec.emplace(5, 222, false, &dtors, &entered, &releaseThrow);
            contenderValue1.store(val.value, std::memory_order_release);
        });

        while (contendersReady.load(std::memory_order_acquire) < 2) {
            std::this_thread::yield();
        }
        // Give contenders time to enter emplace() and spin on state == 1 before winner unwinds.
        std::this_thread::sleep_for(std::chrono::milliseconds(5));
        releaseThrow.store(true, std::memory_order_release);

        winner.join();
        contender0.join();
        contender1.join();
        done.store(true, std::memory_order_release);
        reader.join();

        CHECK(!readerSawInvalid.load());
        CHECK(winnerThrew.load());
        CHECK(contenderValue0.load() == 222);
        CHECK(contenderValue1.load() == 222);
        REQUIRE(vec.find(5) != nullptr);
        CHECK(vec.find(5)->value == 222);
    }

    CHECK(dtors.load() == 1);
}
#    else
// Directly exercises the public SLANG_USE_THREADS=OFF emplace() path (complementing the
// SegmentedVectorTestAccess test above, which runs in threaded CI builds as well).
TEST_CASE("ConcurrentIndexedVector - single-threaded re-entrant emplace fails fast") {
    struct ReentrantItem {
        explicit ReentrantItem(ConcurrentIndexedVector<ReentrantItem, 4, 4>& vec, size_t idx) {
            (void)vec.emplace(idx, vec, idx);
        }
    };

    ConcurrentIndexedVector<ReentrantItem, 4, 4> vec;
    CHECK_THROWS_AS(vec.emplace(2, vec, size_t(2)), std::logic_error);
    CHECK(vec.find(2) == nullptr);
}
#    endif
#endif
