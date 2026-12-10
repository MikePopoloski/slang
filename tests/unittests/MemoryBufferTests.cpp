// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <algorithm>
#include <atomic>
#include <fstream>
#include <stdexcept>
#include <string>
#include <string_view>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#if !defined(_WIN32) && !defined(__wasi__)
#    include <unistd.h>
#endif
#include <vector>

#include "slang/text/ContentCache.h"
#include "slang/text/MemoryBuffer.h"
#include "slang/util/OS.h"

TEST_CASE("MemoryBuffer - virtual creation and trailing null normalization") {
    auto mb1 = MemoryBuffer::createVirtual("abc"sv);
    REQUIRE(mb1 != nullptr);
    CHECK(mb1->isVirtualFile());
    CHECK(!mb1->isMemoryMapped());
    CHECK(mb1->getBufferSize() == 3);
    CHECK(mb1->getAllocatedSize() == 4);
    CHECK(mb1->getBufferView() == "abc");
    CHECK(mb1->getBufferStart()[mb1->getBufferSize()] == '\0');
    mb1->evictPhysicalPages();

    // Trailing null byte edge cases: "", "\0", "hi\0", "a\0\0", "a\0b"
    auto mbEmpty = MemoryBuffer::createVirtual(""sv);
    REQUIRE(mbEmpty != nullptr);
    CHECK(mbEmpty->getBufferSize() == 0);
    CHECK(mbEmpty->getAllocatedSize() == 1);
    CHECK(mbEmpty->getBufferView().empty());
    CHECK(mbEmpty->getBufferStart()[mbEmpty->getBufferSize()] == '\0');

    auto mbSingleNull = MemoryBuffer::createVirtual(std::string_view("\0", 1));
    REQUIRE(mbSingleNull != nullptr);
    CHECK(mbSingleNull->getBufferSize() == 0);
    CHECK(mbSingleNull->getAllocatedSize() == 1);
    CHECK(mbSingleNull->getBufferView().empty());
    CHECK(mbSingleNull->getBufferStart()[mbSingleNull->getBufferSize()] == '\0');

    auto mbNull = MemoryBuffer::createVirtual(std::string_view("hi\0", 3));
    REQUIRE(mbNull != nullptr);
    CHECK(mbNull->getBufferSize() == 2);
    CHECK(mbNull->getAllocatedSize() == 3);
    CHECK(mbNull->getBufferView() == "hi");
    CHECK(mbNull->getBufferStart()[mbNull->getBufferSize()] == '\0');

    auto mbDoubleNull = MemoryBuffer::createVirtual(std::string_view("a\0\0", 3));
    REQUIRE(mbDoubleNull != nullptr);
    CHECK(mbDoubleNull->getBufferSize() == 2);
    CHECK(mbDoubleNull->getAllocatedSize() == 3);
    CHECK(mbDoubleNull->getBufferView() == std::string_view("a\0", 2));
    CHECK(mbDoubleNull->getBufferStart()[mbDoubleNull->getBufferSize()] == '\0');

    auto mbEmbeddedNull = MemoryBuffer::createVirtual(std::string_view("a\0b", 3));
    REQUIRE(mbEmbeddedNull != nullptr);
    CHECK(mbEmbeddedNull->getBufferSize() == 3);
    CHECK(mbEmbeddedNull->getAllocatedSize() == 4);
    CHECK(mbEmbeddedNull->getBufferView() == std::string_view("a\0b", 3));
    CHECK(mbEmbeddedNull->getBufferStart()[mbEmbeddedNull->getBufferSize()] == '\0');
}

TEST_CASE("MemoryBuffer - mapFile, volatile fallback, and evictPhysicalPages") {
    TempDir tempDir("slang_mb_map_test");
    size_t pageSize = 4096;
#if !defined(_WIN32) && !defined(__wasi__)
    long ps = ::sysconf(_SC_PAGESIZE);
    if (ps > 0)
        pageSize = static_cast<size_t>(ps);
#endif
    const size_t payloadSize = std::max<size_t>(16 * 1024, pageSize) + 77;

    auto largePath = tempDir.path / "large.sv";
    std::string payload(payloadSize, 'x');
    payload.back() = '\n';
    {
        std::ofstream out(largePath, std::ios::binary);
        REQUIRE(out.is_open());
        out.write(payload.data(), static_cast<std::streamsize>(payload.size()));
        REQUIRE(out.good());
    }

    auto mapped = MemoryBuffer::mapFile(largePath, /* isVolatile */ false);
    REQUIRE(mapped.has_value());
    CHECK(!(*mapped)->isVirtualFile());
#if !defined(_WIN32) && !defined(__wasi__)
    CHECK((*mapped)->isMemoryMapped());
#else
    CHECK(!(*mapped)->isMemoryMapped());
#endif
    CHECK((*mapped)->getBufferSize() == payload.size());
    CHECK((*mapped)->getAllocatedSize() >= payload.size());
    CHECK((*mapped)->getBufferView() == payload);
    CHECK((*mapped)->getBufferStart()[(*mapped)->getBufferSize()] == '\0');

    (*mapped)->evictPhysicalPages();
    CHECK((*mapped)->getBufferView() == payload);
    CHECK((*mapped)->getBufferStart()[(*mapped)->getBufferSize()] == '\0');

    auto vol = MemoryBuffer::mapFile(largePath, /* isVolatile */ true);
    REQUIRE(vol.has_value());
    CHECK(!(*vol)->isMemoryMapped());
    CHECK((*vol)->getAllocatedSize() == payload.size() + 1);
    CHECK((*vol)->getBufferView() == payload);
    (*vol)->evictPhysicalPages();
    CHECK((*vol)->getBufferView() == payload);
    CHECK((*vol)->getBufferStart()[(*vol)->getBufferSize()] == '\0');

    auto emptyPath = tempDir.path / "empty.sv";
    {
        std::ofstream out(emptyPath, std::ios::binary);
        REQUIRE(out.is_open());
        REQUIRE(out.good());
    }
    auto emptyMapped = MemoryBuffer::mapFile(emptyPath, /* isVolatile */ false);
    REQUIRE(emptyMapped.has_value());
    CHECK(!(*emptyMapped)->isVirtualFile());
    CHECK(!(*emptyMapped)->isMemoryMapped());
    CHECK((*emptyMapped)->getBufferSize() == 0);
    CHECK((*emptyMapped)->getAllocatedSize() == 1);
    CHECK((*emptyMapped)->getBufferStart()[0] == '\0');

    auto dirRes = MemoryBuffer::mapFile(tempDir.path);
    REQUIRE(!dirRes.has_value());
    CHECK(dirRes.error() == std::errc::is_a_directory);

    auto missing = MemoryBuffer::mapFile(tempDir.path / "missing.sv");
    REQUIRE(!missing.has_value());
    CHECK(missing.error() == std::errc::no_such_file_or_directory);
}

TEST_CASE("ContentCache - accessors and single-threaded ensureLineOffsets") {
    std::string text = "alpha\nbeta\ngamma";
    auto buf = MemoryBuffer::createVirtual(text);
    const MemoryBuffer* rawBuf = buf.get();
    ContentCache cc(std::move(buf));

    CHECK(cc.buffer.get() == rawBuf);
    CHECK(cc.getBufferView() == text);
    CHECK(cc.getLineOffsetsMemoryUsage() == 0);

    int computeCount = 0;
    auto compute = [&](std::string_view view, std::vector<size_t>& offsets) {
        ++computeCount;
        offsets.push_back(0);
        for (size_t i = 0; i < view.size(); ++i) {
            if (view[i] == '\n')
                offsets.push_back(i + 1);
        }
    };

    const auto& first = cc.ensureLineOffsets(compute);
    const auto& second = cc.ensureLineOffsets(compute);
    CHECK(computeCount == 1);
    CHECK(&first == &second);
    REQUIRE(first.size() == 3);
    CHECK(first[0] == 0);
    CHECK(first[1] == 6);
    CHECK(first[2] == 11);
    CHECK(cc.getLineOffsetsMemoryUsage() >= first.size() * sizeof(size_t));

    // Verify construction from std::unique_ptr<const MemoryBuffer> and rvalue-qualified ComputeFn.
    {
        std::unique_ptr<const MemoryBuffer> constBuf = MemoryBuffer::createVirtual("x\ny"sv);
        ContentCache constCc(std::move(constBuf));

        struct RvalueOnlyCompute {
            int* calls;
            void operator()(std::string_view, std::vector<size_t>& out) && {
                ++(*calls);
                out.push_back(0);
                out.push_back(2);
            }
        };

        int rvCalls = 0;
        const auto& rvOffsets = constCc.ensureLineOffsets(RvalueOnlyCompute{&rvCalls});
        CHECK(rvCalls == 1);
        REQUIRE(rvOffsets.size() == 2);
        CHECK(rvOffsets[1] == 2);
    }

    // Empty offset table still latches lineOffsetsReady so compute is not re-invoked.
    {
        ContentCache emptyCc(MemoryBuffer::createVirtual(""sv));
        int emptyCalls = 0;
        auto noopCompute = [&](std::string_view, std::vector<size_t>&) { ++emptyCalls; };
        const auto& a = emptyCc.ensureLineOffsets(noopCompute);
        const auto& b = emptyCc.ensureLineOffsets(noopCompute);
        CHECK(emptyCalls == 1);
        CHECK(&a == &b);
        CHECK(a.empty());
        CHECK(emptyCc.getLineOffsetsMemoryUsage() == 0);
    }
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("ContentCache - concurrent ensureLineOffsets and getLineOffsetsMemoryUsage") {
    std::string text;
    for (int i = 0; i < 64; ++i) {
        text += "line " + std::to_string(i) + "\n";
    }

    auto compute = [](std::string_view buf, std::vector<size_t>& offsets) {
        offsets.push_back(0);
        for (size_t i = 0; i < buf.size(); ++i) {
            if (buf[i] == '\n')
                offsets.push_back(i + 1);
        }
    };

    ContentCache expectedCache(MemoryBuffer::createVirtual(text));
    const auto& expectedOffsets = expectedCache.ensureLineOffsets(compute);
    const size_t expectedBytes = expectedCache.getLineOffsetsMemoryUsage();
    REQUIRE(expectedBytes > 0);
    REQUIRE(expectedOffsets.size() == 65);

    constexpr int NumThreads = 12;
    for (int iter = 0; iter < 5; ++iter) {
        ContentCache cc(MemoryBuffer::createVirtual(text));
        std::atomic<int> startBarrier{0};
        std::atomic<int> computeCount{0};
        std::vector<size_t> observedUsage(NumThreads, 0);
        std::vector<int> unexpectedUsage(NumThreads, 0);
        std::vector<int> offsetMismatch(NumThreads, 0);
        std::vector<std::thread> threads;

        auto countedCompute = [&](std::string_view buf, std::vector<size_t>& offsets) {
            computeCount.fetch_add(1, std::memory_order_relaxed);
            compute(buf, offsets);
        };

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1);
                while (startBarrier.load() < NumThreads)
                    std::this_thread::yield();

                if (t % 2 == 0) {
                    const auto& offsets = cc.ensureLineOffsets(countedCompute);
                    if (offsets != expectedOffsets)
                        offsetMismatch[t] = 1;
                    size_t used = cc.getLineOffsetsMemoryUsage();
                    if (used != expectedBytes)
                        unexpectedUsage[t] = 1;
                }
                else {
                    size_t used = cc.getLineOffsetsMemoryUsage();
                    if (used != 0 && used != expectedBytes)
                        unexpectedUsage[t] = 1;
                    const auto& offsets = cc.ensureLineOffsets(countedCompute);
                    if (offsets != expectedOffsets)
                        offsetMismatch[t] = 1;
                }
                observedUsage[t] = cc.getLineOffsetsMemoryUsage();
            });
        }

        for (auto& th : threads)
            th.join();

        CHECK(computeCount.load() == 1);
        for (int t = 0; t < NumThreads; ++t) {
            CHECK(unexpectedUsage[t] == 0);
            CHECK(offsetMismatch[t] == 0);
            CHECK(observedUsage[t] == expectedBytes);
        }
    }
}
#endif

#if __cpp_exceptions
TEST_CASE("ContentCache - ensureLineOffsets exception safety") {
    ContentCache cc(MemoryBuffer::createVirtual("line1\nline2\n"sv));
    auto throwingCompute = [](std::string_view, std::vector<size_t>& out) {
        out.push_back(999);
        throw std::runtime_error("compute failed");
    };
    CHECK_THROWS_AS(cc.ensureLineOffsets(throwingCompute), std::runtime_error);
    CHECK(cc.getLineOffsetsMemoryUsage() == 0);

    auto validCompute = [](std::string_view buf, std::vector<size_t>& out) {
        out.push_back(0);
        for (size_t i = 0; i < buf.size(); ++i) {
            if (buf[i] == '\n')
                out.push_back(i + 1);
        }
    };
    const auto& offsets = cc.ensureLineOffsets(validCompute);
    REQUIRE(offsets.size() == 3);
    CHECK(offsets[0] == 0);
    CHECK(offsets[1] == 6);
    CHECK(offsets[2] == 12);
    CHECK(cc.getLineOffsetsMemoryUsage() >= offsets.size() * sizeof(size_t));

#    if defined(SLANG_USE_THREADS)
    // Concurrent throw-and-retry: first thread throws inside compute while a second thread waits
    // on lineOffsetsMutex, then the second thread computes and publishes cleanly.
    {
        ContentCache concCc(MemoryBuffer::createVirtual("a\nb\nc"sv));
        std::atomic<bool> throwerEntered{false};
        std::atomic<bool> releaseThrow{false};
        std::atomic<bool> firstThrew{false};
        std::atomic<size_t> secondCount{0};

        std::thread thrower([&]() {
            try {
                (void)concCc.ensureLineOffsets([&](std::string_view, std::vector<size_t>& out) {
                    out.push_back(123);
                    throwerEntered.store(true, std::memory_order_release);
                    while (!releaseThrow.load(std::memory_order_acquire))
                        std::this_thread::yield();
                    throw std::runtime_error("concurrent compute failed");
                });
            }
            catch (const std::runtime_error&) {
                firstThrew.store(true, std::memory_order_release);
            }
        });

        while (!throwerEntered.load(std::memory_order_acquire))
            std::this_thread::yield();

        std::thread waiter([&]() {
            const auto& result = concCc.ensureLineOffsets(validCompute);
            secondCount.store(result.size(), std::memory_order_release);
        });

        releaseThrow.store(true, std::memory_order_release);
        thrower.join();
        waiter.join();

        CHECK(firstThrew.load());
        CHECK(secondCount.load() == 3);
        CHECK(concCc.getLineOffsetsMemoryUsage() >= 3 * sizeof(size_t));
    }
#    endif
}
#endif
