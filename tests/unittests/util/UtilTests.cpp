// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <BS_thread_pool.hpp>
#include <catch2/matchers/catch_matchers_string.hpp>
#include <sstream>
#include <utility>
#include <vector>

#include "slang/util/Bag.h"
#include "slang/util/OS.h"
#include "slang/util/Random.h"
#include "slang/util/TimeTrace.h"

using namespace Catch::Matchers;

#if __cpp_exceptions && defined(CI_BUILD) && SLANG_ASSERT_ENABLED
TEST_CASE("Assertions") {
    int i = 4;
    SLANG_ASSERT(i == 4);

    CHECK_THROWS_AS([&] { SLANG_ASSERT(i == 5); }(), slang::assert::AssertionException);

    CHECK_THROWS_AS([&] { SLANG_UNREACHABLE; }(), std::logic_error);
}
#endif

TEST_CASE("TypeName test") {
    CHECK(typeName<void>() == "void");

    auto name = typeName<std::string>();
    CHECK_THAT(std::string(name), ContainsSubstring("string"));

    name = typeName<slang::ast::AssertionKind>();
    CHECK_THAT(std::string(name), ContainsSubstring("slang::ast::AssertionKind"));
}

TEST_CASE("createRandomGenerator construction") {
    // Basic construction test, not much else we can do with it.
    auto rng = createRandomGenerator<std::mt19937>();
    (void)rng;
}

TEST_CASE("OS print helpers capture raw messages") {
    std::vector<std::pair<std::string, bool>> output;
    auto guard = OS::captureOutput(
        [&](std::string_view text, bool isStdout) { output.emplace_back(text, isStdout); });

    OS::printE("bad thing");
    OS::printE("heads up");

    REQUIRE(output.size() == 2);
    CHECK(output[0] == std::pair<std::string, bool>{"bad thing", false});
    CHECK(output[1] == std::pair<std::string, bool>{"heads up", false});
}

TEST_CASE("Bag constructor doesn't accept Bag") {
    // The variadic constructor has a requires clause that prevents passing a Bag
    // as an argument. Without this constraint, Bag(bag) would call set(Bag&&),
    // storing the entire Bag as an element inside itself. That would call another bag copy, which
    // would recurse infinitely and overflow the stack.

    slang::Bag bag1;
    bag1.set(42);
    bag1.set(std::string("hello"));

    // This should not compile (prevented by requires clause):
    // slang::Bag bag2(bag1);

    // Verify that the normal constructor and copy work as expected
    slang::Bag bag2(42, std::string("world"));
    CHECK(bag2.get<int>() != nullptr);
    CHECK(*bag2.get<int>() == 42);
    CHECK(bag2.get<std::string>() != nullptr);
    CHECK(*bag2.get<std::string>() == "world");

    // Copy constructor instead of bag of bag of bag of ...
    slang::Bag bag3 = bag2;
    CHECK(bag3.get<int>() != nullptr);
    CHECK(*bag3.get<int>() == 42);
}

#if defined(SLANG_USE_THREADS)

TEST_CASE("TimeTrace - multi-threaded aggregation and generation reset") {
    BS::thread_pool<> pool(2);
    BS::thread_pool<> reusedPool(1);

    TimeTrace::initialize();

    for (int t = 0; t < 2; ++t) {
        pool.detach_task([]() {
            TimeTraceScope scope("worker_op"sv, ""sv);
            std::this_thread::sleep_for(std::chrono::milliseconds(3));
        });
    }
    pool.wait();

    std::thread::id gen1Tid;
    reusedPool.detach_task([&gen1Tid]() {
        gen1Tid = std::this_thread::get_id();
        TimeTraceScope scope("reused_gen1"sv, ""sv);
        std::this_thread::sleep_for(std::chrono::milliseconds(3));
    });
    reusedPool.wait();

    CHECK(TimeTrace::getDurationForKey("worker_op") >= 2000);
    CHECK(TimeTrace::getDurationForKey("reused_gen1") >= 2000);
    TimeTrace::destroy();

    // Re-initializing advances generation so surviving worker TLS buffers
    // reset cleanly before recording spans in the new session.
    TimeTrace::initialize();
    CHECK(TimeTrace::getDurationForKey("worker_op") == 0);
    CHECK(TimeTrace::getDurationForKey("reused_gen1") == 0);

    std::thread::id gen2Tid;
    reusedPool.detach_task([&gen2Tid]() {
        gen2Tid = std::this_thread::get_id();
        TimeTraceScope scope("reused_gen2"sv, ""sv);
        std::this_thread::sleep_for(std::chrono::milliseconds(3));
    });
    reusedPool.wait();

    CHECK(gen1Tid == gen2Tid);
    CHECK(TimeTrace::getDurationForKey("worker_op") == 0);
    CHECK(TimeTrace::getDurationForKey("reused_gen1") == 0);
    CHECK(TimeTrace::getDurationForKey("reused_gen2") >= 2000);
    TimeTrace::destroy();
}

TEST_CASE("TimeTrace tests") {
    TimeTrace::initialize();

    auto frob = [] {
        TimeTraceScope timeScope("Nested\nbaz"sv, ""sv);
        std::this_thread::sleep_for(std::chrono::milliseconds(10));
    };

    BS::thread_pool<> pool;
    for (int i = 0; i < 20; i++) {
        pool.detach_task([i, &frob] {
            if (i % 2 == 0) {
                TimeTraceScope timeScope("Foo\"thing"sv, std::to_string(i));
                std::this_thread::sleep_for(std::chrono::milliseconds(1));
            }
            else {
                TimeTraceScope timeScope("Foo\"thing"sv, [i] { return std::to_string(i); });
                frob();
            }
        });
    }

    pool.wait();

    std::ostringstream sstr;
    TimeTrace::write(sstr);

    TimeTrace::destroy();
}

#endif
