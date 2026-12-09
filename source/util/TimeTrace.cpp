//------------------------------------------------------------------------------
// TimeTrace.cpp
// Time tracing for profiling performance
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/util/TimeTrace.h"

#include <atomic>
#include <chrono>
#include <fmt/format.h>
#include <memory>
#include <mutex>
#include <ostream>
#include <thread>
#include <vector>

#include "slang/text/CharInfo.h"
#include "slang/util/FlatMap.h"

using namespace std::chrono;

namespace slang {

using DurationType = duration<steady_clock::rep, steady_clock::period>;

static std::string escapeString(std::string_view src) {
    std::string result;
    for (char c : src) {
        switch (c) {
            case '"':
            case '/':
            case '\\':
            case '\b':
            case '\f':
            case '\n':
            case '\r':
            case '\t':
                result += '\\';
                result += c;
                break;
            default:
                if (isPrintableASCII(c))
                    result += c;
                break;
        }
    }
    return result;
}

struct Entry {
    time_point<steady_clock> start;
    DurationType duration;
    std::thread::id threadId;
    std::string name;
    std::string detail;
};

struct TimeTrace::Profiler {
    struct alignas(64) ThreadState {
        uint64_t profilerGen = 0;
        std::vector<Entry> stack;
        std::mutex entriesMut;
        std::vector<Entry> entries;

        explicit ThreadState(uint64_t gen) : profilerGen(gen) { entries.reserve(256); }
    };

    static std::atomic<uint64_t> nextGeneration;
    uint64_t generation = nextGeneration.fetch_add(1, std::memory_order_relaxed);
    time_point<steady_clock> startTime = steady_clock::now();
    std::mutex mut;
    std::vector<std::shared_ptr<ThreadState>> threadStates;

    ThreadState& getThreadState() {
        static thread_local std::shared_ptr<ThreadState> tlsState;
        if (!tlsState || tlsState->profilerGen != generation) {
            auto state = std::make_shared<ThreadState>(generation);
            std::scoped_lock<std::mutex> lock(mut);
            threadStates.push_back(state);
            tlsState = std::move(state);
        }
        return *tlsState;
    }

    void begin(std::string name, function_ref<std::string()> detail) {
        getThreadState().stack.push_back(
            Entry{steady_clock::now(), {}, std::this_thread::get_id(), std::move(name), detail()});
    }

    void end() {
        ThreadState& state = getThreadState();
        SLANG_ASSERT(!state.stack.empty());
        SLANG_ASSERT(state.stack.back().threadId == std::this_thread::get_id());

        Entry entry = std::move(state.stack.back());
        state.stack.pop_back();
        entry.duration = steady_clock::now() - entry.start;

        // Only include sections longer than 500us.
        if (duration_cast<microseconds>(entry.duration).count() > 500) {
            std::scoped_lock<std::mutex> lock(state.entriesMut);
            state.entries.emplace_back(std::move(entry));
        }
    }

    void write(std::ostream& os) {
        SLANG_ASSERT(getThreadState().stack.empty());
        std::vector<std::shared_ptr<ThreadState>> states;
        {
            std::scoped_lock<std::mutex> lock(mut);
            states = threadStates;
        }

        // std::thread::id isn't convertible to an integer, so put it in
        // a table to generate nice ids for output.
        flat_hash_map<std::thread::id, int> threadIdMap;
        int nextThreadId = 0;
        auto getTID = [&](std::thread::id id) {
            auto [it, inserted] = threadIdMap.try_emplace(id, nextThreadId);
            if (inserted)
                ++nextThreadId;
            return it->second;
        };

        // Make sure this thread (presumably the main thread) has ID 0.
        getTID(std::this_thread::get_id());

        os << "{ \"traceEvents\": [\n";

        for (const auto& state : states) {
            std::scoped_lock<std::mutex> lock(state->entriesMut);
            for (const auto& entry : state->entries) {
                auto startUs = duration_cast<microseconds>(entry.start - startTime).count();
                auto durationUs = duration_cast<microseconds>(entry.duration).count();
                os << fmt::format(
                    "{{ \"pid\":1, \"tid\":{}, \"ph\":\"X\", \"ts\":{}, "
                    "\"dur\":{}, \"name\":\"{}\", \"args\":{{ \"detail\":\"{}\" }} }},\n",
                    getTID(entry.threadId), startUs, durationUs, escapeString(entry.name),
                    escapeString(entry.detail));
            }
        }

        // Emit metadata event with process name.
        os << "{ \"cat\":\"\", \"pid\":1, \"tid\":0, \"ts\":0, \"ph\":\"M\", "
              "\"name\":\"process_name\", \"args\":{ \"name\":\"slang\" } }\n";
        os << "] }\n";
    }

    int64_t getDurationForKey(std::string_view name) {
        std::vector<std::shared_ptr<ThreadState>> states;
        {
            std::scoped_lock<std::mutex> lock(mut);
            states = threadStates;
        }

        int64_t total = 0;
        for (const auto& state : states) {
            std::scoped_lock<std::mutex> lock(state->entriesMut);
            for (const auto& entry : state->entries) {
                if (entry.name == name)
                    total += duration_cast<microseconds>(entry.duration).count();
            }
        }
        return total;
    }
};

std::atomic<uint64_t> TimeTrace::Profiler::nextGeneration{1};

std::unique_ptr<TimeTrace::Profiler> TimeTrace::profiler = nullptr;

void TimeTrace::initialize() {
    SLANG_ASSERT(!profiler);
    profiler = std::make_unique<Profiler>();
}

void TimeTrace::destroy() {
    profiler.reset();
}

void TimeTrace::write(std::ostream& os) {
    SLANG_ASSERT(profiler);
    profiler->write(os);
}

int64_t TimeTrace::getDurationForKey(std::string_view name) {
    SLANG_ASSERT(profiler);
    return profiler->getDurationForKey(name);
}

void TimeTrace::beginTrace(std::string_view name, std::string_view detail) {
    if (profiler)
        profiler->begin(std::string(name), [&] { return std::string(detail); });
}

void TimeTrace::beginTrace(std::string_view name, function_ref<std::string()> detail) {
    if (profiler)
        profiler->begin(std::string(name), detail);
}

void TimeTrace::endTrace() {
    if (profiler)
        profiler->end();
}

} // namespace slang
