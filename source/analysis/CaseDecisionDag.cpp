//------------------------------------------------------------------------------
// CaseDecisionDag.cpp
// Decision DAG for case exhaustiveness analysis
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/analysis/CaseDecisionDag.h"

#include <algorithm>
#include <numeric>

namespace slang::analysis {

CaseDecisionDag::CaseDecisionDag(std::span<const SVInt> clauses, uint32_t bitWidth, bool wildcardX,
                                 uint32_t maxSteps) {
    gaveUp = !analyze(clauses, bitWidth, wildcardX, maxSteps, /* coverageOnly */ false).has_value();
}

std::optional<bool> CaseDecisionDag::checkCoverage(std::span<const SVInt> clauses,
                                                   uint32_t bitWidth, bool wildcardX,
                                                   uint32_t maxSteps) {
    if (clauses.empty())
        return false;
    if (clauses.size() > maxSteps)
        return std::nullopt;

    return CaseDecisionDag().analyze(clauses, bitWidth, wildcardX, maxSteps,
                                     /* coverageOnly */ true);
}

std::optional<bool> CaseDecisionDag::analyze(std::span<const SVInt> clauses, uint32_t bitWidth,
                                             bool wildcardX, uint32_t maxSteps, bool coverageOnly) {
    SLANG_ASSERT(bitWidth > 0);

    std::vector<ClauseIndex> initialIndices(clauses.size());
    std::iota(initialIndices.begin(), initialIndices.end(), 0);

#if defined(SLANG_DEBUG)
    for (auto& clause : clauses)
        SLANG_ASSERT(clause.getBitWidth() == bitWidth);
#endif

    auto isWildcard = [wildcardX](logic_t bit) {
        return exactlyEqual(bit, logic_t::z) || (wildcardX && exactlyEqual(bit, logic_t::x));
    };

    // We visit bits from most to least significant. Once a clause matches
    // through its last constrained bit, it covers every path below that node.
    uint32_t stepsLeft = maxSteps;
    std::vector<uint32_t> prefixLengths;
    if (coverageOnly) {
        prefixLengths.reserve(clauses.size());
        for (auto& clause : clauses) {
            if (clause.getNumWords() > stepsLeft)
                return std::nullopt;
            stepsLeft -= clause.getNumWords();

            uint32_t trailing = 0;
            while (trailing < bitWidth && isWildcard(clause[int32_t(trailing)]))
                trailing++;
            prefixLengths.push_back(bitWidth - trailing);
        }
    }

    struct StackFrame {
        uint32_t level;
        SVInt curPath;
        std::vector<ClauseIndex> activeIndices;
    };

    std::vector<StackFrame> stack;
    stack.emplace_back(0, coverageOnly ? SVInt::Zero : SVInt(bitWidth, 0, false),
                       std::move(initialIndices));

    using MemoKey = std::pair<uint32_t, std::vector<ClauseIndex>>;
    flat_hash_set<MemoKey> visitedKeys;
    flat_hash_set<ClauseIndex> usedIndices;

    while (!stack.empty()) {
        if (stepsLeft <= 1)
            return std::nullopt;
        stepsLeft--;

        auto frame = std::move(stack.back());
        stack.pop_back();

        if (coverageOnly) {
            // At a covered leaf we don't need to enumerate pairs of
            // overlapping clauses or track clause usage.
            if (frame.level == bitWidth)
                continue;

            // Charge an extra step per 64 active indices. This bounds filtering
            // and memo storage without charging a full step for each bit test.
            const auto cost = uint32_t(frame.activeIndices.size() / 64);
            if (cost > stepsLeft)
                return std::nullopt;
            stepsLeft -= cost;

            if (std::ranges::any_of(frame.activeIndices,
                                    [&](auto i) { return prefixLengths[i] <= frame.level; }))
                continue;
        }

        // Check whether we've already observed a substructure identical
        // to this one, and if so skip visiting it again.
        const uint32_t level = frame.level;
        auto [memoIt, inserted] = visitedKeys.emplace(level, std::move(frame.activeIndices));
        if (!inserted)
            continue;

        const auto& activeIndices = memoIt->second;
        if (level == bitWidth) {
            if (activeIndices.empty()) {
                // No clauses cover this path, so we have a counterexample.
                if (!counterexample)
                    counterexample = frame.curPath;
            }
            else {
                usedIndices.insert(activeIndices[0]);
                for (size_t i = 0; i < activeIndices.size(); i++) {
                    for (size_t j = i + 1; j < activeIndices.size(); j++)
                        overlappingClauses.insert({activeIndices[i], activeIndices[j]});
                }
            }
            continue;
        }

        // Filter indices to only those that are active at this level given
        // the next character of each clause.
        std::vector<ClauseIndex> falseIndices, trueIndices;
        for (auto index : activeIndices) {
            const auto p = clauses[index][int32_t(bitWidth - level - 1)];
            if (exactlyEqual(p, logic_t(0)))
                falseIndices.push_back(index);
            else if (exactlyEqual(p, logic_t(1)))
                trueIndices.push_back(index);
            else if (isWildcard(p)) {
                // If we have a wildcard, we need to check both branches.
                falseIndices.push_back(index);
                trueIndices.push_back(index);
            }
        }

        // Either empty branch proves non-coverage without exploring its sibling.
        if (coverageOnly && (falseIndices.empty() || trueIndices.empty()))
            return false;

        // Push both sides of the tree at the next level onto the stack.
        // Only track the path if we still need to produce a counterexample.
        if (coverageOnly || counterexample) {
            stack.emplace_back(level + 1, SVInt::Zero, std::move(trueIndices));
            stack.emplace_back(level + 1, SVInt::Zero, std::move(falseIndices));
        }
        else {
            frame.curPath = frame.curPath.shl(1);
            stack.emplace_back(level + 1, frame.curPath | SVInt::One, std::move(trueIndices));
            stack.emplace_back(level + 1, frame.curPath, std::move(falseIndices));
        }
    }

    if (coverageOnly)
        return true;

    // Any clauses not used are marked as redundant.
    for (size_t i = 0; i < clauses.size(); i++) {
        auto index = (ClauseIndex)i;
        if (usedIndices.find(index) == usedIndices.end())
            unreachableClauses.insert(index);
    }

    // Remove overlapping clauses that are fully unreachable.
    erase_if(overlappingClauses, [&](const auto& pair) {
        return unreachableClauses.contains(pair.first) || unreachableClauses.contains(pair.second);
    });
    return isExhaustive();
}

} // namespace slang::analysis
