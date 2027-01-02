//------------------------------------------------------------------------------
// BitDescriptions.cpp
// Internal helpers for naming ranges of bits in diagnostics
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "BitDescriptions.h"

#include <algorithm>
#include <fmt/format.h>

#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"

namespace slang::analysis {

using namespace ast;

// Formats a select of the inclusive index range [a, b] (in either order),
// written in the same direction as the declared range.
static std::string formatSelect(std::string_view prefix, int32_t a, int32_t b, bool descending) {
    if (a == b)
        return fmt::format("{}[{}]", prefix, a);

    auto [min, max] = std::minmax(a, b);
    if (descending)
        return fmt::format("{}[{}:{}]", prefix, max, min);
    return fmt::format("{}[{}:{}]", prefix, min, max);
}

bool describeBits(const Type& type, std::span<const BitRange> ranges, const std::string& prefix,
                  SmallVectorBase<std::string>& results, size_t limit) {
    SLANG_ASSERT(!ranges.empty());
    if (results.size() >= limit)
        return false;

    auto& ct = type.getCanonicalType();
    const uint64_t width = ct.getSelectableWidth();
    if (ranges.size() == 1 && ranges[0].first == 0 && ranges[0].second >= width - 1) {
        results.push_back(prefix);
        return true;
    }

    if (ct.isStruct()) {
        SmallVector<BitRange> sub;
        for (auto& field : ct.as<Scope>().membersOfType<FieldSymbol>()) {
            auto& fieldType = field.getType();
            const uint64_t fieldLo = field.bitOffset;
            const uint64_t fieldWidth = fieldType.getSelectableWidth();
            SLANG_ASSERT(fieldWidth > 0);
            const uint64_t fieldHi = fieldLo + fieldWidth - 1;

            sub.clear();
            for (auto [lo, hi] : ranges) {
                if (hi >= fieldLo && lo <= fieldHi)
                    sub.emplace_back(std::max(lo, fieldLo) - fieldLo,
                                     std::min(hi, fieldHi) - fieldLo);
            }

            if (sub.empty())
                continue;

            if (results.size() >= limit ||
                !describeBits(fieldType, sub, fmt::format("{}.{}", prefix, field.name), results,
                              limit)) {
                return false;
            }
        }
        return true;
    }

    if (ct.kind == SymbolKind::PackedArrayType ||
        ct.kind == SymbolKind::FixedSizeUnpackedArrayType) {
        auto& elemType = *ct.getArrayElementType();
        const uint64_t elemWidth = elemType.getSelectableWidth();
        SLANG_ASSERT(elemWidth > 0);
        const auto range = ct.getFixedRange();

        // Packed arrays store their elements starting from the right bound;
        // unpacked arrays start from the left bound. Work out whether the
        // declared index increases along with the storage offset.
        const bool fromLower = range.isDescending() == ct.isPackedArray();
        auto toIndex = [&](uint64_t elem) {
            auto k = int32_t(elem);
            return fromLower ? range.lower() + k : range.upper() - k;
        };

        // Break the ranges into runs of fully covered elements
        // and individual partially covered elements. Since the ranges
        // are sorted and never adjacent, no two full runs will be adjacent.
        struct Piece {
            uint64_t first;
            uint64_t last;
            SmallVector<BitRange, 2> partial; // empty if the elements are fully covered
        };
        SmallVector<Piece> pieces;

        auto addPartial = [&](uint64_t elem, uint64_t lo, uint64_t hi) {
            if (!pieces.empty() && !pieces.back().partial.empty() && pieces.back().first == elem)
                pieces.back().partial.emplace_back(lo, hi);
            else
                pieces.push_back({elem, elem, {{lo, hi}}});
        };

        for (auto [lo, hi] : ranges) {
            uint64_t first = lo / elemWidth;
            uint64_t last = hi / elemWidth;
            const uint64_t loOffset = lo % elemWidth;
            const uint64_t hiOffset = hi % elemWidth;

            if (first == last) {
                if (loOffset == 0 && hiOffset == elemWidth - 1)
                    pieces.push_back({first, first, {}});
                else
                    addPartial(first, loOffset, hiOffset);
                continue;
            }

            if (loOffset != 0)
                addPartial(first++, loOffset, elemWidth - 1);

            const bool lastPartial = hiOffset != elemWidth - 1;
            const uint64_t lastFull = lastPartial ? last - 1 : last;
            if (first <= lastFull)
                pieces.push_back({first, lastFull, {}});

            if (lastPartial)
                addPartial(last, 0, hiOffset);
        }

        if (!fromLower)
            std::ranges::reverse(pieces);

        for (auto& piece : pieces) {
            if (results.size() >= limit)
                return false;

            if (piece.partial.empty()) {
                results.push_back(formatSelect(prefix, toIndex(piece.first), toIndex(piece.last),
                                               range.isDescending()));
            }
            else if (!describeBits(elemType, piece.partial,
                                   fmt::format("{}[{}]", prefix, toIndex(piece.first)), results,
                                   limit)) {
                return false;
            }
        }
        return true;
    }

    if (ct.isIntegral()) {
        // Some other integral type, like a predefined integer, enum, or
        // packed union; just describe the bits as range selects.
        const auto range = ct.as<IntegralType>().getBitVectorRange();
        auto toIndex = [&](uint64_t bit) {
            auto k = int32_t(bit);
            return range.isDescending() ? range.lower() + k : range.upper() - k;
        };

        // For descending ranges the index increases along with the bit offset;
        // otherwise walk the ranges backward to produce ascending indices.
        for (size_t i = 0; i < ranges.size(); i++) {
            if (results.size() >= limit)
                return false;

            auto [lo, hi] = ranges[range.isDescending() ? i : ranges.size() - 1 - i];
            results.push_back(formatSelect(prefix, toIndex(lo), toIndex(hi), range.isDescending()));
        }
        return true;
    }

    // Otherwise we can't break this down any further.
    results.push_back(prefix);
    return true;
}

} // namespace slang::analysis
