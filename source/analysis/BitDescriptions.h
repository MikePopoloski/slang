//------------------------------------------------------------------------------
// BitDescriptions.h
// Internal helpers for naming ranges of bits in diagnostics
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <span>
#include <string>
#include <utility>

#include "slang/util/SmallVector.h"

namespace slang::ast {
class Type;
}

namespace slang::analysis {

/// An inclusive range of bits, relative to the start of a type.
using BitRange = std::pair<uint64_t, uint64_t>;

/// Produces human-readable path strings describing the given bit ranges within
/// the given type, appending them to the results list. The ranges are relative to
/// the start of the type, must be sorted, and must not overlap or be adjacent.
/// Results are ordered by struct field declaration order and by ascending array index.
///
/// No more than @a limit results will be produced; no work is done to produce
/// strings beyond that point. Returns true if all of the ranges were described,
/// or false if the description was truncated due to the limit.
bool describeBits(const ast::Type& type, std::span<const BitRange> ranges,
                  const std::string& prefix, SmallVectorBase<std::string>& results, size_t limit);

} // namespace slang::analysis
