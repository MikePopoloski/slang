//------------------------------------------------------------------------------
//! @file AnalysisOptions.h
//! @brief Various options that control analysis
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "slang/util/Enum.h"

namespace slang::analysis {

/// Defines flags that control analysis behavior.
enum class SLANG_EXPORT AnalysisFlags {
    /// No flags specified.
    None = 0,

    /// Analysis should check for and report on unused symbols.
    CheckUnused = 1 << 0,

    /// 'unique' and 'priority' keywords are used to assume full case coverage.
    FullCaseUniquePriority = 1 << 1,

    /// Require X and Z bits be covered for full case coverage.
    /// If not set, only 0 and 1 bits are required.
    FullCaseFourState = 1 << 2,

    /// Allow multi-driven subroutine local variables.
    AllowMultiDrivenLocals = 1 << 3,

    /// Signals driven by an always_comb are normally not allowed to be driven
    /// by any other process. This flag allows initial blocks to
    /// also drive such signals.
    AllowDupInitialDrivers = 1 << 4,

    /// Analysis should check for and report on declarations that shadow
    /// declarations in outer scopes.
    CheckShadow = 1 << 5,

    /// When set, reads within functions called from a continuous assignment
    /// (assign statement) are inlined into the assignment's implicit sensitivity
    /// read-set, matching the behaviour of always_comb.
    ///
    /// The LRM does not specify whether function bodies should be inlined for
    /// continuous assignments; different simulators choose differently. The
    /// default (flag not set) is to include only the signals directly visible in
    /// the assignment expression, consistent with always @* behaviour.
    InlineContAssignFunctionReads = 1 << 6,

    /// When set, @c always @* uses longest static prefix (LSP) ranges when
    /// building its implicit sensitivity list, matching the behaviour of
    /// @c always_comb. This is a non-standard extension supported by some
    /// simulators.
    ///
    /// Per LRM 9.4.2.2 the default (flag not set) is to treat the sensitivity as
    /// covering the entire variable for any partial select -- i.e. the sensitivity
    /// is derived from identifiers only, not from LSPs.
    AlwaysStarUsesLSPs = 1 << 7,

    /// When set, @c assign (continuous assignment) uses longest static prefix
    /// (LSP) ranges when building its implicit sensitivity list, matching the
    /// behaviour of @c always_comb.
    ///
    /// The LRM does not specify exactly how continuous assignment sensitivities
    /// should be determined; different simulators choose differently. The
    /// default (flag not set) is to treat the sensitivity as covering the entire
    /// variable for any partial select -- i.e. the sensitivity is derived from
    /// identifiers only, not from LSPs.
    ContAssignUsesLSPs = 1 << 8,

    /// Signals driven by an always_comb or always_ff are normally not allowed to
    /// be driven by any other process. The elements of dynamic arrays, associative
    /// arrays, and queues have no fixed bit range to tell them apart, so a write to
    /// any one of them counts as a write to the whole array. This flag lifts the
    /// restriction for such arrays.
    AllowMultiDrivenDynamicallySizedArrays = 1 << 9,

    /// Analysis should check each instance for output ports that are not
    /// (fully) driven given that instance's elaborated parameter values and
    /// generate blocks. This differs from the unused checks, which look only
    /// at whether a driver exists anywhere in the source code.
    CheckInstanceDrivers = 1 << 10,

    /// Allow for loops whose iteration variables are static variables declared
    /// outside the loop (such as a module-level @c integer) to be unrolled
    /// during data flow analysis. Normally only automatic iteration variables
    /// are unrolled, since static variables could be modified elsewhere, e.g.
    /// via hierarchical references or by called subroutines, which the analysis
    /// does not detect.
    UnrollStaticLoopVars = 1 << 11,
};
SLANG_BITMASK(AnalysisFlags, UnrollStaticLoopVars)

/// Contains various options that can control analysis behavior.
struct SLANG_EXPORT AnalysisOptions {
    /// Flags that control analysis behavior.
    bitmask<AnalysisFlags> flags;

    /// The maximum number of case analysis steps to perform before giving up.
    uint32_t maxCaseAnalysisSteps = 65535;

    /// The maximum number of loop analysis steps to perform before giving up.
    uint32_t maxLoopAnalysisSteps = 65535;
};

} // namespace slang::analysis
