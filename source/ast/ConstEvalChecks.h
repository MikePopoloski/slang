//------------------------------------------------------------------------------
// ConstEvalChecks.h
// Static checks for constant expressions and constant functions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <optional>
#include <span>

#include "slang/ast/Lookup.h"
#include "slang/diagnostics/Diagnostics.h"
#include "slang/numeric/ConstantValue.h"
#include "slang/text/SourceLocation.h"

namespace slang::ast {

class CallExpression;
class EvalContext;
class Expression;
class ExpressionStatement;
class NamedValueExpression;
class Pattern;
class Statement;
class SubroutineSymbol;

/// A violation of the constant function rules [13.4.3]. If the violation is
/// inside a called function, @a call (and @a expr) is the call and @a inner is
/// the violation inside the callee. Otherwise @a code is the error to report on
/// @a expr or @a stmt.
struct ConstFunctionViolation {
    const Expression* expr = nullptr;
    const Statement* stmt = nullptr;
    DiagCode code{};
    const CallExpression* call = nullptr;
    const ConstFunctionViolation* inner = nullptr;
};

/// Per-function cache for ConstEvalChecks; see Compilation::getConstantFunctionInfo.
struct ConstFunctionInfo {
    /// The result of checking the function body and its callees, or null if
    /// there's no violation. Not used when EvalFlags::SpecparamsAllowed is set,
    /// since that also allows hierarchical references to specparams.
    std::optional<const ConstFunctionViolation*> bodyCheck;

    /// Parameter and enum value references in the function and its callees,
    /// including default arguments, one per symbol. These must all be declared
    /// before the outermost constant function call [13.4.3].
    std::optional<std::span<const NamedValueExpression* const>> reachableRefs;
};

/// Constant evaluation only enforces the constant function rules on code that
/// actually runs. These checks cover the rest (untaken branches, short-circuited
/// operands) without evaluating anything.
class ConstEvalChecks {
public:
    /// Checks that @a subroutine, called from the top level of a constant
    /// expression, follows the constant function rules, along with the default
    /// arguments used by @a call. Violations are added to @a context but don't
    /// fail the evaluation.
    static void checkFunction(EvalContext& context, const SubroutineSymbol& subroutine,
                              std::span<const ConstantValue> args, const CallExpression& call,
                              LookupLocation lookupLocation);

    /// Checks a short-circuited operand, which must still be a constant
    /// expression [11.4.7, 11.4.11]. Violations are handled as in checkFunction.
    static void checkSkippedOperand(EvalContext& context, const Expression& expr);

    /// Checks a pattern in a conditional expression condition that wasn't
    /// evaluated because an earlier condition was false.
    static void checkSkippedOperand(EvalContext& context, const Pattern& pattern);

    /// Gets the error for calling @a subroutine in a constant expression based
    /// on the kind of subroutine alone, or an empty code if it can be called.
    /// diag::ConstEvalSubroutineNotConstant takes the subroutine name as an argument.
    static DiagCode getCallRestriction(const SubroutineSymbol& subroutine);

    /// Returns true if @a stmt is a system task call, which constant evaluation
    /// ignores [13.4.3]. This includes tasks that slang implements as void
    /// functions, like $fflush.
    static bool isIgnoredStatement(const ExpressionStatement& stmt);

private:
    enum class Mode { None, Report, PreventCaching };
    static Mode getMode(const EvalContext& context);

    template<typename T>
    static void checkSkipped(EvalContext& context, const T& node);
};

} // namespace slang::ast
