// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/SemanticFacts.h"
#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/types/Type.h"

using namespace slang;
using namespace slang::ast;

namespace dpi_four_state_to_two_state_arg {

// Strips the implicit conversion slang adds around an actual argument, so the type the user
// wrote is what gets checked.
static const Expression& stripImplicit(const Expression& expr) {
    const Expression* e = &expr;
    while (e->kind == ExpressionKind::Conversion && e->as<ConversionExpression>().isImplicit())
        e = &e->as<ConversionExpression>().operand();
    return *e;
}

// A based literal such as 8'hFF is typed 4-state (logic [7:0]) even though none of its bits is
// X or Z, so nothing is lost when it is passed to a 2-state formal. Judge a constant by its
// value instead of its type: if it has no unknown bits, treat it as safe. This also covers a
// 4-state parameter with a known value and a literal that slang truncates (4'hZZZ0 keeps only
// the low digit 0).
static bool isKnownConstant(const Expression& expr) {
    if (auto cv = expr.getConstant(); cv && cv->isInteger())
        return !cv->integer().hasUnknown();
    if (expr.kind == ExpressionKind::IntegerLiteral)
        return !expr.as<IntegerLiteral>().getValue().hasUnknown();
    if (expr.kind == ExpressionKind::UnbasedUnsizedIntegerLiteral)
        return !expr.as<UnbasedUnsizedIntegerLiteral>().getValue().hasUnknown();
    return false;
}

struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const CallExpression& call) {
        NEEDS_SKIP_STATEMENT(call)
        if (!call.isSystemCall()) {
            auto sub = std::get<0>(call.subroutine);
            if (sub && sub->flags.has(MethodFlags::DPIImport))
                checkCall(call, *sub);
        }
        visitDefault(call);
    }

    void checkCall(const CallExpression& call, const SubroutineSymbol& sub) {
        auto formals = sub.getArguments();
        auto actuals = call.arguments();
        for (size_t i = 0; i < formals.size() && i < actuals.size(); i++) {
            auto formal = formals[i];
            if (formal->direction != ArgumentDirection::In)
                continue;

            auto& formalType = formal->getType();
            if (!formalType.isIntegral() || formalType.isFourState())
                continue;

            auto& actual = stripImplicit(*actuals[i]);
            if (!actual.type->isIntegral() || !actual.type->isFourState() ||
                isKnownConstant(actual)) {
                continue;
            }

            diags.add(diag::DpiFourStateToTwoStateArg, actual.sourceRange.start())
                << std::to_string(i + 1) << std::string(call.getSubroutineName());
        }
    }
};
} // namespace dpi_four_state_to_two_state_arg

using namespace dpi_four_state_to_two_state_arg;

class DpiFourStateToTwoStateArg : public TidyCheck {
public:
    [[maybe_unused]] explicit DpiFourStateToTwoStateArg(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::DpiFourStateToTwoStateArg; }

    std::string diagString() const override {
        return "argument {} of DPI import '{}' is 4-state but the formal is 2-state; X and Z "
               "bits are silently converted to 0 before the call";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "DpiFourStateToTwoStateArg"; }

    std::string description() const override {
        return "Flags a call to a DPI import that passes a 4-state value (logic, reg, wire, "
               "integer, a 4-state expression or a constant with X or Z bits) to an input "
               "argument declared with a 2-state type such as int or bit. The simulator "
               "converts the value before the call and every X or Z bit becomes 0, so the C "
               "side never sees that the testbench or design produced an unknown. Declare the "
               "formal as 4-state and handle svLogic in C, or check the value for X or Z "
               "(for example with $isunknown) before the call. Output and inout arguments, "
               "DPI exports and 4-state formals are not checked, and a constant with no X or Z "
               "bits is accepted. The check is disabled by default.";
    }

    std::string shortDescription() const override {
        return "Checks for 4-state values passed to 2-state DPI import arguments.";
    }
};

REGISTER(DpiFourStateToTwoStateArg, DpiFourStateToTwoStateArg, TidyKind::DPI)
