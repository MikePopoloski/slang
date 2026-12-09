// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

using namespace slang;
using namespace slang::ast;

namespace array_sum_overflow {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ConstraintBlockSymbol& symbol) {
        inConstraint = true;
        visitDefault(symbol);
        inConstraint = false;
    }

    void handle(const CallExpression& call) {
        // sum() returns the element type, or the type of the 'with' expression,
        // so a narrow result silently wraps. A cast around the call is too late.
        if (inConstraint && call.isSystemCall() && call.getSubroutineName() == "sum" &&
            call.type->isIntegral() && call.type->getBitWidth() < 32 &&
            !skip(sourceManager->getFileName(call.sourceRange.start()))) {
            diags.add(diag::ArraySumOverflow, call.sourceRange) << call.type->getBitWidth();
        }
        visitDefault(call);
    }

private:
    bool inConstraint = false;
};
} // namespace array_sum_overflow

using namespace array_sum_overflow;

class ArraySumOverflow : public TidyCheck {
public:
    [[maybe_unused]] explicit ArraySumOverflow(TidyKind kind,
                                               std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::ArraySumOverflow; }

    std::string diagString() const override {
        return "sum() in constraint is only {} bits wide and can wrap; widen the elements with "
               "'with (int'(item))'";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "ArraySumOverflow"; }

    std::string description() const override { return shortDescription(); }

    std::string shortDescription() const override {
        return "Checks for array sum() narrower than 32 bits in constraints.";
    }
};

REGISTER(ArraySumOverflow, ArraySumOverflow, TidyKind::Constraint)
