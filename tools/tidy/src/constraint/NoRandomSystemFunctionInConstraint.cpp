// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

using namespace slang;
using namespace slang::ast;

namespace no_random_system_function_in_constraint {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ConstraintBlockSymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        inConstraint = true;
        visitDefault(symbol);
        inConstraint = false;
    }

    void handle(const CallExpression& call) {
        if (inConstraint && call.isSystemCall() && isRandomFunction(call.getSubroutineName()))
            diags.add(diag::NoRandomSystemFunctionInConstraint, call.sourceRange)
                << call.getSubroutineName();
        visitDefault(call);
    }

private:
    static bool isRandomFunction(std::string_view name) {
        return name == "$random" || name == "$urandom" || name == "$urandom_range" ||
               name.starts_with("$dist_");
    }

    bool inConstraint = false;
};
} // namespace no_random_system_function_in_constraint

using namespace no_random_system_function_in_constraint;

class NoRandomSystemFunctionInConstraint : public TidyCheck {
public:
    [[maybe_unused]] explicit NoRandomSystemFunctionInConstraint(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::NoRandomSystemFunctionInConstraint; }

    std::string diagString() const override {
        return "{} in a constraint is called once before solving and does not take part in the "
               "solve; use a rand variable with a range constraint instead";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "NoRandomSystemFunctionInConstraint"; }

    std::string description() const override {
        return "Checks for $random, $urandom, $urandom_range and $dist_* calls inside constraint "
               "blocks. Function calls in a constraint are evaluated before the solver runs and "
               "their results are treated as fixed values, so the call does not randomize the "
               "constrained variable the way a rand variable and a range constraint would.";
    }

    std::string shortDescription() const override {
        return "Checks for random system functions called inside constraints.";
    }
};

REGISTER(NoRandomSystemFunctionInConstraint, NoRandomSystemFunctionInConstraint,
         TidyKind::Constraint)
