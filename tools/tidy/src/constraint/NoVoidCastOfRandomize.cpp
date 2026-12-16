// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/syntax/AllSyntax.h"

using namespace slang;
using namespace slang::ast;

namespace no_void_cast_of_randomize {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ExpressionStatement& stmt) {
        // void'(x.randomize()) is a statement of its own kind in the syntax tree and
        // discards the success status of the call.
        if (stmt.syntax && stmt.syntax->kind == syntax::SyntaxKind::VoidCastedCallStatement &&
            stmt.expr.kind == ExpressionKind::Call) {
            auto& call = stmt.expr.as<CallExpression>();
            if (call.isSystemCall() && call.getSubroutineName() == "randomize" &&
                !skip(sourceManager->getFileName(stmt.sourceRange.start()))) {
                diags.add(diag::NoVoidCastOfRandomize, stmt.sourceRange);
            }
        }
        visitDefault(stmt);
    }
};
} // namespace no_void_cast_of_randomize

using namespace no_void_cast_of_randomize;

class NoVoidCastOfRandomize : public TidyCheck {
public:
    [[maybe_unused]] explicit NoVoidCastOfRandomize(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::NoVoidCastOfRandomize; }

    std::string diagString() const override {
        return "void cast of randomize() discards its success status; check the result and report "
               "a failure";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "NoVoidCastOfRandomize"; }

    std::string description() const override {
        return "Checks for void'(randomize()) and void'(obj.randomize()), including the forms with "
               "an inline with clause and std::randomize(). randomize() returns 0 when it fails "
               "and leaves the variables unchanged, so casting the result to void lets a failed "
               "randomization go unnoticed. Check the return value, for example with if "
               "(!obj.randomize()) $error(...). A bare randomize() call is already reported by the "
               "compiler warning for ignored results; the void cast is the way to silence that "
               "warning, which this check closes.";
    }

    std::string shortDescription() const override {
        return "Checks for randomize() calls whose result is discarded with a void cast.";
    }
};

REGISTER(NoVoidCastOfRandomize, NoVoidCastOfRandomize, TidyKind::Constraint)
