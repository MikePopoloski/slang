// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/syntax/AllSyntax.h"

using namespace slang;
using namespace slang::ast;

namespace no_randomize_in_constructor {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const SubroutineSymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        bool saved = inConstructor;
        inConstructor = symbol.flags.has(MethodFlags::Constructor);
        visitDefault(symbol);
        inConstructor = saved;
    }

    void handle(const CallExpression& call) {
        if (inConstructor && call.isSystemCall() && call.getSubroutineName() == "randomize" &&
            randomizesThisObject(call)) {
            diags.add(diag::NoRandomizeInConstructor, call.sourceRange);
        }
        visitDefault(call);
    }

private:
    // Only calls with no arguments are reported: arguments replace the set of random
    // variables with the ones listed, so properties of an extended class are not randomized.
    // A bare randomize() and super.randomize() act on this and are recognised from the
    // syntax. Any other class randomize call carries its object as the first argument, which
    // must be the this handle. Scope randomize calls such as std::randomize() match neither.
    static bool randomizesThisObject(const CallExpression& call) {
        auto syntax = call.syntax;
        if (syntax && syntax->kind == syntax::SyntaxKind::ArrayOrRandomizeMethodExpression)
            syntax = syntax->as<syntax::ArrayOrRandomizeMethodExpressionSyntax>().method;
        if (!syntax)
            return false;

        if (syntax->kind == syntax::SyntaxKind::InvocationExpression) {
            auto& invocation = syntax->as<syntax::InvocationExpressionSyntax>();
            if (invocation.arguments && !invocation.arguments->parameters.empty())
                return false;
            syntax = invocation.left;
        }

        if (syntax->kind == syntax::SyntaxKind::IdentifierName)
            return true;
        if (syntax->kind == syntax::SyntaxKind::ScopedName &&
            syntax->as<syntax::ScopedNameSyntax>().left->kind == syntax::SyntaxKind::SuperHandle) {
            return true;
        }
        return !call.arguments().empty() && call.arguments()[0]->isThisHandle();
    }

    bool inConstructor = false;
};
} // namespace no_randomize_in_constructor

using namespace no_randomize_in_constructor;

class NoRandomizeInConstructor : public TidyCheck {
public:
    [[maybe_unused]] explicit NoRandomizeInConstructor(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::NoRandomizeInConstructor; }

    std::string diagString() const override {
        return "randomize() called on this inside a constructor; an extended class initializes "
               "its properties after super.new() returns, overwriting the random values; randomize "
               "after construction";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "NoRandomizeInConstructor"; }

    std::string description() const override {
        return "Checks for randomize() with no arguments called on the object being built from "
               "inside a class constructor. Such a call also randomizes the members of an "
               "extended class, but those are initialized after super.new() returns, so their "
               "random values are overwritten. Randomize after construction instead. Calls with "
               "arguments are not flagged.";
    }

    std::string shortDescription() const override {
        return "Checks for randomize() called inside a class constructor.";
    }
};

REGISTER(NoRandomizeInConstructor, NoRandomizeInConstructor, TidyKind::Constraint)
