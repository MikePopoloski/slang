// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"
#include <set>
#include <vector>

#include "slang/ast/symbols/ClassSymbols.h"

using namespace slang;
using namespace slang::ast;

namespace rand_dynamic_array_has_size_constraint {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ClassPropertySymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        if (symbol.randMode != RandMode::None) {
            // Associative arrays are also 'dynamically sized' but have no size to constrain.
            auto& type = symbol.getType().getCanonicalType();
            if (type.kind == SymbolKind::DynamicArrayType || type.isQueue())
                declared.push_back(&symbol);
        }
        visitDefault(symbol);
    }

    void handle(const ConstraintBlockSymbol& symbol) {
        inConstraint = true;
        visitDefault(symbol);
        inConstraint = false;
    }

    void handle(const CallExpression& call) {
        // Any size() call in a constraint counts as constraining the size: the
        // constraint may be a comparison, an 'inside', or part of an implication.
        if (inConstraint && call.isSystemCall() && call.getSubroutineName() == "size" &&
            !call.arguments().empty()) {
            if (auto sym = call.arguments()[0]->getSymbolReference())
                sized.emplace(sym);
        }
        visitDefault(call);
    }

    void report() {
        for (auto prop : declared) {
            if (!sized.contains(prop))
                diags.add(diag::RandDynamicArrayHasSizeConstraint, prop->location) << prop->name;
        }
    }

private:
    bool inConstraint = false;
    std::vector<const Symbol*> declared;
    std::set<const Symbol*> sized;
};
} // namespace rand_dynamic_array_has_size_constraint

using namespace rand_dynamic_array_has_size_constraint;

class RandDynamicArrayHasSizeConstraint : public TidyCheck {
public:
    [[maybe_unused]] explicit RandDynamicArrayHasSizeConstraint(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        visitor.report();
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::RandDynamicArrayHasSizeConstraint; }

    std::string diagString() const override {
        return "rand dynamic array or queue '{}' has no size() constraint in any constraint block";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "RandDynamicArrayHasSizeConstraint"; }

    std::string description() const override {
        return "Checks that every rand dynamic array or queue has its size() constrained in a "
               "constraint block. Without one, randomize() does not choose a size, so the array "
               "keeps its current size. Sizes set outside constraint blocks, such as in an inline "
               "'randomize() with' or in new(), are not seen by this check.";
    }

    std::string shortDescription() const override {
        return "Checks that rand dynamic arrays and queues have a size() constraint.";
    }
};

REGISTER(RandDynamicArrayHasSizeConstraint, RandDynamicArrayHasSizeConstraint, TidyKind::Constraint)
