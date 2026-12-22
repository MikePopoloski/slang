// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CoverSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/Type.h"

using namespace slang;
using namespace slang::ast;

namespace covergroup_not_constructed {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    // Class properties of covergroup type, in declaration order. This includes the implicit
    // instance variable of an embedded covergroup.
    std::vector<const ClassPropertySymbol*> candidates;

    // Properties that are assigned somewhere in the design, by any class.
    std::set<const Symbol*> assigned;

    void handle(const ClassPropertySymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        if (symbol.getType().isCovergroup()) {
            if (symbol.getInitializer())
                assigned.insert(&symbol);
            else
                candidates.push_back(&symbol);
        }
        visitDefault(symbol);
    }

    void handle(const AssignmentExpression& expr) {
        if (auto sym = expr.left().getSymbolReference();
            sym && sym->kind == SymbolKind::ClassProperty)
            assigned.insert(sym);
        visitDefault(expr);
    }

    // True if the covergroup is a derived embedded covergroup (covergroup extends ...). It
    // replaces the instance of the base covergroup, which is the one the base class constructs.
    static bool isDerivedCovergroup(const ClassPropertySymbol& prop) {
        auto& type = prop.getType().getCanonicalType();
        return type.as<CovergroupType>().getBaseGroup() != nullptr;
    }

    void report() {
        for (auto prop : candidates) {
            if (assigned.contains(prop) || isDerivedCovergroup(*prop))
                continue;
            auto& cls = prop->getParentScope()->asSymbol();
            diags.add(diag::CovergroupNotConstructed, prop->location) << prop->name << cls.name;
        }
    }
};
} // namespace covergroup_not_constructed

using namespace covergroup_not_constructed;

class CovergroupNotConstructed : public TidyCheck {
public:
    [[maybe_unused]] explicit CovergroupNotConstructed(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        visitor.report();
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::CovergroupNotConstructed; }

    std::string diagString() const override {
        return "covergroup '{}' of class '{}' is never constructed with new, so it collects no "
               "coverage";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "CovergroupNotConstructed"; }

    std::string description() const override {
        return "Flags a class property of covergroup type, including the implicit instance "
               "variable of an embedded covergroup, that no code ever constructs. A covergroup "
               "is created only by an explicit new. The LRM says an embedded covergroup is "
               "created by assigning the result of new to its variable in the constructor of "
               "its class, and that if this assignment is missing the covergroup is not created "
               "and no data is sampled. In a UVM testbench the usual case is a subscriber or "
               "monitor that declares its covergroup and never news it. A property counts as "
               "constructed if it is assigned anywhere in the design or its declaration has an "
               "initializer; a covergroup declared outside a class may be constructed by any "
               "method or by a derived class. A derived covergroup declared with 'covergroup "
               "extends' is not flagged. A covergroup handed in from outside is not seen as "
               "constructed unless it is assigned to the property.";
    }

    std::string shortDescription() const override {
        return "Checks for a class covergroup that is never constructed with new.";
    }
};

REGISTER(CovergroupNotConstructed, CovergroupNotConstructed, TidyKind::Coverage)
