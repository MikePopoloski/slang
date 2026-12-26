// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CoverSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/util/FlatMap.h"

using namespace slang;
using namespace slang::ast;

namespace covergroup_never_sampled {

// Returns the covergroup class property that the expression names, directly or through a
// handle such as sub.cg, and nullptr for anything else.
static const Symbol* covergroupProperty(const Expression& expr) {
    auto symbol = expr.getSymbolReference();
    if (!symbol || symbol->kind != SymbolKind::ClassProperty)
        return nullptr;
    return symbol->as<ClassPropertySymbol>().getType().isCovergroup() ? symbol : nullptr;
}

struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    // Properties are identified by their declaration location, which is the same for every
    // specialization of a parameterized class.
    std::vector<const ClassPropertySymbol*> candidates;
    flat_hash_set<SourceLocation> constructed;
    flat_hash_set<SourceLocation> sampled;

    void handle(const ClassPropertySymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        if (symbol.getType().isCovergroup()) {
            candidates.push_back(&symbol);
            if (symbol.getInitializer())
                constructed.insert(symbol.location);
        }
        visitDefault(symbol);
    }

    void handle(const CallExpression& call) {
        auto handle = call.thisClass();
        auto prop = handle ? covergroupProperty(*handle) : nullptr;
        if (!prop) {
            visitDefault(call);
            return;
        }

        // A method call on the covergroup does not let its handle escape.
        if (call.getSubroutineName() == "sample")
            sampled.insert(prop->location);
        visitHandleBase(*handle);
        for (auto arg : call.arguments())
            arg->visit(*this);
    }

    void handle(const AssignmentExpression& expr) {
        if (auto prop = covergroupProperty(expr.left())) {
            constructed.insert(prop->location);
            visitHandleBase(expr.left());
            expr.right().visit(*this);
            return;
        }
        visitDefault(expr);
    }

    void handle(const BinaryExpression& expr) {
        // Comparing the handle with null does not let it escape either.
        if (covergroupProperty(expr.left()) && expr.right().type->isNull())
            visitHandleBase(expr.left());
        else if (covergroupProperty(expr.right()) && expr.left().type->isNull())
            visitHandleBase(expr.right());
        else
            visitDefault(expr);
    }

    void handle(const MemberAccessExpression& expr) {
        // Reading a member of the covergroup, such as cg.option, is not an escape.
        if (covergroupProperty(expr.value())) {
            visitHandleBase(expr.value());
            return;
        }
        markEscaped(expr);
        visitDefault(expr);
    }

    void handle(const NamedValueExpression& expr) { markEscaped(expr); }

    void report() {
        for (auto prop : candidates) {
            auto& type = prop->getType().getCanonicalType().as<CovergroupType>();
            // A covergroup with a clocking or block event samples itself. One that is never
            // constructed is a different problem, and a derived covergroup is sampled through
            // the base covergroup's name.
            if (type.getCoverageEvent() || type.getBaseGroup() ||
                !constructed.contains(prop->location) || sampled.contains(prop->location) ||
                !reported.insert(prop->location).second) {
                continue;
            }
            auto& cls = prop->getParentScope()->asSymbol();
            diags.add(diag::CovergroupNeverSampled, prop->location) << prop->name << cls.name;
        }
    }

private:
    flat_hash_set<SourceLocation> reported;

    // Any other use of the handle may copy it somewhere that samples it, so it counts as
    // sampled.
    void markEscaped(const Expression& expr) {
        if (auto prop = covergroupProperty(expr))
            sampled.insert(prop->location);
    }

    // For sub.cg, visits sub without treating cg itself as used.
    void visitHandleBase(const Expression& expr) {
        if (expr.kind == ExpressionKind::MemberAccess)
            expr.as<MemberAccessExpression>().value().visit(*this);
    }
};
} // namespace covergroup_never_sampled

using namespace covergroup_never_sampled;

class CovergroupNeverSampled : public TidyCheck {
public:
    [[maybe_unused]] explicit CovergroupNeverSampled(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        visitor.report();
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::CovergroupNeverSampled; }

    std::string diagString() const override {
        return "covergroup '{}' of class '{}' has no coverage event and sample() is never "
               "called, so it collects no coverage";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "CovergroupNeverSampled"; }

    std::string description() const override {
        return "Flags a class covergroup that is constructed but has no clocking or block event "
               "and whose sample() method is never called anywhere in the design. Without a "
               "coverage event a covergroup is sampled only by calling sample(). A handle that "
               "is copied or passed elsewhere counts as sampled. Code outside the compilation "
               "is not seen, so a library linted on its own may report covergroups that its "
               "users sample.";
    }

    std::string shortDescription() const override {
        return "Checks for class covergroups that are never sampled.";
    }
};

REGISTER(CovergroupNeverSampled, CovergroupNeverSampled, TidyKind::Coverage)
