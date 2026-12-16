// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"
#include <algorithm>
#include <optional>
#include <vector>

#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"

using namespace slang;
using namespace slang::ast;

namespace dist_items_overlap {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ConstraintBlockSymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        inConstraint = true;
        visitDefault(symbol);
        inConstraint = false;
    }

    void handle(const DistExpression& dist) {
        if (inConstraint) {
            std::vector<Range> ranges;
            for (auto& item : dist.items()) {
                if (auto range = literalRange(item.value)) {
                    for (auto& prev : ranges) {
                        if (range->lo <= prev.hi && prev.lo <= range->hi) {
                            diags.add(diag::DistItemsOverlap, item.value.sourceRange);
                            break;
                        }
                    }
                    ranges.push_back(*range);
                }
            }
        }
        visitDefault(dist);
    }

private:
    struct Range {
        int64_t lo;
        int64_t hi;
    };

    static std::optional<int64_t> literal(const Expression& e) {
        auto& expr = e.unwrapImplicitConversions();
        if (expr.kind != ExpressionKind::IntegerLiteral)
            return std::nullopt;
        return expr.as<IntegerLiteral>().getValue().as<int64_t>();
    }

    // A literal value or a [lo:hi] range of literals; anything else is not analysed.
    static std::optional<Range> literalRange(const Expression& e) {
        auto& expr = e.unwrapImplicitConversions();
        if (expr.kind == ExpressionKind::ValueRange) {
            auto& range = expr.as<ValueRangeExpression>();
            if (range.rangeKind != ValueRangeKind::Simple)
                return std::nullopt;
            auto lo = literal(range.left());
            auto hi = literal(range.right());
            if (lo && hi)
                return Range{std::min(*lo, *hi), std::max(*lo, *hi)};
            return std::nullopt;
        }
        if (auto v = literal(expr))
            return Range{*v, *v};
        return std::nullopt;
    }

    bool inConstraint = false;
};
} // namespace dist_items_overlap

using namespace dist_items_overlap;

class DistItemsOverlap : public TidyCheck {
public:
    [[maybe_unused]] explicit DistItemsOverlap(TidyKind kind,
                                               std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::DistItemsOverlap; }

    std::string diagString() const override {
        return "dist item overlaps an earlier item, so the weights of the overlapping values add "
               "up and the distribution is not what it appears to be";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "DistItemsOverlap"; }

    std::string description() const override {
        return "Checks for dist expressions in constraints where a literal value or literal range "
               "overlaps an earlier item. The weights then apply to the same values more than "
               "once, so the resulting distribution differs from the one the weights suggest. Only "
               "items made of integer literals are analysed.";
    }

    std::string shortDescription() const override {
        return "Checks for dist items with overlapping literal values or ranges.";
    }
};

REGISTER(DistItemsOverlap, DistItemsOverlap, TidyKind::Constraint)
