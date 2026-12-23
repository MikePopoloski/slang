// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/expressions/AssertionExpr.h"
#include "slang/util/FlatMap.h"

using namespace slang;
using namespace slang::ast;

namespace unbounded_delay_in_consequent {

// Returns the first unbounded delay found in a consequent after which no failure is possible,
// or nullptr if there is none. Operators under which a later failure is still possible, or which
// invert the result, end the search: not, reject_on, intersect, within, throughout, until, iff
// and implies. So do explicit strong() and weak(), where the author has chosen the semantics.
static const SequenceConcatExpr::Element* findUnbounded(const AssertionExpr& expr,
                                                        bool inConsequent) {
    switch (expr.kind) {
        case AssertionExprKind::Simple: {
            auto& simple = expr.as<SimpleAssertionExpr>();
            if (simple.expr.kind == ExpressionKind::AssertionInstance) {
                auto& instance = simple.expr.as<AssertionInstanceExpression>();
                if (!instance.isRecursiveProperty)
                    return findUnbounded(instance.body, inConsequent);
            }
            return nullptr;
        }
        case AssertionExprKind::SequenceConcat:
            for (auto& element : expr.as<SequenceConcatExpr>().elements) {
                if (inConsequent && !element.delay.max)
                    return &element;
                if (auto found = findUnbounded(*element.sequence, inConsequent))
                    return found;
            }
            return nullptr;
        case AssertionExprKind::SequenceWithMatch:
            return findUnbounded(expr.as<SequenceWithMatchExpr>().expr, inConsequent);
        case AssertionExprKind::FirstMatch:
            return findUnbounded(expr.as<FirstMatchAssertionExpr>().seq, inConsequent);
        case AssertionExprKind::Clocking:
            return findUnbounded(expr.as<ClockingAssertionExpr>().expr, inConsequent);
        case AssertionExprKind::DisableIff:
            return findUnbounded(expr.as<DisableIffAssertionExpr>().expr, inConsequent);
        case AssertionExprKind::Abort: {
            auto& abort = expr.as<AbortAssertionExpr>();
            if (abort.action == AbortAssertionExpr::Reject)
                return nullptr;
            return findUnbounded(abort.expr, inConsequent);
        }
        case AssertionExprKind::Unary: {
            auto& unary = expr.as<UnaryAssertionExpr>();
            if (unary.op == UnaryAssertionOperator::Not)
                return nullptr;
            return findUnbounded(unary.expr, inConsequent);
        }
        case AssertionExprKind::Conditional: {
            auto& cond = expr.as<ConditionalAssertionExpr>();
            if (auto found = findUnbounded(cond.ifExpr, inConsequent))
                return found;
            return cond.elseExpr ? findUnbounded(*cond.elseExpr, inConsequent) : nullptr;
        }
        case AssertionExprKind::Case: {
            auto& caseExpr = expr.as<CaseAssertionExpr>();
            for (auto& item : caseExpr.items) {
                if (auto found = findUnbounded(*item.body, inConsequent))
                    return found;
            }
            return caseExpr.defaultCase ? findUnbounded(*caseExpr.defaultCase, inConsequent)
                                        : nullptr;
        }
        case AssertionExprKind::Binary: {
            auto& binary = expr.as<BinaryAssertionExpr>();
            switch (binary.op) {
                case BinaryAssertionOperator::OverlappedImplication:
                case BinaryAssertionOperator::NonOverlappedImplication:
                case BinaryAssertionOperator::OverlappedFollowedBy:
                case BinaryAssertionOperator::NonOverlappedFollowedBy:
                    return findUnbounded(binary.right, true);
                case BinaryAssertionOperator::And:
                case BinaryAssertionOperator::Or:
                    if (auto found = findUnbounded(binary.left, inConsequent))
                        return found;
                    return findUnbounded(binary.right, inConsequent);
                default:
                    return nullptr;
            }
        }
        default:
            return nullptr;
    }
}

struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::StatementsCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ConcurrentAssertionStatement& stmt) {
        NEEDS_SKIP_STATEMENT(stmt)

        // A sequence with neither strong nor weak is weak only in assert and assume; in cover,
        // restrict and expect statements it is strong.
        if (stmt.assertionKind == AssertionKind::Assert ||
            stmt.assertionKind == AssertionKind::Assume) {
            // A delay in a named property is reported once however often it is asserted.
            auto element = findUnbounded(stmt.propertySpec, false);
            if (element && reported.emplace(element->delayRange.start()).second)
                diags.add(diag::UnboundedDelayInConsequent, element->delayRange);
        }
        visitDefault(stmt);
    }

private:
    flat_hash_set<SourceLocation> reported;
};
} // namespace unbounded_delay_in_consequent

using namespace unbounded_delay_in_consequent;

class UnboundedDelayInConsequent : public TidyCheck {
public:
    [[maybe_unused]] explicit UnboundedDelayInConsequent(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::UnboundedDelayInConsequent; }

    std::string diagString() const override {
        return "unbounded delay in the consequent of a weak sequence; nothing after it can make "
               "the assertion fail, so use strong() or a bounded range";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "UnboundedDelayInConsequent"; }

    std::string description() const override {
        return "Checks for an unbounded delay such as ##[1:$] in the consequent of an assert or "
               "assume property. A sequence there is weak unless strong() is written, and no "
               "finite trace can show that it will never match, so nothing after the delay can "
               "make the assertion fail. Use strong(), s_eventually or a bounded range.";
    }

    std::string shortDescription() const override {
        return "Checks for unbounded delays in the consequent of assertions.";
    }
};

REGISTER(UnboundedDelayInConsequent, UnboundedDelayInConsequent, TidyKind::Assertion)
