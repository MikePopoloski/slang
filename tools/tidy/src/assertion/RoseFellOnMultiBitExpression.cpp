// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

using namespace slang;
using namespace slang::ast;

namespace rose_fell_on_multi_bit_expression {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const CallExpression& call) {
        // $rose and $fell (and the global clock variants) look only at the least significant
        // bit of their argument, so a wider operand silently ignores the other bits.
        if (call.isSystemCall() && isEdgeFunction(call.getSubroutineName()) &&
            !call.arguments().empty()) {
            auto arg = call.arguments()[0];
            if (arg->type->isIntegral() && arg->type->getBitWidth() > 1 &&
                !skip(sourceManager->getFileName(arg->sourceRange.start()))) {
                diags.add(diag::RoseFellOnMultiBitExpression, arg->sourceRange)
                    << call.getSubroutineName() << arg->type->getBitWidth();
            }
        }
        visitDefault(call);
    }

private:
    static bool isEdgeFunction(std::string_view name) {
        return name == "$rose" || name == "$fell" || name == "$rose_gclk" || name == "$fell_gclk";
    }
};
} // namespace rose_fell_on_multi_bit_expression

using namespace rose_fell_on_multi_bit_expression;

class RoseFellOnMultiBitExpression : public TidyCheck {
public:
    [[maybe_unused]] explicit RoseFellOnMultiBitExpression(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::RoseFellOnMultiBitExpression; }

    std::string diagString() const override {
        return "{} looks only at bit 0 of this {}-bit expression; select the bit you mean, or "
               "build an edge mask such as ~$past(x) & x";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "RoseFellOnMultiBitExpression"; }

    std::string description() const override {
        return "Flags $rose, $fell, $rose_gclk and $fell_gclk applied to an expression wider "
               "than one bit. These functions evaluate only the least significant bit (LRM "
               "16.9.3), so a transition on any other bit of a bus, interrupt vector or "
               "one-hot state is silently ignored. Select the bit you mean (vec[2]), reduce the "
               "vector (|vec), or build a rising-edge mask with ~$past(vec) & vec and apply a "
               "reduction or $onehot to it.";
    }

    std::string shortDescription() const override {
        return "Checks for $rose/$fell applied to a multi-bit expression.";
    }
};

REGISTER(RoseFellOnMultiBitExpression, RoseFellOnMultiBitExpression, TidyKind::Assertion)
