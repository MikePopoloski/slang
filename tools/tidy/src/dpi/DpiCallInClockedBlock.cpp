// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/SemanticFacts.h"
#include "slang/ast/TimingControl.h"
#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"

using namespace slang;
using namespace slang::ast;

namespace dpi_call_in_clocked_block {

// True if the timing control has an edge (posedge, negedge or edge) on any of its events.
static bool hasEdge(const TimingControl& timing) {
    if (timing.kind == TimingControlKind::SignalEvent)
        return timing.as<SignalEventControl>().edge != EdgeKind::None;
    if (timing.kind == TimingControlKind::EventList) {
        for (auto ev : timing.as<EventListControl>().events) {
            if (hasEdge(*ev))
                return true;
        }
    }
    return false;
}

// Collects the calls to DPI imports found anywhere in a statement.
struct DpiCallFinder : public ASTVisitor<DpiCallFinder, VisitFlags::AllCanonical> {
    std::vector<const CallExpression*> calls;

    void handle(const CallExpression& call) {
        if (!call.isSystemCall()) {
            auto sub = std::get<0>(call.subroutine);
            if (sub && sub->flags.has(MethodFlags::DPIImport))
                calls.push_back(&call);
        }
        visitDefault(call);
    }
};

struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const ProceduralBlockSymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)

        // Only a block with an edge event control runs once per clock edge: always_ff, or a plain
        // always with posedge, negedge or edge. A level-sensitive always (@*, always_comb) is not
        // a clock.
        if (symbol.procedureKind != ProceduralBlockKind::Always &&
            symbol.procedureKind != ProceduralBlockKind::AlwaysFF) {
            return;
        }

        auto& body = symbol.getBody();
        if (body.kind != StatementKind::Timed || !hasEdge(body.as<TimedStatement>().timing))
            return;

        DpiCallFinder finder;
        body.as<TimedStatement>().stmt.visit(finder);
        for (auto call : finder.calls) {
            diags.add(diag::DpiCallInClockedBlock, call->sourceRange.start())
                << call->getSubroutineName();
        }
    }
};
} // namespace dpi_call_in_clocked_block

using namespace dpi_call_in_clocked_block;

class DpiCallInClockedBlock : public TidyCheck {
public:
    [[maybe_unused]] explicit DpiCallInClockedBlock(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::DpiCallInClockedBlock; }

    std::string diagString() const override {
        return "DPI import '{}' is called on every clock edge; cross the DPI boundary once per "
               "transaction instead";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "DpiCallInClockedBlock"; }

    std::string description() const override {
        return "Flags a call to a DPI import made directly inside an always_ff block, or inside "
               "an always block with a posedge, negedge or edge event control. Such a call runs "
               "once per clock edge, so a design that simulates millions of cycles pays the "
               "cost of crossing between SystemVerilog and C on each one, which usually "
               "dominates the run time. Cross the DPI boundary at transaction level instead: "
               "move the call to a testbench task or class method that runs once per "
               "transaction, and pass a whole transaction (a struct or an array) in one call. "
               "Only calls written inside the clocked block are found; a call made through a "
               "SystemVerilog function or task that the block calls, or a call in a "
               "testbench loop that waits on a clock, is not. A call guarded by an if is still "
               "flagged. The check is a performance recommendation, not an LRM rule, so it is "
               "disabled by default.";
    }

    std::string shortDescription() const override {
        return "Checks for DPI import calls inside clocked always blocks.";
    }
};

REGISTER(DpiCallInClockedBlock, DpiCallInClockedBlock, TidyKind::DPI)
