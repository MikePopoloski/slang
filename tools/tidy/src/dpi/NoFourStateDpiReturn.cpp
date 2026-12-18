// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/SubroutineSymbols.h"

using namespace slang;
using namespace slang::ast;

namespace no_four_state_dpi_return {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const SubroutineSymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        if (symbol.flags.has(MethodFlags::DPIImport))
            checkReturn(symbol);
        visitDefault(symbol);
    }

    // The return value of an exported subroutine and of an imported one cross the same boundary.
    // A function with no explicit return type has the implicit type logic, which is 4-state.
    void checkReturn(const SubroutineSymbol& sub) {
        if (sub.subroutineKind == SubroutineKind::Function && sub.getReturnType().isFourState() &&
            !skip(sourceManager->getFileName(sub.location))) {
            diags.add(diag::NoFourStateDpiReturn, sub.location) << sub.name;
        }
    }
};
} // namespace no_four_state_dpi_return

using namespace no_four_state_dpi_return;

class NoFourStateDpiReturn : public TidyCheck {
public:
    [[maybe_unused]] explicit NoFourStateDpiReturn(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        for (auto& dpiExport : root.getCompilation().getDPIExports()) {
            if (dpiExport.subroutine)
                visitor.checkReturn(*dpiExport.subroutine);
        }
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::NoFourStateDpiReturn; }

    std::string diagString() const override {
        return "DPI function '{}' returns a 4-state type; return only 2-state types across the "
               "DPI boundary";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "NoFourStateDpiReturn"; }

    std::string description() const override {
        return "Flags DPI imports and exports whose return type is 4-state. In practice that is "
               "scalar logic or reg and, easily missed, any function declared with no return "
               "type, which silently defaults to logic (wider 4-state returns are already an "
               "error in slang). A 4-state return reaches the C side as svLogic, where X and Z "
               "arrive as the values 3 and 2. C code written for a plain int or bool does not "
               "expect them, so a value that was unknown in simulation is read as ordinary data. "
               "Declare the return type as a 2-state type (bit, byte, int, ...) so that only "
               "well-defined values cross the DPI boundary. The LRM permits 4-state returns, so "
               "the check is disabled by default; enable it for a boundary that is meant to be "
               "2-state.";
    }

    std::string shortDescription() const override {
        return "Checks for a 4-state return type in DPI imports and exports.";
    }
};

REGISTER(NoFourStateDpiReturn, NoFourStateDpiReturn, TidyKind::DPI)
