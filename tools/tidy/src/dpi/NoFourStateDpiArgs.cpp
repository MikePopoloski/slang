// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "ASTHelperVisitors.h"
#include "TidyDiags.h"

#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/SubroutineSymbols.h"

using namespace slang;
using namespace slang::ast;

namespace no_four_state_dpi_args {
struct MainVisitor : public TidyVisitor, ASTVisitor<MainVisitor, VisitFlags::AllCanonical> {
    explicit MainVisitor(Diagnostics& diagnostics) : TidyVisitor(diagnostics) {}

    void handle(const SubroutineSymbol& symbol) {
        NEEDS_SKIP_SYMBOL(symbol)
        if (symbol.flags.has(MethodFlags::DPIImport))
            checkArguments(symbol);
        visitDefault(symbol);
    }

    // Arguments of an exported subroutine and of an imported one cross the same boundary.
    void checkArguments(const SubroutineSymbol& sub) {
        for (auto arg : sub.getArguments()) {
            if (arg->getType().isFourState() && !skip(sourceManager->getFileName(arg->location))) {
                diags.add(diag::NoFourStateDpiArgs, arg->location) << arg->name << sub.name;
            }
        }
    }
};
} // namespace no_four_state_dpi_args

using namespace no_four_state_dpi_args;

class NoFourStateDpiArgs : public TidyCheck {
public:
    [[maybe_unused]] explicit NoFourStateDpiArgs(
        TidyKind kind, std::optional<slang::DiagnosticSeverity> severity) :
        TidyCheck(kind, severity) {}

    bool check(const RootSymbol& root, const slang::analysis::AnalysisManager&) override {
        MainVisitor visitor(diagnostics);
        root.visit(visitor);
        for (auto& dpiExport : root.getCompilation().getDPIExports()) {
            if (dpiExport.subroutine)
                visitor.checkArguments(*dpiExport.subroutine);
        }
        return diagnostics.empty();
    }

    DiagCode diagCode() const override { return diag::NoFourStateDpiArgs; }

    std::string diagString() const override {
        return "DPI argument '{}' of '{}' has a 4-state type; pass only 2-state types across the "
               "DPI boundary";
    }

    DiagnosticSeverity diagDefaultSeverity() const override { return DiagnosticSeverity::Warning; }

    std::string name() const override { return "NoFourStateDpiArgs"; }

    std::string description() const override {
        return "Checks DPI imported and exported subroutines for arguments (input, output, inout "
               "or ref) whose type is 4-state, including 4-state members of arrays, structs and "
               "unions. Passing 4-state values forces the C side to use the svLogic "
               "representations. The LRM allows it, so this is a policy check and is disabled by "
               "default.";
    }

    std::string shortDescription() const override {
        return "Checks for 4-state argument types in DPI imports and exports.";
    }
};

REGISTER(NoFourStateDpiArgs, NoFourStateDpiArgs, TidyKind::DPI)
