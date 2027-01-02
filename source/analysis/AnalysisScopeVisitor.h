//------------------------------------------------------------------------------
// AnalysisScopeVisitor.h
// Internal visitor for analyzing a scope
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "NetSegments.h"

#include "slang/analysis/AnalysisManager.h"
#include "slang/analysis/ValueDriver.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/EvalContext.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/diagnostics/GeneralDiags.h"
#include "slang/util/TypeTraits.h"

namespace slang::analysis {

using namespace ast;

/// Subroutines with any of these flags have no body to analyze.
inline constexpr bitmask<MethodFlags> NoBodyMethodFlags = MethodFlags::Pure |
                                                          MethodFlags::InterfaceExtern |
                                                          MethodFlags::DPIImport |
                                                          MethodFlags::Randomize |
                                                          MethodFlags::BuiltIn;

static bool hasNoBody(const SubroutineSymbol& symbol) {
    return symbol.flags.has(NoBodyMethodFlags) || !symbol.hasBody();
}

static bool hasUnusedAttrib(const Compilation& compilation, const Symbol& symbol) {
    for (auto attr : compilation.getAttributes(symbol)) {
        if (attr->name == "unused"sv || attr->name == "maybe_unused"sv)
            return attr->getValue().isTrue();
    }
    return false;
}

// Determines whether the given port is a candidate for checking
// whether it is driven after all drivers in the design are known.
static bool canCheckDrivers(const PortSymbol& port) {
    if (port.direction != ArgumentDirection::Out || !port.internalSymbol ||
        port.getInternalExpr() || port.name.empty() || port.name == "_"sv) {
        return false;
    }

    auto& symbol = port.internalSymbol->as<ValueSymbol>();
    auto& compilation = port.getParentScope()->getCompilation();
    if (hasUnusedAttrib(compilation, port) || hasUnusedAttrib(compilation, symbol))
        return false;

    // Multiple ports connected to the same internal symbol is
    // complicated and not worth trying to diagnose.
    auto portRef = symbol.getFirstPortBackref();
    if (portRef && portRef->getNextBackreference())
        return false;

    auto& type = symbol.getType();
    if (type.isError() || !type.isFixedSize() || type.getSelectableWidth() == 0)
        return false;

    // A port that is never assigned anywhere in the source is the domain
    // of the UndrivenPort warning; don't issue a duplicate for it.
    // Note that this is independent of whether that warning is enabled.
    if (auto syntax = symbol.getSyntax()) {
        auto [_, lvalue] = compilation.isReferenced(*syntax);
        if (!lvalue)
            return false;
    }

    // Nets with an implicit pull or supply are always driven.
    if (symbol.kind == SymbolKind::Net) {
        switch (symbol.as<NetSymbol>().netType.netKind) {
            case NetType::Tri0:
            case NetType::Tri1:
            case NetType::Supply0:
            case NetType::Supply1:
            case NetType::Unknown:
                return false;
            default:
                break;
        }
    }

    return true;
}

struct AnalysisScopeVisitor {
    AnalysisManager::WorkerState& state;
    AnalysisContext& context;
    AnalysisManager& manager;
    AnalyzedScope& result;
    const AnalyzedProcedure* parentProcedure;
    bool hasConstraints = false;

    AnalysisScopeVisitor(AnalysisManager::WorkerState& state, AnalyzedScope& scope,
                         const AnalyzedProcedure* parentProcedure) :
        state(state), context(state.context), manager(*context.manager), result(scope),
        parentProcedure(parentProcedure) {}

    void visit(const InstanceSymbol& symbol) {
        if (symbol.body.flags.has(InstanceFlags::Uninstantiated))
            return;

        manager.analyzeSymbolAsync(symbol);
        checkShadow(symbol);
        visitExprs(symbol);

        for (auto conn : symbol.getPortConnections()) {
            manager.driverTracker.add(state.context, state.driverAlloc, *conn, symbol);
            state.needsNetMerging |= checkPortNets(state.context, *conn, symbol);
            if (auto expr = conn->getExpression())
                noteNetRefs(*expr);
        }
    }

    void visit(const CheckerInstanceSymbol& symbol) {
        // Ignore procedural checkers here; they will be handled by their parent procedure.
        if (symbol.body.flags.has(InstanceFlags::Uninstantiated) || symbol.body.isProcedural)
            return;

        manager.analyzeSymbolAsync(symbol);
        checkShadow(symbol);
        visitExprs(symbol);

        for (auto& conn : symbol.getPortConnections()) {
            if (conn.formal.kind == SymbolKind::FormalArgument && conn.actual.index() == 0) {
                if (auto expr = std::get<0>(conn.actual)) {
                    manager.driverTracker.add(state.context, state.driverAlloc, *expr, symbol);
                    noteNetRefs(*expr);
                }
            }
        }
    }

    void visit(const PrimitiveInstanceSymbol& symbol) {
        checkShadow(symbol);
        visitExprs(symbol);

        for (auto expr : symbol.getPortConnections()) {
            if (expr->kind == ExpressionKind::Assignment) {
                auto& assign = expr->as<AssignmentExpression>();
                manager.driverTracker.add(state.context, state.driverAlloc, assign.left(), symbol);
                noteNetRefs(assign.left());
            }
        }
    }

    void visit(const PackageSymbol& symbol) {
        // Kick off an async analysis of the package.
        // Our caller up the chain (we must be in a compilation unit here)
        // will take care of looking these up and hooking them into the
        // final AnalyzedDesign that we return.
        manager.analyzeScopeAsync(symbol);
    }

    void visit(const GenerateBlockSymbol& symbol) {
        if (symbol.isUninstantiated)
            return;

        // For our purposes we can just flatten the content of generate
        // blocks into their parents.
        visitMembers(symbol);

        if (!symbol.isUnnamed)
            checkShadow(symbol);
    }

    void visit(const GenerateBlockArraySymbol& symbol) {
        if (!symbol.valid)
            return;

        visitMembers(symbol);

        if (!symbol.isUnnamed)
            checkShadow(symbol);
    }

    // We treat continuous assignments as procedures even though they
    // are technically not. The handling ends up being the same.
    template<typename T>
        requires(IsAnyOf<T, ProceduralBlockSymbol, ContinuousAssignSymbol>)
    void visit(const T& symbol) {
        result.procedures.emplace_back(manager.analyzeProcedure(context, symbol, parentProcedure));
        manager.driverTracker.add(state.context, state.driverAlloc, result.procedures.back());
        for (auto& listener : manager.procListeners)
            listener(result.procedures.back());

        if constexpr (std::is_same_v<T, ContinuousAssignSymbol>) {
            // Net merging can't share the body of an instance that's driven by a
            // hierarchical name, since the driver only applies to that instance.
            auto& expr = symbol.getAssignment();
            if (expr.kind == ExpressionKind::Assignment)
                noteNetRefs(expr.template as<AssignmentExpression>().left());
        }
    }

    void visit(const SubroutineSymbol& symbol) {
        auto checkClassMethod = [&]() {
            // If this is a virtual method that overrides a base class method
            // it counts as used, since a call to the concrete base method may
            // actually be a call to this one at runtime.
            if (!symbol.getOverride() && !symbol.flags.has(MethodFlags::PrePostRandomize)) {
                if (symbol.visibility == Visibility::Local)
                    checkUnused(symbol, diag::UnusedLocalClassMethod, diag::UnusedLocalClassMethod);
                else
                    checkUnused(symbol, diag::UnusedClassMethod, diag::UnusedClassMethod);
            }
        };

        if (symbol.flags.has(NoBodyMethodFlags)) {
            if (symbol.flags.has(MethodFlags::DPIImport))
                checkUnused(symbol, diag::UnusedDPIImport, diag::UnusedDPIImport);
            else if (symbol.flags.has(MethodFlags::Pure | MethodFlags::Virtual))
                checkClassMethod();

            return;
        }

        if (!symbol.hasBody())
            return;

        manager.analyzeSubroutine(context, symbol, parentProcedure);

        checkShadow(symbol);
        visitMembers(symbol);

        auto& parentSym = symbol.getParentScope()->asSymbol();
        if (parentSym.kind == SymbolKind::ClassType) {
            if (symbol.flags.has(MethodFlags::Constructor) && !parentSym.name.empty()) {
                checkUnused(symbol, diag::UnusedConstructor, diag::UnusedConstructor,
                            [&]() { return parentSym.name; });
            }
            else {
                checkClassMethod();
            }
        }
        else {
            checkUnused(symbol, diag::UnusedSubroutine, diag::UnusedPackageSubroutine, [&]() {
                return SemanticFacts::getSubroutineKindStr(symbol.subroutineKind);
            });
        }
    }

    void visit(const MethodPrototypeSymbol& symbol) {
        // Deliberately don't visit the method prototype's formal arguments.
        if (auto sub = symbol.getSubroutine())
            sub->visit(*this);
    }

    void visit(const ClassType& symbol) {
        if (!symbol.genericClass)
            checkShadow(symbol);

        manager.analyzeSymbolAsync(symbol);
    }

    void visit(const CovergroupType& symbol) {
        manager.analyzeSymbolAsync(symbol);
        checkShadow(symbol);
        visitExprs(symbol);
    }

    void visit(const GenericClassDefSymbol& symbol) {
        checkShadow(symbol);
        for (auto spec : symbol.specializations())
            spec->visit(*this);
    }

    void visit(const NetType& symbol) {
        checkShadow(symbol);
        visitExprs(symbol);

        // Check that there are no drivers for the argument to the resolution function.
        if (auto func = symbol.getResolutionFunction(); func && !hasNoBody(*func)) {
            manager.analyzeSubroutine(context, *func, parentProcedure);

            auto args = func->getArguments();
            if (args.size() == 1) {
                auto drivers = manager.getDrivers(*args[0]);
                if (!drivers.empty()) {
                    auto& diag = context.addDiag(symbol, diag::NTResolveArgModify,
                                                 drivers[0]->getSourceRange());
                    diag << symbol.name << args[0]->name;
                    diag.addNote(diag::NoteReferencedHere, symbol.location);
                }
            }
        }
    }

    void visit(const NetSymbol& symbol) {
        checkShadow(symbol);
        visitExprs(symbol);

        // Interconnect nets take their net type from what they connect to.
        // That's resolved for the whole design after analysis.
        if (symbol.netType.netKind == NetType::Interconnect)
            state.needsNetMerging = true;
        else if (symbol.netType.netKind == NetType::UWire)
            state.hasUWires = true;

        if (symbol.isImplicit) {
            checkValueUnused(symbol, diag::UnusedImplicitNet, diag::UnusedImplicitNet,
                             diag::UnusedImplicitNet, {});
        }
        else {
            checkValueUnused(symbol, diag::UnusedNet, diag::UndrivenNet, diag::UnusedButSetNet, {});
        }
    }

    void visit(const NetAliasSymbol& symbol) {
        visitExprs(symbol);

        // Aliased nets become one net, which is checked as a whole for
        // multiple uwire drivers after analysis.
        state.needsNetMerging = true;
        for (auto ref : symbol.getNetReferences())
            noteNetRefs(*ref);
    }

    void visit(const VariableSymbol& symbol) {
        visitExprs(symbol);

        if (symbol.flags.has(VariableFlags::CompilerGenerated |
                             VariableFlags::ImmutableCoverageOption |
                             VariableFlags::CheckerFreeVariable)) {
            return;
        }

        if (symbol.kind != SymbolKind::ClockVar)
            checkShadow(symbol);

        if (symbol.kind == SymbolKind::Variable) {
            // Class handles and covergroups are considered used if they are
            // constructed, since construction can have side effects.
            auto& type = symbol.getType();
            if (type.isClass() || type.isCovergroup()) {
                if (auto init = symbol.getDeclaredType()->getInitializer();
                    init && (init->kind == ExpressionKind::NewClass ||
                             init->kind == ExpressionKind::NewCovergroup)) {
                    return;
                }
            }

            checkValueUnused(symbol, diag::UnusedVariable, diag::UnassignedVariable,
                             diag::UnusedButSetVariable, diag::UnusedPackageVar);
        }
        else if (symbol.kind == SymbolKind::FormalArgument) {
            auto parent = symbol.getParentScope();
            SLANG_ASSERT(parent);

            if (parent->asSymbol().kind == SymbolKind::Subroutine) {
                auto& sub = parent->asSymbol().as<SubroutineSymbol>();
                if (!sub.isVirtual())
                    checkValueUnused(symbol, diag::UnusedArgument, {}, {}, {});
            }
        }
        else if (symbol.kind == SymbolKind::ClockVar) {
            manager.driverTracker.add(state.context, state.driverAlloc,
                                      symbol.as<ClockVarSymbol>());
            if (auto expr = symbol.getInitializer())
                noteNetRefs(*expr);
        }
        else if (symbol.kind == SymbolKind::ClassProperty) {
            checkShadowProperty(symbol.as<ClassPropertySymbol>());
            if (symbol.as<ClassPropertySymbol>().visibility == Visibility::Local) {
                checkValueUnused(symbol, diag::UnusedLocalClassProperty,
                                 diag::UnassignedLocalProperty, diag::UnusedButSetLocalProperty,
                                 {});
            }
            else {
                checkValueUnused(symbol, diag::UnusedClassProperty, diag::UnassignedProperty,
                                 diag::UnusedButSetProperty, {});
            }
        }
    }

    void visit(const ParameterSymbol& symbol) {
        if (!symbol.isFromGenvar())
            checkShadow(symbol);
        checkUnused(symbol, diag::UnusedParameter, diag::UnusedPackageParameter);
    }

    void visit(const TypeParameterSymbol& symbol) {
        checkShadow(symbol);
        checkUnused(symbol, diag::UnusedTypeParameter, diag::UnusedPackageTypeParameter);
    }

    void visit(const TypeAliasType& symbol) {
        checkShadow(symbol);

        if (!manager.hasFlag(AnalysisFlags::CheckUnused))
            return;

        auto syntax = symbol.getSyntax();
        if (!syntax || symbol.name.empty())
            return;

        {
            auto [used, _] = isReferenced(*syntax);
            if (used)
                return;
        }

        // If this is a typedef for an enum declaration, count usage
        // of any of the enum values as a usage of the typedef itself
        // (since there's no good way otherwise to introduce enum values
        // without the typedef).
        auto& targetType = symbol.targetType.getType();
        if (targetType.kind == SymbolKind::EnumType) {
            for (auto& val : targetType.as<EnumType>().values()) {
                if (auto valSyntax = val.getSyntax()) {
                    auto [valUsed, _] = isReferenced(*valSyntax);
                    if (valUsed)
                        return;
                }
            }
        }

        addUnusedDiag(symbol,
                      isInPackage(symbol) ? diag::UnusedPackageTypedef : diag::UnusedTypedef);
    }

    void visit(const GenvarSymbol& symbol) {
        checkShadow(symbol);
        checkUnused(symbol, diag::UnusedGenvar, diag::UnusedGenvar);
    }

    void visit(const SequenceSymbol& symbol) {
        checkAssertionDecl(symbol, "sequence"sv);
        AnalyzedAssertion::checkDeclaration(context, symbol);
    }

    void visit(const PropertySymbol& symbol) {
        checkAssertionDecl(symbol, "property"sv);
        AnalyzedAssertion::checkDeclaration(context, symbol);
    }
    void visit(const LetDeclSymbol& symbol) { checkAssertionDecl(symbol, "let"sv); }
    void visit(const CheckerSymbol& symbol) { checkAssertionDecl(symbol, "checker"sv); }

    void visit(const ExplicitImportSymbol& symbol) {
        checkUnused(symbol, diag::UnusedImport, diag::UnusedImport);
    }

    void visit(const WildcardImportSymbol& symbol) {
        if (!manager.hasFlag(AnalysisFlags::CheckUnused))
            return;

        auto syntax = symbol.getSyntax();
        if (!syntax)
            return;

        auto [used, _] = isReferenced(*syntax);
        if (!used) {
            if (shouldWarnUnused(symbol))
                context.addDiag(symbol, diag::UnusedWildcardImport, symbol.location);
        }
    }

    void visit(const PortSymbol& symbol) {
        checkShadow(symbol);
        visitExprs(symbol);
        manager.driverTracker.add(state.context, state.driverAlloc, symbol);

        // Record output ports so we can check them for undriven bits
        // once all drivers in the design are known.
        if (manager.hasFlag(AnalysisFlags::CheckInstanceDrivers) && canCheckDrivers(symbol))
            state.outputPorts.push_back(&symbol);
    }

    void visit(const UninstantiatedDefSymbol& symbol) {
        visitExprs(symbol);

        // We don't know the directions of the ports of uninstantiated
        // definitions, so anything connected to them might be driven.
        if (manager.hasFlag(AnalysisFlags::CheckInstanceDrivers)) {
            for (auto conn : symbol.getPortConnections()) {
                if (conn && conn->kind == AssertionExprKind::Simple) {
                    conn->as<SimpleAssertionExpr>().expr.visitSymbolReferences(
                        [&](const Expression&, const Symbol& sym) {
                            if (sym.isValue())
                                state.unknownPortConns.emplace(&sym.as<ValueSymbol>());
                        });
                }
            }
        }
    }

    void visit(const MultiPortSymbol& symbol) {
        for (auto port : symbol.ports)
            port->visit(*this);
    }

    void visit(const ConstraintBlockSymbol& symbol) {
        checkShadow(symbol);
        visitExprs(symbol);
        hasConstraints = true;
    }

    template<typename T>
        requires(IsAnyOf<T, InstanceArraySymbol, ClockingBlockSymbol, AnonymousProgramSymbol,
                         SpecifyBlockSymbol, CovergroupBodySymbol, CoverCrossSymbol,
                         CoverCrossBodySymbol, StatementBlockSymbol, RandSeqProductionSymbol>)
    void visit(const T& symbol) {
        // For these symbol types we just descend into their members
        // and flatten them into their parent scope.
        checkShadow(symbol);
        visitExprs(symbol);
        visitMembers(symbol);
    }

    template<typename T>
        requires(IsAnyOf<T, EnumValueSymbol, InterfacePortSymbol, ModportSymbol, SpecparamSymbol,
                         PrimitiveSymbol, AssertionPortSymbol, CoverpointSymbol>)
    void visit(const T& symbol) {
        // These just check for shadowing.
        checkShadow(symbol);
        visitExprs(symbol);
    }

    template<typename T>
        requires(IsAnyOf<T, InvalidSymbol, RootSymbol, CompilationUnitSymbol, DefinitionSymbol,
                         AttributeSymbol, TransparentMemberSymbol, EmptyMemberSymbol,
                         ForwardingTypedefSymbol, InstanceBodySymbol, ModportPortSymbol,
                         ModportClockingSymbol, ElabSystemTaskSymbol, DefParamSymbol,
                         PrimitivePortSymbol, CoverageBinSymbol, TimingPathSymbol, PulseStyleSymbol,
                         SystemTimingCheckSymbol, ConfigBlockSymbol, CheckerInstanceBodySymbol> ||
                 std::is_base_of_v<Type, T>)
    void visit(const T& symbol) {
        // Everything else doesn't need to be analyzed (except visiting expressions, if necessary).
        visitExprs(symbol);
    }

private:
    template<typename T>
    void visitMembers(const T& symbol) {
        for (auto& member : symbol.members())
            member.visit(*this);
    }

    template<typename T>
    void visitExprs(const T& symbol) {
        manager.analyzeNonProceduralExprs(symbol);
    }

    // Notes any nets or interfaces in the expression that are named with a
    // hierarchical reference or through an interface port, and whether it uses
    // any nets declared outside of an instance.
    void noteNetRefs(const Expression& expr) {
        expr.visitSymbolReferences([&](const Expression& refExpr, const Symbol& symbol) {
            const HierarchicalReference* ref = nullptr;
            if (refExpr.kind == ExpressionKind::ArbitrarySymbol)
                ref = &refExpr.as<ArbitrarySymbolExpression>().hierRef;
            else if (refExpr.kind == ExpressionKind::HierarchicalValue &&
                     (getRefNet(symbol) || isExplicitModportPort(symbol))) {
                ref = &refExpr.as<HierarchicalValueExpression>().ref;
            }

            if (ref && !ref->path.empty())
                state.hierNetRefs.push_back(ref);

            if (symbol.kind == SymbolKind::Net &&
                !symbol.getParentScope()->getContainingInstance()) {
                state.usesGlobalNets = true;
            }
        });
    }

    void checkValueUnused(const ValueSymbol& symbol, DiagCode unusedCode,
                          std::optional<DiagCode> unsetCode, std::optional<DiagCode> unreadCode,
                          std::optional<DiagCode> packageCode) {
        if (!manager.hasFlag(AnalysisFlags::CheckUnused))
            return;

        auto syntax = symbol.getSyntax();
        if (!syntax || symbol.name.empty() || symbol.getType().isError())
            return;

        auto [rvalue, lvalue] = isReferenced(*syntax);

        // A declaration initializer (e.g. a net declaration assignment)
        // counts as driving the symbol.
        const bool hasInitializer = symbol.getDeclaredType()->getInitializerSyntax() != nullptr;

        auto portRef = symbol.getFirstPortBackref();
        if (portRef) {
            // This is a variable or net connected internally to a port.
            // If there is more than one port connection something unusually
            // complicated is going on so don't try to diagnose warnings.
            if (portRef->getNextBackreference())
                return;

            // Otherwise check and warn about the port being unused.
            switch (portRef->port->direction) {
                case ArgumentDirection::In:
                    if (!rvalue)
                        addUnusedDiag(symbol, diag::UnusedPort);
                    break;
                case ArgumentDirection::Out:
                    if (!lvalue && !hasInitializer)
                        addUnusedDiag(symbol, diag::UndrivenPort);
                    break;
                case ArgumentDirection::InOut:
                    if (!rvalue && !lvalue && !hasInitializer)
                        addUnusedDiag(symbol, diag::UnusedPort);
                    else if (!rvalue)
                        addUnusedDiag(symbol, diag::UnusedButSetPort);
                    else if (!lvalue && !hasInitializer)
                        addUnusedDiag(symbol, diag::UndrivenPort);
                    break;
                case ArgumentDirection::Ref:
                    if (!rvalue && !lvalue)
                        addUnusedDiag(symbol, diag::UnusedPort);
                    break;
            }
            return;
        }

        if (isInPackage(symbol)) {
            if (packageCode && !rvalue && !lvalue)
                addUnusedDiag(symbol, *packageCode);
            return;
        }

        if (!rvalue && !lvalue)
            addUnusedDiag(symbol, unusedCode);
        else if (!rvalue && unreadCode)
            addUnusedDiag(symbol, *unreadCode);
        else if (!lvalue && !hasInitializer && unsetCode &&
                 symbol.getRandMode() == RandMode::None) {
            addUnusedDiag(symbol, *unsetCode);
        }
    }

    template<typename TKindGetter = std::nullptr_t>
    void checkUnused(const Symbol& symbol, DiagCode code, DiagCode packageCode,
                     TKindGetter&& kindGetter = {}) {
        if (!manager.hasFlag(AnalysisFlags::CheckUnused))
            return;

        auto syntax = symbol.getSyntax();
        if (!syntax || symbol.name.empty())
            return;

        auto [used, _] = isReferenced(*syntax);
        if (!used && shouldWarnUnused(symbol)) {
            auto& diag = context.addDiag(symbol, isInPackage(symbol) ? packageCode : code);
            if constexpr (!std::is_same_v<TKindGetter, std::nullptr_t>) {
                diag << kindGetter();
            }
            diag << symbol.name;
        }
    }

    void checkAssertionDecl(const Symbol& symbol, std::string_view kind) {
        checkShadow(symbol);
        checkUnused(symbol, diag::UnusedAssertionDecl, diag::UnusedPackageAssertionDecl,
                    [&]() { return kind; });
    }

    bool shouldWarnUnused(const Symbol& symbol) {
        auto scope = symbol.getParentScope();
        SLANG_ASSERT(scope);
        return !scope->isUninstantiated() && symbol.name != "_"sv &&
               !hasUnusedAttrib(scope->getCompilation(), symbol);
    }

    void addUnusedDiag(const Symbol& symbol, DiagCode code) {
        if (shouldWarnUnused(symbol))
            context.addDiag(symbol, code) << symbol.name;
    }

    void checkShadowProperty(const ClassPropertySymbol& symbol) {
        if (!manager.hasFlag(AnalysisFlags::CheckShadow))
            return;

        if (symbol.name.empty() || symbol.name == "_"sv)
            return;

        auto scope = symbol.getParentScope();
        if (!scope || scope->asSymbol().kind != SymbolKind::ClassType)
            return;

        auto baseType = scope->asSymbol().as<ClassType>().getBaseClass();
        if (!baseType || baseType->isError())
            return;

        auto found = baseType->getCanonicalType().as<ClassType>().find(symbol.name);
        if (!found || found->kind != SymbolKind::ClassProperty)
            return;

        auto& diag = context.addDiag(symbol, diag::ShadowProperty, symbol.location);
        diag << symbol.name << found->getParentScope()->asSymbol().name;
        diag.addNote(diag::NoteDeclarationHere, found->location);
    }

    void checkShadow(const Symbol& symbol) {
        if (!manager.hasFlag(AnalysisFlags::CheckShadow))
            return;

        if (symbol.name.empty() || symbol.name == "_"sv)
            return;

        auto scope = symbol.getParentScope();
        while (scope) {
            scope = scope->asSymbol().getParentScope();
            if (!scope || scope->asSymbol().kind == SymbolKind::Root)
                break;

            // Members of some scopes (e.g. specparams in specify blocks) are
            // also visible in the parent scope; don't report those as
            // shadowing themselves.
            if (auto found = scope->find(symbol.name); found && found != &symbol) {
                auto code = (found->isValue() && symbol.isValue()) ? diag::ShadowValue
                                                                   : diag::ShadowHierarchy;

                auto& diag = context.addDiag(symbol, code, symbol.location);
                diag << symbol.name;
                diag.addNote(diag::NoteDeclarationHere, found->location);
                return;
            }
        }
    }

    bool isInPackage(const Symbol& symbol) {
        auto scope = symbol.getParentScope();
        SLANG_ASSERT(scope);
        return scope->asSymbol().kind == SymbolKind::Package;
    }

    std::pair<bool, bool> isReferenced(const syntax::SyntaxNode& node) const {
        return result.scope.getCompilation().isReferenced(node);
    }
};

} // namespace slang::analysis
