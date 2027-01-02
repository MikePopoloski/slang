//------------------------------------------------------------------------------
// AnalysisManager.cpp
// Central manager for analyzing ASTs
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/analysis/AnalysisManager.h"

#include "AnalysisScopeVisitor.h"
#include "BitDescriptions.h"
#include "ConstraintAnalysis.h"
#include "NetMerger.h"
#include <fmt/format.h>

#include "slang/analysis/ClockInference.h"
#include "slang/analysis/DataFlowAnalysis.h"
#include "slang/ast/ASTDiagMap.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/CheckerSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/text/SourceManager.h"

namespace slang::analysis {

using namespace ast;

static const Scope& getAsScope(const Symbol& symbol) {
    switch (symbol.kind) {
        case SymbolKind::Instance: {
            auto& inst = symbol.as<InstanceSymbol>();
            if (auto body = inst.getCanonicalBody())
                return *body;
            return inst.body;
        }
        case SymbolKind::CheckerInstance:
            return symbol.as<CheckerInstanceSymbol>().body;
        default:
            return symbol.as<Scope>();
    }
}

Diagnostic& AnalysisContext::addDiag(const Symbol& symbol, DiagCode code, SourceLocation location) {
    return diagnostics.add(symbol, code, location);
}

Diagnostic& AnalysisContext::addDiag(const Symbol& symbol, DiagCode code, SourceRange sourceRange) {
    return diagnostics.add(symbol, code, sourceRange);
}

Diagnostic& AnalysisContext::addDiag(const Symbol& symbol, DiagCode code) {
    if (manager->sourceManager->isMacroLoc(symbol.location)) {
        return diagnostics.add(symbol, code, symbol.location);
    }
    else {
        return diagnostics.add(
            symbol, code, SourceRange{symbol.location, symbol.location + symbol.name.length()});
    }
}

bool AnalysisContext::isFromMacroBody(SourceLocation location) const {
    auto sm = manager->sourceManager;
    return sm && sm->isMacroLoc(location) && !sm->isMacroArgLoc(location);
}

AnalysisManager::AnalysisManager(AnalysisOptions options, std::shared_ptr<ThreadPool> threadPool) :
    options(options), threadPool(std::move(threadPool)) {

    if (this->threadPool) {
        const size_t count = this->threadPool->get_thread_count() + 1;
        workerStates.reserve(count);
        for (size_t i = 0; i < count; i++)
            workerStates.emplace_back(*this);
    }
    else {
        workerStates.emplace_back(*this);
    }
}

AnalysisManager::~AnalysisManager() = default;

void AnalysisManager::analyze(const Compilation& compilation) {
    if (!compilation.isElaborated())
        SLANG_THROW(std::runtime_error("Compilation must be elaborated before analysis"));

    SLANG_ASSERT(compilation.isFrozen());
    if (compilation.hasFatalErrors())
        return;

    if (sourceManager && sourceManager != compilation.getSourceManager()) {
        SLANG_THROW(
            std::runtime_error("AnalysisManager cannot be reused with different source managers"));
    }
    sourceManager = compilation.getSourceManager();

    // Analyze all compilation units first.
    auto& root = compilation.getRootNoFinalize();
    for (auto unit : root.compilationUnits)
        analyzeScopeAsync(*unit);

    for (auto instance : root.topInstances)
        analyzeSymbolAsync(*instance);
    wait();

    checkDefaultDisables(compilation);

    for (auto& ws : workerStates)
        ws.numUnorderedDiags = ws.context.diagnostics.size();

    auto& state = getState();
    driverTracker.finalize(state.context, state.driverAlloc, sourceManager);

    // Most designs don't need net and port collapsing. See needsNetMerging in
    // WorkerState for what does.
    std::vector<const HierarchicalReference*> hierNetRefs;
    bool needsNetMerging = false;
    bool usesGlobalNets = false;
    bool hasUWires = false;
    for (auto& ws : workerStates) {
        hierNetRefs.insert(hierNetRefs.end(), ws.hierNetRefs.begin(), ws.hierNetRefs.end());
        ws.hierNetRefs.clear();
        needsNetMerging |= std::exchange(ws.needsNetMerging, false);
        usesGlobalNets |= std::exchange(ws.usesGlobalNets, false);
        hasUWires |= std::exchange(ws.hasUWires, false);
    }

    netMergers.erase(&compilation);
    if (needsNetMerging) {
        netMergers.emplace(&compilation,
                           std::make_unique<NetMerger>(state.context, root, hierNetRefs,
                                                       usesGlobalNets, hasUWires));
    }

    if (hasFlag(AnalysisFlags::CheckInstanceDrivers))
        checkInstanceDrivers();

    // Report on unused definitions.
    if (hasFlag(AnalysisFlags::CheckUnused)) {
        for (auto def : compilation.getUnreferencedDefinitions()) {
            if (!def->name.empty() && def->name != "_"sv && !hasUnusedAttrib(compilation, *def)) {
                state.context.addDiag(*def, diag::UnusedDefinition) << def->getKindString();
            }
        }
    }
}

void AnalysisManager::checkDefaultDisables(const Compilation& compilation) {
    // Returns true if the given scope was visited during analysis. Generate blocks
    // are flattened into their parent scopes, and procedural checkers are analyzed
    // by the procedure that instantiates them.
    auto wasAnalyzed = [&](const Scope& scope) {
        auto curr = &scope;
        while (curr) {
            if (analyzedScopes.contains(curr))
                return true;

            auto& sym = curr->asSymbol();
            switch (sym.kind) {
                case SymbolKind::GenerateBlock:
                    if (sym.as<GenerateBlockSymbol>().isUninstantiated)
                        return false;
                    break;
                case SymbolKind::GenerateBlockArray:
                case SymbolKind::StatementBlock:
                    break;
                case SymbolKind::CheckerInstanceBody: {
                    auto& body = sym.as<CheckerInstanceBodySymbol>();
                    if (!body.isProcedural || !body.parentInstance)
                        return false;

                    curr = body.parentInstance->getParentScope();
                    continue;
                }
                default:
                    return false;
            }
            curr = sym.getParentScope();
        }
        return false;
    };

    // The default disable condition of a scope doesn't get the clock of the
    // assertions that use it, so check it like an explicit disable iff condition.
    // Default disable declarations are rare, so rather than looking for one in
    // every analyzed scope we check them all here at once.
    for (auto& [scope, expr] : compilation.getDefaultDisableMap()) {
        if (wasAnalyzed(*scope))
            analyzeNonProceduralExprs(*expr, scope->asSymbol(), /* isDisableCondition */ true);
    }
}

const AnalyzedScope* AnalysisManager::getAnalyzedScope(const Scope& scope) const {
    const AnalyzedScope* result = nullptr;
    analyzedScopes.cvisit(&scope, [&result](auto& item) {
        if (item.second)
            result = *item.second;
    });
    return result;
}

const AnalyzedProcedure* AnalysisManager::getAnalyzedSubroutine(
    const SubroutineSymbol& symbol) const {

    const AnalyzedProcedure* result = nullptr;
    analyzedSubroutines.cvisit(&symbol, [&result](auto& item) { result = item.second.get(); });
    return result;
}

std::vector<const AnalyzedAssertion*> AnalysisManager::getAnalyzedAssertions(
    const Symbol& symbol) const {

    std::vector<const AnalyzedAssertion*> results;
    analyzedAssertions.cvisit(&symbol, [&results](auto& item) {
        for (auto& elem : item.second)
            results.push_back(elem.get());
    });
    return results;
}

void AnalysisManager::analyzeAssertion(const AnalyzedProcedure& procedure,
                                       const ConcurrentAssertionStatement& stmt) {
    handleAssertion(std::make_unique<AnalyzedAssertion>(getState().context, procedure, stmt));
}

void AnalysisManager::analyzeAssertion(const AnalyzedProcedure& procedure,
                                       const AssertionInstanceExpression& expr) {
    handleAssertion(std::make_unique<AnalyzedAssertion>(getState().context, procedure, expr));
}

void AnalysisManager::analyzeAssertion(const TimingControl* contextualClock,
                                       const Symbol& parentSymbol,
                                       const AssertionInstanceExpression& expr) {
    handleAssertion(std::make_unique<AnalyzedAssertion>(getState().context, contextualClock,
                                                        parentSymbol, expr));
}

void AnalysisManager::analyzeCheckerInstance(const CheckerInstanceSymbol& inst,
                                             const AnalyzedProcedure& parentProcedure) {
    analyzeScopeBlocking(inst.body, &parentProcedure);
    analyzeNonProceduralExprs(inst);

    auto& state = getState();
    for (auto& conn : inst.getPortConnections()) {
        if (conn.formal.kind == SymbolKind::FormalArgument && conn.actual.index() == 0) {
            if (auto expr = std::get<0>(conn.actual))
                driverTracker.add(state.context, state.driverAlloc, *expr, inst);
        }
    }
}

void AnalysisManager::getFunctionValUses(const CallExpression& expr, const Symbol& containingSymbol,
                                         function_ref<bool(const SubroutineSymbol&)> visitPredicate,
                                         SmallVectorBase<const ValueDriver*>& drivers,
                                         SmallVectorBase<ReadRange>* reads) {
    if (expr.isSystemCall() || expr.thisClass() ||
        expr.getSubroutineKind() != SubroutineKind::Function) {
        return;
    }

    auto& subroutine = *std::get<const SubroutineSymbol*>(expr.subroutine);
    if (subroutine.flags.has(NoBodyMethodFlags)) {
        return;
    }

    // The contents of non-static class methods don't get propagated up
    // to the caller.
    auto subroutineParent = subroutine.getParentScope();
    SLANG_ASSERT(subroutineParent);
    if (subroutineParent->asSymbol().kind == SymbolKind::ClassType) {
        if (!subroutine.flags.has(MethodFlags::Static))
            return;
    }

    // If we've already visited this function then we don't need to
    // analyze it again.
    if (!visitPredicate(subroutine))
        return;

    // Get analysis for the function.
    auto& context = getState().context;
    auto& analysis = analyzeSubroutine(context, subroutine);

    // For each driver in the function, create a new driver that points to the
    // original driver but has the current procedure as the containing symbol.
    auto funcDrivers = analysis.getDrivers();
    drivers.reserve(drivers.size() + funcDrivers.size());

    auto isLocal = [&](const Symbol& symbol) {
        auto scope = symbol.getParentScope();
        while (scope && scope->asSymbol().kind == SymbolKind::StatementBlock)
            scope = scope->asSymbol().getParentScope();

        return scope == &subroutine;
    };

    for (auto driver : funcDrivers) {
        // The user can disable this inlining of drivers for function locals via a flag.
        if (hasFlag(AnalysisFlags::AllowMultiDrivenLocals) && isLocal(driver->getSymbol()))
            continue;

        auto newDriver = ValueDriver::create(context.alloc, driver->kind, driver->path,
                                             containingSymbol, DriverFlags::None,
                                             &expr.sourceRange);

        drivers.push_back(newDriver);
    }

    // Optionally collect reads from the function body.
    // Note: this excludes locally declared variables.
    if (reads) {
        for (auto& read : analysis.getReadSet()) {
            if (!isLocal(*read.symbol))
                reads->push_back(read);
        }
    }

    // Recurse into functions called by this function.
    for (auto call : analysis.getCallExpressions())
        getFunctionValUses(*call, containingSymbol, visitPredicate, drivers, reads);
}

void AnalysisManager::getTaskDrivers(const CallExpression& expr, const Symbol& containingSymbol,
                                     bool inTask, SmallSet<const SubroutineSymbol*, 2>& visited,
                                     SmallVectorBase<const ValueDriver*>& drivers) {
    // Collects drivers that getFunctionValUses doesn't inline into the calling
    // procedure: assignments in tasks and in non-static class methods, plus anything
    // those call. The single-driver rules for always_comb / always_latch / always_ff
    // forbid other processes from assigning a variable by any means [9.2.2.2], so
    // these need to be attributed to the caller too.
    if (expr.isSystemCall())
        return;

    auto& subroutine = *std::get<const SubroutineSymbol*>(expr.subroutine);
    if (subroutine.flags.has(NoBodyMethodFlags)) {
        return;
    }

    if (!visited.insert(&subroutine).second)
        return;

    auto subroutineParent = subroutine.getParentScope();
    SLANG_ASSERT(subroutineParent);
    const bool isClassMethod = subroutineParent->asSymbol().kind == SymbolKind::ClassType &&
                               !subroutine.flags.has(MethodFlags::Static);
    const bool isTask = subroutine.subroutineKind == SubroutineKind::Task;

    auto& context = getState().context;
    auto& analysis = analyzeSubroutine(context, subroutine);

    // Plain functions called directly by the procedure are already handled by
    // getFunctionValUses, so for those we only need to look at what they call.
    if (inTask || isTask || isClassMethod) {
        auto isLocalOrMember = [&](const Symbol& symbol) {
            auto scope = symbol.getParentScope();
            while (scope && scope->asSymbol().kind == SymbolKind::StatementBlock)
                scope = scope->asSymbol().getParentScope();

            // Class members are tracked per object, not per process.
            return scope == &subroutine ||
                   (scope && scope->asSymbol().kind == SymbolKind::ClassType);
        };

        // Assignments in a task called by a single-driver procedure don't count
        // as assignments by that procedure.
        auto flags = (inTask || isTask) ? DriverFlags::ViaTaskCall : DriverFlags::None;
        for (auto driver : analysis.getDrivers()) {
            if (isLocalOrMember(driver->getSymbol()))
                continue;

            drivers.push_back(ValueDriver::create(context.alloc, driver->kind, driver->path,
                                                  containingSymbol, flags, &expr.sourceRange));
        }
    }

    for (auto call : analysis.getCallExpressions())
        getTaskDrivers(*call, containingSymbol, inTask || isTask, visited, drivers);
}

void AnalysisManager::getTaskTimingControls(const CallExpression& expr,
                                            SmallSet<const SubroutineSymbol*, 2>& visited,
                                            SmallVectorBase<const Statement*>& controls) {
    if (expr.getSubroutineKind() != SubroutineKind::Task || expr.isSystemCall()) {
        return;
    }

    auto& subroutine = *std::get<const SubroutineSymbol*>(expr.subroutine);
    if (subroutine.flags.has(NoBodyMethodFlags)) {
        return;
    }

    // If we've already visited this task then we don't need to
    // analyze it again.
    if (!visited.insert(&subroutine).second)
        return;

    // Add timing controls from the task to our list.
    auto& analysis = analyzeSubroutine(getState().context, subroutine);
    auto taskTimingControls = analysis.getTimingControls();
    controls.insert(controls.end(), taskTimingControls.begin(), taskTimingControls.end());

    // If this task has any calls, we need to recursively add timing controls
    // from those calls as well.
    for (auto call : analysis.getCallExpressions())
        getTaskTimingControls(*call, visited, controls);
}

void AnalysisManager::analyzeNonProceduralExprs(const TimingControl& timing,
                                                const Symbol& containingSymbol,
                                                bool isAssertionClock) {
    NonProceduralExprVisitor visitor(*this, containingSymbol, /* isDisableCondition */ false,
                                     isAssertionClock);
    timing.visit(visitor);
}

void AnalysisManager::analyzeNonProceduralExprs(const Expression& expr,
                                                const Symbol& containingSymbol,
                                                bool isDisableCondition) {
    NonProceduralExprVisitor visitor(*this, containingSymbol, isDisableCondition);
    expr.visit(visitor);
}

void AnalysisManager::getSimulatedNetTypes(const NetSymbol& net,
                                           std::span<const InstanceSymbol* const> instancePath,
                                           SmallVectorBase<SimulatedNetRange>& results) const {
    auto scope = net.getParentScope();
    SLANG_ASSERT(scope);

    if (auto it = netMergers.find(&scope->getCompilation()); it != netMergers.end())
        it->second->getSimulatedNetTypes(net, instancePath, results);
    else
        NetMerger::getDeclaredNetTypes(net, results);
}

std::vector<const ValueDriver*> AnalysisManager::getDrivers(const ValueSymbol& symbol) const {
    return driverTracker.getDrivers(symbol);
}

std::optional<InstanceDriverState> AnalysisManager::getInstanceDriverState(
    const InstanceBodySymbol& symbol) const {
    return driverTracker.getInstanceState(symbol);
}

// A symbol's position in the hierarchy: its index and its ancestors' indices
// within their scopes, root first. Instance bodies use their instance's position.
static SmallVector<uint32_t> getHierarchyKey(const Symbol* symbol) {
    SmallVector<uint32_t> key;
    while (symbol) {
        if (symbol->kind == SymbolKind::InstanceBody) {
            if (auto inst = symbol->as<InstanceBodySymbol>().parentInstance)
                symbol = inst;
        }
        else if (symbol->kind == SymbolKind::CheckerInstanceBody) {
            if (auto inst = symbol->as<CheckerInstanceBodySymbol>().parentInstance)
                symbol = inst;
        }

        key.push_back(uint32_t(symbol->getIndex()));
        auto scope = symbol->getParentScope();
        symbol = scope ? &scope->asSymbol() : nullptr;
    }
    std::ranges::reverse(key);
    return key;
}

Diagnostics AnalysisManager::getDiagnostics() {
    wait();

    // When diagnostics share a code and location, the first one decides which
    // instance and expansion notes are reported. The ones from the parallel phase
    // and from default disables aren't issued in any particular order, so sort those
    // into hierarchy order. The rest stay at the end in their original order.
    using Key = std::tuple<DiagCode, SourceLocation>;
    flat_hash_map<Key, std::vector<std::pair<SmallVector<uint32_t>, const Diagnostic*>>> unordered;
    for (auto& state : workerStates) {
        auto& diags = state.context.diagnostics;
        for (size_t i = 0; i < state.numUnorderedDiags; i++)
            unordered[{diags[i].code, diags[i].location}].emplace_back(SmallVector<uint32_t>{},
                                                                       &diags[i]);
    }

    ASTDiagMap diagMap;
    bool isNew;
    for (auto& [_, group] : unordered) {
        if (group.size() > 1) {
            for (auto& [key, diag] : group)
                key = getHierarchyKey(diag->symbol);

            std::ranges::stable_sort(group, [](auto& a, auto& b) {
                return std::ranges::lexicographical_compare(a.first, b.first);
            });
        }

        for (auto& entry : group)
            diagMap.add(*entry.second, isNew);
    }

    for (auto& state : workerStates) {
        auto& diags = state.context.diagnostics;
        for (size_t i = state.numUnorderedDiags; i < diags.size(); i++)
            diagMap.add(diags[i], isNew);
    }

    return diagMap.coalesce(sourceManager);
}

AnalysisManager::Stats AnalysisManager::getStats() const {
    Stats stats;
    for (auto& state : workerStates) {
        stats.memoryUsage += state.context.alloc.getTotalBytesAllocated();
        stats.memoryUsage += state.scopeAlloc.getTotalBytesAllocated();
    }

    auto mapBytes = [](const auto& m) {
        return m.size() * sizeof(typename std::remove_reference_t<decltype(m)>::value_type);
    };
    stats.memoryUsage += mapBytes(analyzedScopes);
    stats.memoryUsage += mapBytes(analyzedSubroutines);
    stats.memoryUsage += mapBytes(analyzedAssertions);
    stats.memoryUsage += mapBytes(visitedNonProcCalls);

    stats.numScopes = analyzedScopes.size();
    stats.numProcedures = analyzedSubroutines.size();

    analyzedAssertions.visit_all([&](const auto& e) {
        stats.numAssertions += e.second.size();
        stats.memoryUsage += e.second.capacity() * sizeof(AnalyzedAssertion);
    });

    analyzedSubroutines.visit_all(
        [&](auto& item) { stats.memoryUsage += item.second->getMemoryUsage(); });

    analyzedScopes.visit_all([&](auto& item) {
        if (item.second) {
            auto& scope = *item.second.value();
            stats.numProcedures += scope.procedures.size();
            for (auto& proc : scope.procedures)
                stats.memoryUsage += proc.getMemoryUsage();
        }
    });

    return stats;
}

const AnalyzedScope& AnalysisManager::analyzeScopeBlocking(
    const Scope& scope, const AnalyzedProcedure* parentProcedure) {

    auto& state = getState();
    auto& result = *state.scopeAlloc.emplace(scope);

    AnalysisScopeVisitor visitor(state, result, parentProcedure);
    for (auto& member : scope.members())
        member.visit(visitor);

    // Check for constraint ordering cycles (func-arg implicit ordering and
    // explicit solve...before directives, LRM 18.5.11).
    if (visitor.hasConstraints)
        analyzeConstraints(state.context, scope);

    return result;
}

void AnalysisManager::analyzeSymbolAsync(const Symbol& symbol) {
    analyzeScopeAsync(getAsScope(symbol));

    // If this is an instance with a canonical body, record that
    // relationship in our map.
    if (symbol.kind == SymbolKind::Instance) {
        auto& inst = symbol.as<InstanceSymbol>();
        if (inst.getCanonicalBody()) {
            auto& state = getState();
            driverTracker.noteNonCanonicalInstance(state.context, state.driverAlloc, inst);
        }
    }
}

void AnalysisManager::analyzeScopeAsync(const Scope& scope) {
    // Kick off a new analysis task if we haven't already seen
    // this scope before.
    if (analyzedScopes.try_emplace(&scope, std::nullopt)) {
        if (threadPool) {
            threadPool->detach_task([this, &scope] {
                SLANG_TRY {
                    auto& result = analyzeScopeBlocking(scope);
                    addScopeResult(scope, result);
                }
                SLANG_CATCH(...) {
                    std::unique_lock<std::mutex> lock(mutex);
                    pendingException = std::current_exception();
                }
            });
        }
        else {
            auto& result = analyzeScopeBlocking(scope);
            addScopeResult(scope, result);
        }
    }
}

void AnalysisManager::addScopeResult(const Scope& scope, const AnalyzedScope& result) {
    analyzedScopes.visit(&scope, [&result](auto& item) { item.second = &result; });
    for (auto& listener : scopeListeners)
        listener(result);
}

AnalyzedProcedure AnalysisManager::analyzeProcedure(AnalysisContext& context, const Symbol& symbol,
                                                    const AnalyzedProcedure* parentProcedure) {
    if (customDFAProvider)
        return customDFAProvider(context, symbol, parentProcedure);

    DefaultDFA dfa(context, symbol, true);
    dfa.run();

    if (dfa.bad)
        return AnalyzedProcedure(symbol, parentProcedure);
    else
        return AnalyzedProcedure(context, symbol, parentProcedure, dfa);
}

const AnalyzedProcedure& AnalysisManager::analyzeSubroutine(
    AnalysisContext& context, const SubroutineSymbol& symbol,
    const AnalyzedProcedure* parentProcedure) {

    if (auto result = getAnalyzedSubroutine(symbol))
        return *result;

    auto proc = std::make_unique<AnalyzedProcedure>(
        analyzeProcedure(context, symbol, parentProcedure));

    const AnalyzedProcedure* result = nullptr;
    auto updater = [&result](auto& item) { result = item.second.get(); };

    if (analyzedSubroutines.try_emplace_and_cvisit(&symbol, std::move(proc), updater, updater)) {
        // If we successfully inserted a new procedure, we need to
        // add it to the driver tracker. If not, someone else already
        // did it for us.
        SLANG_ASSERT(result);

        auto& state = getState();
        driverTracker.add(state.context, state.driverAlloc, *result);

        for (auto& listener : procListeners)
            listener(*result);
    }

    return *result;
}

// The maximum number of undriven paths to list in a single diagnostic.
static constexpr size_t MaxUndrivenPaths = 8;

void AnalysisManager::checkInstanceDrivers() {
    flat_hash_set<const ValueSymbol*> unknownPortConns;
    for (auto& ws : workerStates)
        unknownPortConns.insert(ws.unknownPortConns.begin(), ws.unknownPortConns.end());

    // Which worker has which ports depends on thread timing, so put them in hierarchy
    // order to always report them the same way.
    std::vector<std::pair<SmallVector<uint32_t>, const PortSymbol*>> ports;
    for (auto& ws : workerStates) {
        for (auto port : ws.outputPorts)
            ports.emplace_back(getHierarchyKey(port), port);
    }
    std::ranges::sort(ports, [](auto& a, auto& b) {
        return std::ranges::lexicographical_compare(a.first, b.first);
    });

    auto& state = getState();
    for (auto& [_, port] : ports) {
        // If something else that we can't see might be driving this
        // symbol then we can't say anything about it.
        auto& symbol = port->internalSymbol->as<ValueSymbol>();
        if (unknownPortConns.contains(&symbol))
            continue;

        auto& type = symbol.getType();
        const uint64_t width = type.getSelectableWidth();

        SmallVector<BitRange> bounds;
        for (auto driver : driverTracker.getDrivers(symbol))
            bounds.push_back(driver->getBounds());

        if (bounds.empty()) {
            state.context.addDiag(*port, diag::UndrivenPortInstance, port->location) << port->name;
            continue;
        }

        // Find any gaps in coverage of the port's bits.
        std::ranges::sort(bounds);
        SmallVector<BitRange> gaps;
        uint64_t next = 0;
        for (auto [lo, hi] : bounds) {
            if (lo > next)
                gaps.emplace_back(next, lo - 1);
            next = std::max(next, hi + 1);
        }

        if (next < width)
            gaps.emplace_back(next, width - 1);

        if (!gaps.empty()) {
            SmallVector<std::string> undriven;
            const bool complete = describeBits(type, gaps, std::string(port->name), undriven,
                                               MaxUndrivenPaths);

            std::string str;
            for (auto& u : undriven) {
                if (!str.empty())
                    str += ", ";
                str += u;
            }

            if (!complete)
                str += ", ...";

            auto& diag = state.context.addDiag(*port, diag::PartiallyUndrivenPort, port->location);
            diag << port->name << str;
        }
    }
}

void AnalysisManager::handleAssertion(std::unique_ptr<AnalyzedAssertion>&& assertion) {
    if (!assertion->bad) {
        for (auto& listener : assertListeners)
            listener(*assertion);

        auto updater = [&](auto& item) { item.second.emplace_back(std::move(assertion)); };
        analyzedAssertions.try_emplace_and_visit(assertion->containingSymbol, updater, updater);
    }
}

AnalysisManager::WorkerState& AnalysisManager::getState() {
#if defined(SLANG_USE_THREADS)
    if (threadPool)
        return workerStates[BS::this_thread::get_index().value_or(workerStates.size() - 1)];
#endif
    return workerStates[0];
}

void AnalysisManager::wait() {
    if (threadPool) {
        threadPool->wait();
        if (pendingException)
            std::rethrow_exception(pendingException);
    }
}

const TimingControl* AnalysisManager::NonProceduralExprVisitor::getDefaultClocking() const {
    if (isDisableCondition)
        return nullptr;

    auto scope = containingSymbol.getParentScope();
    SLANG_ASSERT(scope);

    if (auto defClk = scope->getCompilation().getDefaultClocking(*scope))
        return &defClk->as<ClockingBlockSymbol>().getEvent();

    return nullptr;
}

void AnalysisManager::NonProceduralExprVisitor::visitCall(const CallExpression& expr) {
    auto& state = manager.getState();
    if (ClockInference::isSampledValueFuncCall(expr)) {
        // If we don't have a default clocking active in this scope then
        // we should check the call to be sure it has an explicit clock provided.
        // Calls in the clocking event of an assertion must always be explicitly
        // clocked [16.9.3].
        if (isAssertionClock || getDefaultClocking() == nullptr)
            ClockInference::checkSampledValueFuncs(state.context, containingSymbol, expr);
    }

    SmallVector<const ValueDriver*, 2> drivers;
    manager.getFunctionValUses(
        expr, containingSymbol,
        [&](const SubroutineSymbol& sub) { return manager.visitedNonProcCalls.insert(&sub); },
        drivers, nullptr);

    if (!drivers.empty())
        manager.driverTracker.add(state.context, state.driverAlloc, drivers);
}

void AnalysisManager::NonProceduralExprVisitor::visitBinary(const BinaryExpression& expr) {
    TautologicalCompare::check(manager.getState().context, containingSymbol, expr);
}

} // namespace slang::analysis
