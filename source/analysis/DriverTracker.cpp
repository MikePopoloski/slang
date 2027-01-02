//------------------------------------------------------------------------------
// DriverTracker.cpp
// Centralized tracking of assigned / driven symbols
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/analysis/DriverTracker.h"

#include <numeric>

#include "slang/analysis/AnalysisManager.h"
#include "slang/analysis/AnalyzedProcedure.h"
#include "slang/analysis/ValueDriver.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/ValuePath.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/text/SourceManager.h"

namespace slang::analysis {

using namespace ast;

void DriverTracker::add(AnalysisContext& context, DriverAlloc& driverAlloc,
                        const AnalyzedProcedure& procedure) {
    add(context, driverAlloc, procedure.getDrivers());
}

void DriverTracker::add(AnalysisContext& context, DriverAlloc& driverAlloc,
                        const PortConnection& connection, const Symbol& containingSymbol) {
    auto& port = connection.port;
    auto expr = connection.getExpression();
    if (!expr || expr->bad() || port.kind == SymbolKind::InterfacePort)
        return;

    ArgumentDirection direction;
    if (port.kind == SymbolKind::Port) {
        direction = port.as<PortSymbol>().direction;
        checkNetCollapsing(context, connection);
    }
    else {
        direction = port.as<MultiPortSymbol>().direction;
    }

    // Input and ref ports are not drivers.
    if (direction == ArgumentDirection::In || direction == ArgumentDirection::Ref)
        return;

    bitmask<DriverFlags> flags;
    if (direction == ArgumentDirection::Out)
        flags = DriverFlags::OutputPort;

    if (expr->kind == ExpressionKind::Assignment)
        expr = &expr->as<AssignmentExpression>().left();

    addDrivers(context, driverAlloc, *expr, DriverKind::Continuous, flags, containingSymbol);
}

void DriverTracker::add(AnalysisContext& context, DriverAlloc& driverAlloc,
                        const PortSymbol& symbol) {
    // This method adds a driver *from* the port to the *internal*
    // symbol (or expression) that it connects to.
    auto flags = DriverFlags::None;
    auto kind = DriverKind::Continuous;
    auto dir = symbol.direction;
    if (dir == ArgumentDirection::Ref)
        return;

    if (dir == ArgumentDirection::In) {
        flags = DriverFlags::InputPort;
    }
    else if (dir == ArgumentDirection::Out) {
        if (!symbol.getInitializer())
            return;

        flags = DriverFlags::Initializer;
        kind = DriverKind::Procedural;
    }

    auto scope = symbol.getParentScope();
    SLANG_ASSERT(scope);

    if (auto expr = symbol.getInternalExpr()) {
        addDrivers(context, driverAlloc, *expr, kind, flags, scope->asSymbol());
    }
    else if (auto is = symbol.internalSymbol) {
        auto nve = context.alloc.emplace<NamedValueExpression>(
            is->as<ValueSymbol>(), SourceRange{is->location, is->location + is->name.length()});
        addDrivers(context, driverAlloc, *nve, kind, flags, scope->asSymbol());
    }
}

void DriverTracker::add(AnalysisContext& context, DriverAlloc& driverAlloc,
                        const ClockVarSymbol& symbol) {
    // Input clock vars don't have drivers.
    if (symbol.direction == ArgumentDirection::In)
        return;

    auto scope = symbol.getParentScope();
    SLANG_ASSERT(scope);

    if (auto expr = symbol.getInitializer()) {
        addDrivers(context, driverAlloc, *expr, DriverKind::Continuous, DriverFlags::ClockVar,
                   scope->asSymbol());
    }
}

void DriverTracker::add(AnalysisContext& context, DriverAlloc& driverAlloc, const Expression& expr,
                        const Symbol& containingSymbol) {
    addDrivers(context, driverAlloc, expr, DriverKind::Continuous, DriverFlags::None,
               containingSymbol);
}

void DriverTracker::add(AnalysisContext& context, DriverAlloc& driverAlloc,
                        std::span<const ValueDriver* const> drivers) {
    SmallVector<HierPortDriver> hierPortDrivers;
    for (auto driver : drivers) {
        auto updateFunc = [&](auto& elem) {
            addDriver(context, driverAlloc, elem.second, *driver, hierPortDrivers);
        };
        symbolDrivers.try_emplace_and_visit(&driver->getSymbol(), updateFunc, updateFunc);
    }

    for (auto& hpd : hierPortDrivers)
        noteHierPortDriver(context, driverAlloc, hpd);
}

void DriverTracker::noteNonCanonicalInstance(AnalysisContext& context, DriverAlloc& driverAlloc,
                                             const InstanceSymbol& instance) {
    auto canonical = instance.getCanonicalBody();
    SLANG_ASSERT(canonical);

    std::vector<HierPortDriver> hierPortDrivers;
    auto updater = [&](auto& item) {
        auto& state = item.second;
        state.nonCanonicalInstances.push_back(&instance);

        // Copy these out so we can act on them outside of the concurrent visitor.
        // Before finalizing, applyInstanceSideEffects handles these.
        if (finalizing)
            hierPortDrivers = state.hierPortDrivers;
    };
    instanceMap.try_emplace_and_visit(canonical, updater, updater);

    PendingSideEffects pending;
    for (auto& hierPortDriver : hierPortDrivers)
        applyInstanceSideEffect(context, driverAlloc, hierPortDriver, instance, pending);
    applyPendingSideEffects(context, driverAlloc, pending, nullptr);
}

void DriverTracker::finalize(AnalysisContext& context, DriverAlloc& driverAlloc,
                             const SourceManager* sourceManager) {
    // Apply side effects first: some are indirect drivers that get propagated
    // next, and conflicts can only be reported once all drivers are known. If
    // the manager analyzes another compilation later, its side effects are
    // applied immediately since we're already finalizing.
    if (!finalizing) {
        finalizing = true;
        applyInstanceSideEffects(context, driverAlloc, sourceManager);
    }
    propagateIndirectDrivers(context, driverAlloc);
    reportConflicts(context, driverAlloc, sourceManager);
}

// Whether the symbol is a net or static variable declared outside of any instance,
// for example in a package or compilation unit. Every instance that names one of
// these refers to the same symbol.
static bool isGlobalValue(const ValueSymbol& symbol) {
    if (symbol.kind != SymbolKind::Net &&
        (!VariableSymbol::isKind(symbol.kind) ||
         symbol.as<VariableSymbol>().lifetime != VariableLifetime::Static)) {
        return false;
    }

    auto scope = symbol.getParentScope();
    return scope && !scope->getContainingInstanceOrChecker();
}

void DriverTracker::propagateIndirectDrivers(AnalysisContext& context, DriverAlloc& driverAlloc) {
    while (true) {
        concurrent_map<const ValueSymbol*, std::vector<const ValueDriver*>> localCopy;
        std::swap(indirectDrivers, localCopy);
        if (localCopy.empty())
            break;

        // Note: the per-symbol work is done in a separate function rather than
        // inline in this visitor to avoid an MSVC internal compiler error.
        localCopy.cvisit_all([&](const auto& item) {
            propagateIndirectDriversFor(context, driverAlloc, *item.first, item.second);
        });
    }
}

void DriverTracker::propagateIndirectDriversFor(AnalysisContext& context, DriverAlloc& driverAlloc,
                                                const ValueSymbol& symbol,
                                                std::span<const ValueDriver* const> drivers) {
    SmallVector<HierPortDriver> hierPortDrivers;
    SmallVector<const ValueDriver*> globalDrivers;
    for (auto original : drivers) {
        EvalContext evalCtx(*original->containingSymbol);
        original->path.expandIndirectRefs(context.alloc, evalCtx, [&](const ValuePath& path) {
            if (!path.lsp)
                return;

            // If the LSP maps to the same symbol as the original driver,
            // skip it to avoid infinite recursion. This can happen only if
            // this is a ref port and `expandIndirectLSPs` determined that
            // the driver doesn't actually apply to the port due to a
            // non-overlapping internal connection expression.
            auto sym = path.rootSymbol();
            if (sym == &symbol) {
                SLANG_ASSERT(sym->isConnectedToRefPort());
                return;
            }

            auto ogRange = original->getSourceRange();
            auto newDriver = ValueDriver::create(context.alloc, original->kind, path,
                                                 *original->containingSymbol,
                                                 original->flags | DriverFlags::ViaIndirectPort,
                                                 &ogRange);

            auto updateFunc = [&](auto& elem) {
                addDriver(context, driverAlloc, elem.second, *newDriver, hierPortDrivers);
            };
            symbolDrivers.try_emplace_and_visit(sym, updateFunc, updateFunc);
            if (isGlobalValue(*sym))
                globalDrivers.push_back(newDriver);
        });
    }

    for (auto& hpd : hierPortDrivers)
        noteHierPortDriver(context, driverAlloc, hpd);

    // The global is only named in the connection to the ref port. Other instances of
    // the body that has the port can be connected to something else, so start from the
    // body that contains the connection.
    if (!globalDrivers.empty()) {
        auto scope = symbol.getParentScope();
        SLANG_ASSERT(scope);

        auto portBody = scope->getContainingInstance();
        SLANG_ASSERT(portBody && portBody->parentInstance);
        for (auto driver : globalDrivers)
            noteGlobalDriver(context, driverAlloc, *driver, *portBody->parentInstance);
    }
}

void DriverTracker::addDrivers(AnalysisContext& context, DriverAlloc& driverAlloc,
                               const Expression& expr, DriverKind driverKind,
                               bitmask<DriverFlags> driverFlags, const Symbol& containingSymbol) {
    EvalContext evalCtx(containingSymbol);
    SmallVector<HierPortDriver> hierPortDrivers;

    ValuePath::visitPaths(
        expr, evalCtx,
        [&](const ValuePath& path) {
            if (!path.lsp)
                return;

            auto driver = ValueDriver::create(context.alloc, driverKind, path, containingSymbol,
                                              driverFlags);

            auto updateFunc = [&](auto& elem) {
                addDriver(context, driverAlloc, elem.second, *driver, hierPortDrivers);
            };
            symbolDrivers.try_emplace_and_visit(path.rootSymbol(), updateFunc, updateFunc);
        },
        /* skipSelectors */ true);

    for (auto& hpd : hierPortDrivers)
        noteHierPortDriver(context, driverAlloc, hpd);
}

std::vector<const ValueDriver*> DriverTracker::getDrivers(const ValueSymbol& symbol) const {
    std::vector<const ValueDriver*> drivers;
    symbolDrivers.cvisit(&symbol, [&drivers](auto& item) {
        auto& sd = item.second;
        for (auto it = sd.map.begin(); it != sd.map.end(); ++it)
            drivers.push_back(*it);
        drivers.insert(drivers.end(), sd.redundant.begin(), sd.redundant.end());
    });
    return drivers;
}

std::optional<InstanceDriverState> DriverTracker::getInstanceState(
    const InstanceBodySymbol& symbol) const {

    std::optional<InstanceDriverState> state;
    instanceMap.cvisit(&symbol, [&state](auto& item) { state = item.second; });
    return state;
}

// Overlapping drivers are checked for static variables (automatic variables
// can't be driven continuously), uwire nets, and user-defined nettypes with
// no resolution function.
static bool needsOverlapCheck(const ValueSymbol& symbol) {
    if (symbol.kind == SymbolKind::Net) {
        auto& netType = symbol.as<NetSymbol>().netType;
        return netType.netKind == NetType::UWire || (netType.netKind == NetType::UserDefined &&
                                                     netType.getResolutionFunction() == nullptr);
    }
    return VariableSymbol::isKind(symbol.kind) &&
           symbol.as<VariableSymbol>().lifetime == VariableLifetime::Static;
}

static bool handleOverlap(AnalysisContext& context, const ValueSymbol& symbol,
                          const ValueDriver* first, const ValueDriver* second, bool isNet,
                          bool isUWire, bool isSingleDriverUDNT, const NetType* netType) {
    // The default handling case for mixed vs multiple assignments is below.
    // First check for more specialized cases here:
    // 1. If this is a non-uwire net for an input or output port
    // 2. If this is a variable for an input port
    const bool isUnidirectionNetPort = isNet && (first->isUnidirectionalPort() ||
                                                 second->isUnidirectionalPort());

    if ((isUnidirectionNetPort && !isUWire && !isSingleDriverUDNT) ||
        (!isNet && (first->isInputPort() || second->isInputPort()))) {
        auto code = diag::InputPortAssign;
        if (isNet) {
            if (first->flags.has(DriverFlags::InputPort) ||
                second->flags.has(DriverFlags::InputPort)) {
                code = diag::InputPortCoercion;
            }
            else {
                code = diag::OutputPortCoercion;
            }
        }

        // This is a little messy; basically we want to report the correct
        // range for the port vs the assignment. We only want to do this
        // for input ports though, as output ports show up at the instantiation
        // site and we'd rather that be considered the "port declaration".
        if (second->isInputPort() || first->flags.has(DriverFlags::OutputPort))
            std::swap(first, second);

        auto& diag = context.addDiag(symbol, code, second->getSourceRange());
        diag << symbol.name;

        auto note = code == diag::OutputPortCoercion ? diag::NoteDrivenHere
                                                     : diag::NoteDeclarationHere;
        diag.addNote(note, first->getSourceRange());

        // For variable ports this is an error, for nets it's a warning.
        return isNet;
    }

    if (first->isClockVar() || second->isClockVar()) {
        // Both drivers being clockvars is allowed.
        if (first->isClockVar() && second->isClockVar())
            return true;

        // Procedural drivers are allowed to clockvars.
        if (first->kind == DriverKind::Procedural || second->kind == DriverKind::Procedural)
            return true;

        // Otherwise we have an error.
        if (second->isClockVar())
            std::swap(first, second);

        auto& diag = context.addDiag(symbol, diag::ClockVarTargetAssign, second->getSourceRange());
        diag << symbol.name;
        diag.addNote(diag::NoteReferencedHere, first->getSourceRange());
        return false;
    }

    const bool bothProcedural = first->kind == DriverKind::Procedural &&
                                second->kind == DriverKind::Procedural;

    DiagCode code;
    if (bothProcedural)
        code = diag::MultipleAlwaysAssigns;
    else if (isUWire)
        code = diag::MultipleUWireDrivers;
    else if (isSingleDriverUDNT)
        code = diag::MultipleUDNTDrivers;
    else if (second->kind == DriverKind::Continuous && first->kind == DriverKind::Continuous)
        code = diag::MultipleContAssigns;
    else
        code = diag::MixedVarAssigns;

    // If we're reporting a message about single driver procedures, make sure
    // the "primary" location is inside a single driver procedure.
    if (bothProcedural && !second->isInSingleDriverProcedure())
        std::swap(first, second);

    auto secondRange = second->getSourceRange();
    auto& diag = context.addDiag(symbol, code, secondRange);

    EvalContext evalCtx(symbol);
    diag << second->path.toString(evalCtx);

    if (bothProcedural) {
        auto pbk = static_cast<ProceduralBlockKind>(second->source);
        diag << SemanticFacts::getProcedureKindStr(pbk);
    }
    else if (isSingleDriverUDNT) {
        SLANG_ASSERT(netType);
        diag << netType->name;
    }

    SourceLocation overrideLoc;
    auto addOriginalNote = [&](const ValueDriver& driver) {
        auto startLoc = driver.path.lsp->sourceRange.start();
        if (driver.flags.has(DriverFlags::HasOverrideRange) && startLoc != overrideLoc) {
            auto code = driver.flags.has(DriverFlags::ViaIndirectPort) ? diag::NotePortConnHere
                                                                       : diag::NoteOriginalAssign;
            diag.addNote(code, driver.path.lsp->sourceRange);
            overrideLoc = startLoc;
        }
    };
    addOriginalNote(*second);

    // If the two locations are the same, the symbol is driven by
    // the same source location but two different parts of the hierarchy.
    // In those cases we want a different note about what's going on.
    auto firstRange = first->getSourceRange();
    if (firstRange.start() != secondRange.start()) {
        diag.addNote(diag::NoteAssignedHere, firstRange);
    }
    else {
        auto& note = diag.addNote(diag::NoteFromHere2, SourceLocation::NoLocation);
        note << second->containingSymbol->getHierarchicalPath();
        note << first->containingSymbol->getHierarchicalPath();
    }

    addOriginalNote(*first);

    return false;
}

void DriverTracker::SymbolDrivers::insert(const ValueDriver& driver, DriverAlloc& alloc,
                                          bool isRedundant) {
    if (isRedundant)
        redundant.push_back(&driver);
    else
        map.insert(driver.getBounds(), &driver, alloc);
}

bool DriverTracker::checkOverlaps(AnalysisContext& context, const ValueSymbol& symbol,
                                  const SymbolDrivers& drivers, const ValueDriver& driver,
                                  bool report, bool& isRedundant) {
    const bool isNet = symbol.kind == SymbolKind::Net;
    bool isUWire = false;
    bool isSingleDriverUDNT = false;
    const NetType* netType = nullptr;

    if (isNet) {
        netType = &symbol.as<NetSymbol>().netType;
        isUWire = netType->netKind == NetType::UWire;
        isSingleDriverUDNT = netType->netKind == NetType::UserDefined &&
                             netType->getResolutionFunction() == nullptr;
    }

    const bool checkOverlap = needsOverlapCheck(symbol);

    const bool allowDupInitialDrivers = context.manager->hasFlag(
        AnalysisFlags::AllowDupInitialDrivers);
    const bool allowMultiDrivenDynamicallySizedArrays = context.manager->hasFlag(
        AnalysisFlags::AllowMultiDrivenDynamicallySizedArrays);

    auto shouldIgnore = [&](const ValueDriver& vd) {
        // We ignore drivers from subroutines and from initializers.
        // We also ignore initial blocks and drivers of dynamically sized
        // arrays if the user has set the corresponding flag.
        return vd.source == DriverSource::Subroutine || vd.flags.has(DriverFlags::Initializer) ||
               (vd.source == DriverSource::Initial && allowDupInitialDrivers) ||
               (allowMultiDrivenDynamicallySizedArrays &&
                vd.path.lsp->type->isDynamicallySizedArray());
    };

    // Two drivers are equivalent if they match on everything the checks below
    // and handleOverlap look at, ignoring containing symbol and range.
    const bool driverIgnored = shouldIgnore(driver);
    auto sameClass = [&](const ValueDriver& other) {
        return other.kind == driver.kind && other.source == driver.source &&
               other.flags == driver.flags && shouldIgnore(other) == driverIgnored;
    };

    // The new driver is redundant if its range is covered by an equivalent
    // driver with the same containing symbol, or by two equivalent drivers with
    // different containing symbols. Anything that later conflicts with it also
    // conflicts with one of those, so it can stay out of the map. Port drivers
    // are the exception: handleOverlap reports a coercion warning for each
    // driver a port driver overlaps, so port drivers are never redundant and
    // are also checked against the redundant drivers.
    const auto bounds = driver.getBounds();
    const Symbol* coveringSym = nullptr;
    const bool canBeRedundant = !driver.isUnidirectionalPort();
    isRedundant = false;

    bool foundProblem = false;
    bool keepReporting = report;
    auto check = [&](const ValueDriver* curr) {
        // Check whether this pair of drivers overlapping constitutes a problem.
        // The conditions for reporting a problem are:
        // - If this is for a mix of input/output and inout ports, always report.
        // - Don't report for "Other" drivers (procedural force / release, etc)
        // - Otherwise, if is this a static var or uwire net:
        //      - Report if a mix of continuous and procedural assignments
        //      - Report if multiple continuous assignments
        bool isProblem = false;
        if (curr->isUnidirectionalPort() != driver.isUnidirectionalPort()) {
            isProblem = true;
        }
        else if (checkOverlap) {
            if (driver.kind == DriverKind::Continuous || curr->kind == DriverKind::Continuous) {
                isProblem = true;
            }
            else if (curr->containingSymbol != driver.containingSymbol && !shouldIgnore(*curr) &&
                     !driverIgnored &&
                     (curr->isInSingleDriverProcedure() || driver.isInSingleDriverProcedure())) {
                isProblem = true;
            }
        }

        if (isProblem) {
            foundProblem = true;
            if (keepReporting) {
                keepReporting = handleOverlap(context, symbol, curr, &driver, isNet, isUWire,
                                              isSingleDriverUDNT, netType);
            }
        }
    };

    auto& driverMap = drivers.map;
    auto end = driverMap.end();
    for (auto it = driverMap.find(bounds); it != end; ++it) {
        auto curr = *it;
        auto currBounds = it.bounds();
        if (canBeRedundant && !isRedundant && currBounds.first <= bounds.first &&
            currBounds.second >= bounds.second && sameClass(*curr)) {
            if (curr->containingSymbol == driver.containingSymbol ||
                (coveringSym && coveringSym != curr->containingSymbol)) {
                isRedundant = true;
            }
            else {
                coveringSym = curr->containingSymbol;
            }
        }

        // Nothing left to report; keep going only to see if it's redundant.
        if (foundProblem && !keepReporting) {
            if (isRedundant || !canBeRedundant)
                break;
            continue;
        }

        check(curr);
    }

    if (keepReporting && isNet && driver.isUnidirectionalPort()) {
        for (auto curr : drivers.redundant) {
            if (!keepReporting)
                break;

            auto [lo, hi] = curr->getBounds();
            if (lo <= bounds.second && bounds.first <= hi)
                check(curr);
        }
    }

    return foundProblem;
}

namespace {

// Sort key for ordering drivers deterministically by source location
// and hierarchy, regardless of the order they were found in.
struct DriverSortKey {
    bool indirect;
    uint64_t bufferKey;
    uint32_t offset;
    std::pair<uint64_t, uint64_t> bounds;
    DriverKind kind;
    uint32_t flags;
    std::string path;
    const ValueDriver* driver;

    static DriverSortKey from(const ValueDriver& driver, const SourceManager* sourceManager) {
        auto loc = driver.getSourceRange().start();
        uint64_t bufferKey = 0;
        if (sourceManager) {
            loc = sourceManager->getFullyExpandedLoc(loc);
            bufferKey = sourceManager->getSortKey(loc.buffer());
        }

        return {driver.flags.has(DriverFlags::ViaIndirectPort),
                bufferKey,
                uint32_t(loc.offset()),
                driver.getBounds(),
                driver.kind,
                uint32_t(driver.flags.bits()),
                driver.containingSymbol->getHierarchicalPath(),
                &driver};
    }

    auto tie() const { return std::tie(indirect, bufferKey, offset, bounds, kind, flags, path); }
};

} // namespace

void DriverTracker::reportConflicts(AnalysisContext& context, DriverAlloc& driverAlloc,
                                    const SourceManager* sourceManager) {
    // Report symbols in a deterministic order too (location, then hierarchy)
    // since a diagnostic names the first instance that reports it.
    std::vector<std::pair<std::tuple<uint64_t, size_t, std::string>, const ValueSymbol*>> symbols;
    conflictSymbols.visit_all([&](const ValueSymbol* symbol) {
        auto loc = symbol->location;
        uint64_t bufferKey = 0;
        if (sourceManager) {
            loc = sourceManager->getFullyExpandedLoc(loc);
            bufferKey = sourceManager->getSortKey(loc.buffer());
        }
        symbols.push_back({{bufferKey, loc.offset(), symbol->getHierarchicalPath()}, symbol});
    });
    conflictSymbols.clear();
    std::ranges::sort(symbols, [](auto& a, auto& b) { return a.first < b.first; });

    std::vector<DriverSortKey> keys;
    for (auto& [_, symbol] : symbols) {
        // Replay all of the drivers for this symbol in a deterministic order
        // (based on source location and hierarchy) so that the set of diagnostics
        // we report doesn't depend on the order in which they were originally added.
        // Drivers applied through ref ports and modports are added after all others
        // (see propagateIndirectDrivers) so we keep them last here as well.
        keys.clear();
        for (auto driver : getDrivers(*symbol))
            keys.push_back(DriverSortKey::from(*driver, sourceManager));
        std::ranges::sort(keys, [](auto& a, auto& b) { return a.tie() < b.tie(); });

        SymbolDrivers drivers;
        for (auto& key : keys) {
            bool isRedundant;
            checkOverlaps(context, *symbol, drivers, *key.driver, /* report */ true, isRedundant);
            drivers.insert(*key.driver, driverAlloc, isRedundant);
        }
        drivers.map.clear(driverAlloc);
    }
}

void DriverTracker::addDriver(AnalysisContext& context, DriverAlloc& driverAlloc,
                              SymbolDrivers& drivers, const ValueDriver& driver,
                              SmallVector<HierPortDriver>& hierPortDrivers) {
    auto& symbol = driver.getSymbol();
    auto& driverMap = drivers.map;
    auto scope = symbol.getParentScope();
    SLANG_ASSERT(scope);

    // If this driver is made via an interface port connection we want to
    // note that fact as it represents a side effect for the instance that
    // is not captured in the port connections.
    if (!driver.flags.has(DriverFlags::FromSideEffect)) {
        for (auto& elem : driver.path) {
            if (elem.kind == ExpressionKind::HierarchicalValue) {
                auto& ref = elem.as<HierarchicalValueExpression>().ref;
                if (ref.isViaIfacePort())
                    hierPortDrivers.push_back({&driver, &ref});
            }
        }

        // The same goes for drivers of global symbols. The ones found by following a
        // ref port are handled in propagateIndirectDrivers.
        if (!driver.flags.has(DriverFlags::ViaIndirectPort) && isGlobalValue(symbol))
            hierPortDrivers.push_back({&driver, nullptr});
    }

    // Keep track of "indirect" drivers separately so we can revisit them at the end of analysis.
    auto indirectUpdater = [&](auto& item) { item.second.push_back(&driver); };
    if (symbol.kind == SymbolKind::ModportPort) {
        indirectDrivers.try_emplace_and_visit(&symbol, indirectUpdater, indirectUpdater);

        // We don't do overlap detection for modports but we will still track them for downstream
        // users to query later.
        drivers.insert(driver, driverAlloc);
        return;
    }

    if (symbol.isConnectedToRefPort()) {
        indirectDrivers.try_emplace_and_visit(&symbol, indirectUpdater, indirectUpdater);

        if (!driver.flags.has(DriverFlags::FromSideEffect)) {
            // Ref port drivers are side effects that need to be applied to
            // non-canonical instances.
            hierPortDrivers.push_back({&driver, nullptr});
        }

        // For ref ports we will continue on and do normal overlap checking,
        // since the ref port might not actually apply if it has an internal
        // connection expression that points somewhere else.
    }

    if (driverMap.empty()) {
        // The first time we add a driver, check whether there is also an
        // initializer expression that should count as a driver as well.
        auto addInitializer = [&](DriverKind driverKind) {
            auto& valExpr = *context.alloc.emplace<NamedValueExpression>(
                symbol, SourceRange{symbol.location, symbol.location + symbol.name.length()});

            EvalContext evalCtx(symbol);
            auto initDriver = ValueDriver::create(context.alloc, driverKind,
                                                  ValuePath(valExpr, evalCtx), scope->asSymbol(),
                                                  DriverFlags::Initializer);

            drivers.insert(*initDriver, driverAlloc);
        };

        switch (symbol.kind) {
            case SymbolKind::Net:
                if (symbol.getInitializer())
                    addInitializer(DriverKind::Continuous);
                break;
            case SymbolKind::Variable:
            case SymbolKind::ClassProperty:
            case SymbolKind::Field:
                if (symbol.getInitializer())
                    addInitializer(DriverKind::Procedural);
                break;
            default:
                break;
        }

        if (driverMap.empty()) {
            drivers.insert(driver, driverAlloc);
            return;
        }
    }

    // Only check for overlap here; the actual diagnostics are issued later by
    // reportConflicts, since the order in which drivers arrive depends on thread
    // scheduling and we want diagnostics to be deterministic.
    bool isRedundant;
    if (checkOverlaps(context, symbol, drivers, driver, /* report */ false, isRedundant))
        conflictSymbols.insert(&symbol);

    drivers.insert(driver, driverAlloc, isRedundant);
}

// Whether two drivers in the same canonical body give the same target, range
// and kind of driver in every other instance.
static bool sameSideEffect(const InstanceDriverState::HierPortDriver& a,
                           const InstanceDriverState::HierPortDriver& b) {
    auto& da = *a.driver;
    auto& db = *b.driver;
    if (da.getBounds() != db.getBounds() || da.kind != db.kind || da.source != db.source ||
        da.flags != db.flags || da.path.lsp->type != db.path.lsp->type) {
        return false;
    }

    if (!a.ref || !b.ref)
        return !a.ref && !b.ref && &da.getSymbol() == &db.getSymbol();

    auto pa = a.ref->path;
    auto pb = b.ref->path;
    return std::ranges::equal(pa, pb, [](auto& x, auto& y) {
        return x.symbol == y.symbol && x.selector == y.selector;
    });
}

// A hash consistent with sameSideEffect.
static size_t sideEffectHash(const InstanceDriverState::HierPortDriver& hpd) {
    auto& driver = *hpd.driver;
    auto [lo, hi] = driver.getBounds();
    size_t seed = 0;
    hash_combine(seed, lo, hi, driver.kind, driver.source, uint64_t(driver.flags.bits()),
                 driver.path.lsp->type);
    if (!hpd.ref) {
        hash_combine(seed, &driver.getSymbol());
        return seed;
    }

    for (auto& elem : hpd.ref->path) {
        hash_combine(seed, elem.symbol.get(), elem.selector.index());
        std::visit(
            [&](auto& sel) {
                using T = std::decay_t<decltype(sel)>;
                if constexpr (std::is_same_v<T, std::pair<int32_t, int32_t>>)
                    hash_combine(seed, sel.first, sel.second);
                else
                    hash_combine(seed, sel);
            },
            elem.selector);
    }
    return seed;
}

namespace {

// A set of drivers, deduplicated by side effect.
class SideEffectSet {
public:
    using HierPortDriver = InstanceDriverState::HierPortDriver;

    // Adds the driver, returning false if one with the same side effect is already present.
    bool add(const HierPortDriver& hpd) {
        auto& bucket = buckets[sideEffectHash(hpd)];
        if (std::ranges::any_of(bucket, [&](auto& other) { return sameSideEffect(other, hpd); }))
            return false;

        bucket.push_back(hpd);
        return true;
    }

private:
    flat_hash_map<size_t, SmallVector<HierPortDriver, 2>> buckets;
};

} // namespace

// Many drivers in a body can be identical except for source location, e.g.
// every cell in a netlist connecting to the same supply net through an
// interface port. In other instances they all drive the same bits with the
// same containing symbol, so only one matters for overlap checking, and
// copying them all would cost as much as not caching the body at all. This
// picks the first driver of each group not already in @a seen, in a
// deterministic order so diagnostics don't depend on thread scheduling or
// hashing. The exception is continuous drivers of a symbol checked for
// overlaps, which conflict with each other even within one instance, so all
// of those are picked.
static std::vector<InstanceDriverState::HierPortDriver> chooseSideEffects(
    std::span<const InstanceDriverState::HierPortDriver> candidates, SideEffectSet& seen,
    const SourceManager* sourceManager) {
    std::vector<DriverSortKey> keys;
    keys.reserve(candidates.size());
    for (auto& hpd : candidates)
        keys.push_back(DriverSortKey::from(*hpd.driver, sourceManager));

    std::vector<size_t> order(keys.size());
    std::iota(order.begin(), order.end(), size_t(0));
    std::ranges::stable_sort(order,
                             [&](size_t a, size_t b) { return keys[a].tie() < keys[b].tie(); });

    std::vector<InstanceDriverState::HierPortDriver> chosen;
    for (auto i : order) {
        auto& hpd = candidates[i];
        if ((hpd.driver->kind == DriverKind::Continuous &&
             needsOverlapCheck(hpd.driver->getSymbol())) ||
            seen.add(hpd)) {
            chosen.push_back(hpd);
        }
    }
    return chosen;
}

// Gets the body that owns the interface port a driver goes through.
static const InstanceBodySymbol& getPortBody(const InstanceDriverState::HierPortDriver& hpd) {
    SLANG_ASSERT(hpd.ref);
    auto scope = hpd.ref->path[0].symbol->getParentScope();
    SLANG_ASSERT(scope);
    return scope->asSymbol().as<InstanceBodySymbol>();
}

// Converts the selects at the start of a path from elements of an interface port
// array to elements of the array it's connected to. They're in the opposite order if
// the two arrays are declared in different directions.
static void translatePortSelects(const InterfacePortSymbol& port, const Symbol& connected,
                                 std::span<HierarchicalReference::Element> path) {
    auto dims = port.getDeclaredRange();
    if (!dims)
        return;

    auto elem = path.begin();
    auto symbol = &connected;
    for (auto& dim : *dims) {
        auto& array = symbol->as<InstanceArraySymbol>();
        const bool reversed = array.range.isDescending() != dim.isDescending();

        // There can be any number of range selects before the index, and each one
        // is relative to the range before it.
        auto last = int32_t(dim.width()) - 1;
        for (bool done = false; !done; elem++) {
            if (elem == path.end())
                return;

            if (auto index = std::get_if<int32_t>(&elem->selector)) {
                if (reversed)
                    *index = last - *index;
                done = true;
            }
            else if (auto range = std::get_if<std::pair<int32_t, int32_t>>(&elem->selector)) {
                if (reversed)
                    *range = {last - range->second, last - range->first};
                last = range->second - range->first;
            }
            else {
                return;
            }
        }
        symbol = array.elements[0];
    }
}

// If the interface port is connected through another interface port, adds
// the driver as seen from the body that owns that port.
static void addPortConnection(AnalysisContext& context,
                              const InstanceDriverState::HierPortDriver& hpd,
                              const InterfacePortSymbol& port,
                              DriverTracker::PendingSideEffects& pending) {
    auto [_, expr] = port.getConnectionAndExpr();
    if (expr && expr->kind == ExpressionKind::ArbitrarySymbol) {
        auto& ase = expr->as<ArbitrarySymbolExpression>();
        auto& connRef = ase.hierRef;
        if (connRef.isViaIfacePort()) {
            auto ref = *hpd.ref;
            SmallVector<HierarchicalReference::Element> path(ref.path);
            translatePortSelects(port, *ase.symbol, std::span(path).subspan(1));
            ref.path = path;

            auto next = hpd;
            next.ref = &connRef.join(context.alloc, ref);
            pending[&getPortBody(next)].push_back(next);
        }
    }
}

void DriverTracker::applyInstanceSideEffects(AnalysisContext& context, DriverAlloc& driverAlloc,
                                             const SourceManager* sourceManager) {
    std::vector<InstanceDriverState> states;
    instanceMap.visit_all([&](auto& item) {
        if (!item.second.hierPortDrivers.empty() && !item.second.nonCanonicalInstances.empty())
            states.push_back(item.second);
    });

    PendingSideEffects pending;
    for (auto& state : states) {
        SideEffectSet seen;
        auto chosen = chooseSideEffects(state.hierPortDrivers, seen, sourceManager);
        for (auto inst : state.nonCanonicalInstances) {
            for (auto& hpd : chosen)
                applyInstanceSideEffect(context, driverAlloc, hpd, *inst, pending);
        }
    }

    applyPendingSideEffects(context, driverAlloc, pending, sourceManager);
}

void DriverTracker::applyPendingSideEffects(AnalysisContext& context, DriverAlloc& driverAlloc,
                                            PendingSideEffects& pending,
                                            const SourceManager* sourceManager) {
    // If an instance's port is connected through an interface port of its
    // parent body, its drivers must be registered with that body too, since
    // other instances that share the body have no copy of this instance. This
    // can repeat up through several levels. Each round collects all drivers
    // for a body before choosing among them, so the result doesn't depend on
    // the order they were found in.
    while (!pending.empty()) {
        PendingSideEffects current;
        std::swap(current, pending);
        for (auto& [body, candidates] : current) {
            std::vector<HierPortDriver> chosen;
            std::vector<const InstanceSymbol*> instances;
            auto updater = [&](auto& item) {
                // Before finalizing, arrival order depends on thread scheduling,
                // so register them all and let applyInstanceSideEffects choose.
                auto& state = item.second;
                if (!finalizing) {
                    chosen = candidates;
                }
                else {
                    SideEffectSet seen;
                    for (auto& hpd : state.hierPortDrivers)
                        seen.add(hpd);

                    chosen = chooseSideEffects(candidates, seen, sourceManager);
                    instances = state.nonCanonicalInstances;
                }
                state.hierPortDrivers.insert(state.hierPortDrivers.end(), chosen.begin(),
                                             chosen.end());
            };
            instanceMap.try_emplace_and_visit(body, updater, updater);

            for (auto& hpd : chosen) {
                for (auto inst : instances)
                    applyInstanceSideEffect(context, driverAlloc, hpd, *inst, pending);

                // The body's own port may also be connected through an
                // interface port of its canonical instance's parent body.
                addPortConnection(context, hpd, hpd.ref->path[0].symbol->as<InterfacePortSymbol>(),
                                  pending);
            }
        }
    }
}

void DriverTracker::addToInstance(AnalysisContext& context, DriverAlloc& driverAlloc,
                                  const HierPortDriver& hierPortDriver,
                                  const InstanceBodySymbol& body) {
    std::vector<const InstanceSymbol*> nonCanonicalInstances;
    auto updater = [&](auto& item) {
        auto& state = item.second;
        state.hierPortDrivers.push_back(hierPortDriver);

        // Copy these out so we can act on them outside of the concurrent visitor.
        // Before finalizing, applyInstanceSideEffects handles these.
        if (finalizing)
            nonCanonicalInstances = state.nonCanonicalInstances;
    };
    instanceMap.try_emplace_and_visit(&body, updater, updater);

    PendingSideEffects pending;
    for (auto inst : nonCanonicalInstances)
        applyInstanceSideEffect(context, driverAlloc, hierPortDriver, *inst, pending);
    applyPendingSideEffects(context, driverAlloc, pending, nullptr);
}

void DriverTracker::noteGlobalDriver(AnalysisContext& context, DriverAlloc& driverAlloc,
                                     const ValueDriver& driver, const Symbol& startSymbol) {
    // Every instance of a body that contains the driver adds another one, no matter
    // how deeply it's nested, so register it with all of the bodies above it too.
    auto curr = &startSymbol;
    while (true) {
        if (curr->kind == SymbolKind::InstanceBody)
            addToInstance(context, driverAlloc, {&driver, nullptr}, curr->as<InstanceBodySymbol>());

        auto scope = curr->getHierarchicalParent();
        if (!scope)
            break;
        curr = &scope->asSymbol();
    }
}

void DriverTracker::noteHierPortDriver(AnalysisContext& context, DriverAlloc& driverAlloc,
                                       const HierPortDriver& hierPortDriver) {
    auto& driver = *hierPortDriver.driver;
    if (hierPortDriver.ref) {
        auto& ref = *hierPortDriver.ref;
        SLANG_ASSERT(ref.isViaIfacePort());
        SLANG_ASSERT(ref.target);
        SLANG_ASSERT(ref.expr);

        auto& port = ref.path[0].symbol->as<InterfacePortSymbol>();
        addToInstance(context, driverAlloc, hierPortDriver, getPortBody(hierPortDriver));

        // If this driver's target is through another interface port we should
        // recursively follow it to the parent connection.
        PendingSideEffects next;
        addPortConnection(context, hierPortDriver, port, next);
        for (auto& [_, hpds] : next) {
            for (auto& hpd : hpds)
                noteHierPortDriver(context, driverAlloc, hpd);
        }
    }
    else if (isGlobalValue(driver.getSymbol())) {
        noteGlobalDriver(context, driverAlloc, driver, *driver.containingSymbol);
    }
    else {
        // Must be a ref port target. Note that we don't have to go recursively up
        // the hierarchy here because we register these as "indirect drivers" which
        // will be applied recursively at the end of analysis.
        auto scope = driver.getSymbol().getParentScope();
        SLANG_ASSERT(scope);

        addToInstance(context, driverAlloc, hierPortDriver,
                      scope->asSymbol().as<InstanceBodySymbol>());
    }
}

static const Symbol* retargetIfacePort(const HierarchicalReference& ref,
                                       const InstanceSymbol& base) {
    // This function retargets a hierarchical reference that begins with
    // an interface port access to a different instance that has the same port,
    // i.e. performing the same lookup for a different but identical instance.
    if (!ref.isViaIfacePort() || !ref.target)
        return nullptr;

    // Should always find the port here unless some other error occurred.
    auto& path = ref.path;
    auto port = base.body.findPort(path[0].symbol->name);
    if (!port)
        return nullptr;

    const Symbol* symbol = port;
    const ModportSymbol* modport = nullptr;
    std::optional<std::span<const Symbol* const>> instanceArrayElems;

    // Walk the path to find the target symbol.
    for (size_t i = 1; i < path.size(); i++) {
        while (symbol && symbol->kind == SymbolKind::InterfacePort)
            std::tie(symbol, modport) = symbol->as<InterfacePortSymbol>().getConnection();

        if (!symbol)
            return nullptr;

        // instanceArrayElems is valid when the prior entry in the path
        // did a range select of an interface instance array. We don't
        // have a way to represent that range as a symbol, so we track this
        // as a separate optional span of selected instances.
        if (!instanceArrayElems) {
            if (symbol->kind == SymbolKind::Instance) {
                auto& body = symbol->as<InstanceSymbol>().body;
                symbol = &body;

                // We should never see a module instance on this path
                // unless there is an error, because modules can't be
                // instantiated in interfaces,
                if (body.getDefinition().definitionKind == DefinitionKind::Module)
                    return nullptr;

                // See lookupDownward in Lookup.cpp for the logic here.
                if (modport) {
                    symbol = body.find(modport->name);
                    modport = nullptr;
                    SLANG_ASSERT(symbol);
                }
            }
            else if (symbol->kind == SymbolKind::InstanceArray) {
                instanceArrayElems = symbol->as<InstanceArraySymbol>().elements;
            }
            else if (!symbol->isScope()) {
                return nullptr;
            }
        }

        auto& elem = path[i];
        if (auto index = std::get_if<int32_t>(&elem.selector)) {
            // We're doing an element select here.
            if (instanceArrayElems) {
                // Prior entry was a range select, so select further within it.
                if (*index < 0 || size_t(*index) >= instanceArrayElems->size())
                    return nullptr;

                symbol = (*instanceArrayElems)[size_t(*index)];
            }
            else if (symbol->kind == SymbolKind::GenerateBlockArray) {
                auto& arr = symbol->as<GenerateBlockArraySymbol>();
                if (!arr.valid || *index < 0 || size_t(*index) >= arr.entries.size())
                    return nullptr;

                symbol = arr.entries[size_t(*index)];
            }
            else {
                return nullptr;
            }
        }
        else if (auto range = std::get_if<std::pair<int32_t, int32_t>>(&elem.selector)) {
            // We're doing a range select here.
            if (!instanceArrayElems)
                return nullptr;

            auto size = instanceArrayElems->size();
            if (range->first < 0 || size_t(range->second) >= size)
                return nullptr;

            if (size_t(range->first) >= size || size_t(range->second) >= size)
                return nullptr;

            // We `continue` here so that we don't reset the instanceArrayElems.
            instanceArrayElems = instanceArrayElems->subspan(
                size_t(range->first), size_t(range->second - range->first) + 1);
            continue;
        }
        else {
            auto name = std::get<std::string_view>(elem.selector);
            auto next = symbol->as<Scope>().find(name);
            if (!next && symbol->kind == SymbolKind::Modport) {
                // See lookupDownward in Lookup.cpp for the logic here.
                next = symbol->getParentScope()->find(name);
                if (!next || SemanticFacts::isAllowedInModport(next->kind) ||
                    next->kind == SymbolKind::Modport) {
                    return nullptr;
                }
            }
            symbol = next;
        }

        // Otherwise we're done with the range select if we had one.
        instanceArrayElems.reset();
    }

    return symbol;
}

void DriverTracker::applyInstanceSideEffect(AnalysisContext& context, DriverAlloc& driverAlloc,
                                            const HierPortDriver& hierPortDriver,
                                            const InstanceSymbol& instance,
                                            PendingSideEffects& pending) {
    auto newDriver = [&](const ValueSymbol& newTarget) {
        EvalContext evalCtx(instance);
        auto driver = ValueDriver::create(context.alloc, evalCtx, *hierPortDriver.driver,
                                          newTarget);
        driver->containingSymbol = &instance;
        driver->flags |= DriverFlags::FromSideEffect;
        return driver;
    };

    if (hierPortDriver.ref) {
        auto& ref = *hierPortDriver.ref;
        if (auto target = retargetIfacePort(ref, instance)) {
            auto& valueSym = target->as<ValueSymbol>();
            auto driver = newDriver(valueSym);
            auto updateFunc = [&](auto& elem) {
                SmallVector<HierPortDriver> unused;
                addDriver(context, driverAlloc, elem.second, *driver, unused);
            };
            symbolDrivers.try_emplace_and_visit(&valueSym, updateFunc, updateFunc);
        }

        // If the instance's port is connected through an interface port of its
        // parent body, the driver continues up to that body (see
        // applyPendingSideEffects).
        if (auto port = instance.body.findPort(ref.path[0].symbol->name);
            port && port->kind == SymbolKind::InterfacePort) {
            addPortConnection(context, hierPortDriver, port->as<InterfacePortSymbol>(), pending);
        }
    }
    else if (auto& target = hierPortDriver.driver->getSymbol(); isGlobalValue(target)) {
        // The target is the same for every instance, so just add another driver. We
        // don't need to register it with the bodies above this instance; there are
        // already two drivers at this point, which is enough to find any conflicts.
        auto& original = *hierPortDriver.driver;
        auto driver = ValueDriver::create(context.alloc, original.kind, original.path, instance,
                                          original.flags | DriverFlags::FromSideEffect,
                                          original.getOverrideRange());
        driver->source = original.source;

        auto updateFunc = [&](auto& elem) {
            SmallVector<HierPortDriver> unused;
            addDriver(context, driverAlloc, elem.second, *driver, unused);
        };
        symbolDrivers.try_emplace_and_visit(&target, updateFunc, updateFunc);
    }
    else {
        // Not an interface port, so must be a ref port. Find ourselves in the new
        // instance body and assign an indirect driver, which we'll propagate later.
        auto& oldTarget = hierPortDriver.driver->getSymbol();
        if (auto newTarget = instance.body.find(oldTarget.name)) {
            auto& valueSym = newTarget->as<ValueSymbol>();
            auto driver = newDriver(valueSym);
            auto updater = [&](auto& item) { item.second.push_back(driver); };
            indirectDrivers.try_emplace_and_visit(&valueSym, updater, updater);
        }
    }
}

static const Symbol* findAnyVars(const Expression& expr) {
    if (auto sym = expr.getSymbolReference(); sym && sym->kind != SymbolKind::Net)
        return sym;

    if (expr.kind == ExpressionKind::Concatenation) {
        for (auto op : expr.as<ConcatenationExpression>().operands()) {
            if (auto sym = findAnyVars(*op))
                return sym;
        }
    }

    return nullptr;
}

void DriverTracker::checkNetCollapsing(AnalysisContext& context, const PortConnection& conn) {
    auto expr = conn.getExpression();
    SLANG_ASSERT(expr && !expr->bad() && conn.port.kind == SymbolKind::Port);

    // If there are nets on either side of the connection we may need
    // to do dissimilar net type collapsing. All such checks happen
    // on bit ranges, as different bits may have different net types.
    SmallVector<PortSymbol::NetTypeRange, 4> internal;
    auto& port = conn.port.as<PortSymbol>();
    port.getNetTypes(internal);

    SmallVector<PortSymbol::NetTypeRange, 4> external;
    PortSymbol::getNetRanges(*expr, external);

    // There might not be any nets, in which case we should just leave.
    if (internal.empty() && external.empty())
        return;

    // Do additional checking on the expression for interconnect port connections.
    if (internal.size() == 1 && internal[0].netType->netKind == NetType::Interconnect) {
        if (auto sym = findAnyVars(*expr)) {
            context.addDiag(port, diag::InterconnectPortVar, expr->sourceRange) << sym->name;
            return;
        }
    }

    auto requireMatching = [&](const NetType& udnt) {
        // Types are more restricted; they must match instead of just being
        // assignment compatible. Also direction must be input or output.
        // We need to do this dance to get at the type of the connection prior
        // to it being converted to match the type of the port.
        auto exprType = expr->unwrapImplicitConversions().type.get();

        auto& type = port.getType();
        if (!type.isMatching(*exprType)) {
            // If this is from an interconnect connection, don't require matching types.
            auto isInterconnect = [](const Type& t) {
                auto curr = &t;
                while (curr->isArray())
                    curr = curr->getArrayElementType();

                return curr->isUntypedType();
            };

            if (isInterconnect(type) || isInterconnect(*exprType))
                return;

            auto& diag = context.addDiag(port, diag::MismatchedUserDefPortConn, expr->sourceRange);
            diag << udnt.name;
            diag << type;
            diag << *exprType;
        }
        else if (port.direction != ArgumentDirection::In &&
                 port.direction != ArgumentDirection::Out) {
            auto& diag = context.addDiag(port, diag::MismatchedUserDefPortDir, expr->sourceRange);
            diag << udnt.name;
        }
    };

    // If only one side has net types, check for user-defined nettypes,
    // which impose additional restrictions on the connection.
    if (internal.empty() || external.empty()) {
        const NetType* udnt = nullptr;
        auto checker = [&](auto& list) {
            for (auto& ntr : list) {
                if (!ntr.netType->isBuiltIn()) {
                    udnt = ntr.netType;
                    break;
                }
            }
        };

        checker(internal);
        checker(external);
        if (udnt)
            requireMatching(*udnt);

        return;
    }

    // Simple case is one net connected on each side.
    if (internal.size() == 1 && external.size() == 1) {
        auto& inNt = *internal[0].netType;
        auto& exNt = *external[0].netType;
        if (&inNt.getCanonicalNetType() == &exNt.getCanonicalNetType())
            return;

        if (!inNt.isBuiltIn() || !exNt.isBuiltIn()) {
            // If both sides are user-defined nettypes they need to match.
            if (!inNt.isBuiltIn() && !exNt.isBuiltIn()) {
                auto& diag = context.addDiag(port, diag::UserDefPortTwoSided, expr->sourceRange);
                diag << inNt.name << exNt.name;
            }
            else if (!inNt.isBuiltIn()) {
                requireMatching(inNt);
            }
            else {
                requireMatching(exNt);
            }
        }
        else {
            // Otherwise both sides are built-in nettypes.
            bool shouldWarn;
            NetType::getSimulatedNetType(inNt, exNt, shouldWarn);
            if (shouldWarn) {
                auto diagCode = conn.isImplicit ? diag::ImplicitConnNetInconsistent
                                                : diag::NetInconsistent;
                auto& diag = context.addDiag(port, diagCode, expr->sourceRange);
                diag << exNt.name;
                diag << inNt.name;
                diag.addNote(diag::NoteDeclarationHere, port.location);
            }
        }

        return;
    }

    // Otherwise we need to compare ranges of net types for differences.
    auto in = internal.begin();
    auto ex = external.begin();
    bitwidth_t currBit = 0;
    bitwidth_t exprWidth = expr->type->getBitWidth();
    bool shownDeclaredHere = false;

    while (true) {
        bool shouldWarn;
        auto& inNt = *in->netType;
        auto& exNt = *ex->netType;

        if (!inNt.isBuiltIn() || !exNt.isBuiltIn()) {
            if (&inNt.getCanonicalNetType() != &exNt.getCanonicalNetType()) {
                context.addDiag(port, diag::UserDefPortMixedConcat, expr->sourceRange)
                    << inNt.name << exNt.name;
                return;
            }
            shouldWarn = false;
        }
        else {
            NetType::getSimulatedNetType(inNt, exNt, shouldWarn);
        }

        bitwidth_t width;
        if (in->width < ex->width) {
            width = in->width;
            ex->width -= width;
            in++;
        }
        else {
            width = ex->width;
            ex++;

            if (in->width == width)
                in++;
            else
                in->width -= width;
        }

        if (shouldWarn) {
            SLANG_ASSERT(exprWidth >= currBit + width);
            bitwidth_t left = exprWidth - currBit - 1;
            bitwidth_t right = left - (width - 1);

            auto& diag = context.addDiag(port, diag::NetRangeInconsistent, expr->sourceRange);
            diag << exNt.name;
            diag << left << right;
            diag << inNt.name;

            if (!shownDeclaredHere) {
                diag.addNote(diag::NoteDeclarationHere, port.location);
                shownDeclaredHere = true;
            }
        }

        if (in == internal.end() || ex == external.end())
            break;

        currBit += width;
    }
}

} // namespace slang::analysis
