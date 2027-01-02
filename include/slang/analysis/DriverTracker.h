//------------------------------------------------------------------------------
//! @file DriverTracker.h
//! @brief Centralized tracking of assigned / driven symbols
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "slang/util/ConcurrentMap.h"
#include "slang/util/FlatMap.h"
#include "slang/util/IntervalMap.h"

namespace slang {
class SourceManager;
}

namespace slang::ast {

class ClockVarSymbol;
class EvalContext;
class Expression;
class HierarchicalReference;
class InstanceBodySymbol;
class InstanceSymbol;
class InterfacePortSymbol;
class PortConnection;
class PortSymbol;
class Symbol;
class ValueSymbol;

} // namespace slang::ast

namespace slang::analysis {

class AnalysisContext;
class AnalyzedProcedure;
class ValueDriver;

enum class DriverFlags : uint8_t;
enum class DriverKind : uint8_t;
enum class DriverSource : uint8_t;

/// State tracked per canonical instance.
struct SLANG_EXPORT InstanceDriverState {
    /// Information about a driver of something outside of the instance, which needs to
    /// be reapplied for non-canonical instances. The target is either reached through an
    /// interface or ref port or it's declared outside of any instance, such as in a
    /// package or compilation unit.
    struct HierPortDriver {
        /// The driver that was applied.
        not_null<const ValueDriver*> driver;

        /// If this was an interface port driver, the hierarchical reference
        /// that describes how the driver was applied. Otherwise nullptr.
        const ast::HierarchicalReference* ref = nullptr;
    };

    /// Drivers of things outside of the instance.
    std::vector<HierPortDriver> hierPortDrivers;

    /// A list of instances that refer to the canonical one.
    std::vector<const ast::InstanceSymbol*> nonCanonicalInstances;
};

/// A helper class that tracks drivers for all symbols in a thread-safe manner.
class DriverTracker {
public:
    using SymbolDriverMap = IntervalMap<uint64_t, const ValueDriver*, 5>;
    using DriverAlloc = SymbolDriverMap::allocator_type;

    /// The drivers of one symbol.
    struct SymbolDrivers {
        /// Drivers to check new drivers against, keyed by driven bit range.
        SymbolDriverMap map;

        /// Drivers left out of @a map because equivalent drivers in it already
        /// cover their range. Without this, many drivers of the same bits (e.g. a
        /// supply net connected to every cell) make each overlap check linear.
        std::vector<const ValueDriver*> redundant;

        void insert(const ValueDriver& driver, DriverAlloc& alloc, bool isRedundant = false);
    };

    /// Adds drivers for the given procedure to the tracker.
    void add(AnalysisContext& context, DriverAlloc& driverAlloc,
             const AnalyzedProcedure& procedure);

    // Adds drivers for the given port connection to the tracker.
    void add(AnalysisContext& context, DriverAlloc& driverAlloc,
             const ast::PortConnection& connection, const ast::Symbol& containingSymbol);

    // Adds drivers for the given port symbol to the tracker.
    void add(AnalysisContext& context, DriverAlloc& driverAlloc, const ast::PortSymbol& symbol);

    // Adds drivers for the given clock variable to the tracker.
    void add(AnalysisContext& context, DriverAlloc& driverAlloc, const ast::ClockVarSymbol& symbol);

    // Adds drivers for the given expression to the tracker.
    void add(AnalysisContext& context, DriverAlloc& driverAlloc, const ast::Expression& expr,
             const ast::Symbol& containingSymbol);

    /// Adds the given drivers to the tracker.
    void add(AnalysisContext& context, DriverAlloc& driverAlloc,
             std::span<const ValueDriver* const> drivers);

    /// Records the existence of a non-canonical instance, which may imply that
    /// additional drivers should be applied based on the canonical instance.
    void noteNonCanonicalInstance(AnalysisContext& context, DriverAlloc& driverAlloc,
                                  const ast::InstanceSymbol& instance);

    /// Finishes driver tracking after all drivers are added: applies interface
    /// and ref port drivers to the instances they affect and reports conflicts.
    /// Must be called exactly once, and no drivers can be added afterward.
    void finalize(AnalysisContext& context, DriverAlloc& driverAlloc,
                  const SourceManager* sourceManager);

    /// Returns all of the tracked drivers for the given symbol.
    std::vector<const ValueDriver*> getDrivers(const ast::ValueSymbol& symbol) const;

    /// Return the state tracked per canonical instance.
    std::optional<InstanceDriverState> getInstanceState(
        const ast::InstanceBodySymbol& symbol) const;

    /// Interface port drivers waiting to be registered with the body
    /// that owns the interface port, keyed by that body.
    using PendingSideEffects = flat_hash_map<const ast::InstanceBodySymbol*,
                                             std::vector<InstanceDriverState::HierPortDriver>>;

private:
    using HierPortDriver = InstanceDriverState::HierPortDriver;

    void addDriver(AnalysisContext& context, DriverAlloc& driverAlloc, SymbolDrivers& drivers,
                   const ValueDriver& driver, SmallVector<HierPortDriver>& hierPortDrivers);
    bool checkOverlaps(AnalysisContext& context, const ast::ValueSymbol& symbol,
                       const SymbolDrivers& drivers, const ValueDriver& driver, bool report,
                       bool& isRedundant);
    void applyInstanceSideEffects(AnalysisContext& context, DriverAlloc& driverAlloc,
                                  const SourceManager* sourceManager);
    void propagateIndirectDrivers(AnalysisContext& context, DriverAlloc& driverAlloc);
    void reportConflicts(AnalysisContext& context, DriverAlloc& driverAlloc,
                         const SourceManager* sourceManager);
    void noteHierPortDriver(AnalysisContext& context, DriverAlloc& driverAlloc,
                            const HierPortDriver& hierPortDriver);
    void noteGlobalDriver(AnalysisContext& context, DriverAlloc& driverAlloc,
                          const ValueDriver& driver, const ast::Symbol& startSymbol);
    void addToInstance(AnalysisContext& context, DriverAlloc& driverAlloc,
                       const HierPortDriver& hierPortDriver, const ast::InstanceBodySymbol& body);
    void applyPendingSideEffects(AnalysisContext& context, DriverAlloc& driverAlloc,
                                 PendingSideEffects& pending, const SourceManager* sourceManager);
    void applyInstanceSideEffect(AnalysisContext& context, DriverAlloc& driverAlloc,
                                 const HierPortDriver& hierPortDriver,
                                 const ast::InstanceSymbol& instance, PendingSideEffects& pending);
    void propagateIndirectDriversFor(AnalysisContext& context, DriverAlloc& driverAlloc,
                                     const ast::ValueSymbol& symbol,
                                     std::span<const ValueDriver* const> drivers);
    void addDrivers(AnalysisContext& context, DriverAlloc& driverAlloc, const ast::Expression& expr,
                    DriverKind driverKind, bitmask<DriverFlags> driverFlags,
                    const ast::Symbol& containingSymbol);

    void checkNetCollapsing(AnalysisContext& context, const ast::PortConnection& conn);

    concurrent_map<const ast::ValueSymbol*, SymbolDrivers> symbolDrivers;
    concurrent_map<const ast::InstanceBodySymbol*, InstanceDriverState> instanceMap;
    concurrent_map<const ast::ValueSymbol*, std::vector<const ValueDriver*>> indirectDrivers;
    concurrent_set<const ast::ValueSymbol*> conflictSymbols;

    // Set when finalize starts. Before that, drivers for non-canonical instances
    // are only recorded, so the copies don't depend on thread order.
    bool finalizing = false;
};

} // namespace slang::analysis
