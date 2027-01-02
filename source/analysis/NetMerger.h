//------------------------------------------------------------------------------
// NetMerger.h
// Net and port collapsing across the design hierarchy
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <memory>
#include <span>

#include "slang/analysis/AnalysisManager.h"
#include "slang/util/SmallVector.h"

namespace slang::ast {

class HierarchicalReference;
class InstanceSymbol;
class NetSymbol;
class RootSymbol;

} // namespace slang::ast

namespace slang::analysis {

class AnalysisContext;

/// Nets connected through ports get collapsed into a single simulated net, which can end
/// up with a different net type than the one it was declared with (IEEE 1800-2023 23.3.3.7).
/// This class walks the design to work out what each net ends up as, and reports any problems
/// it finds along the way.
class NetMerger {
public:
    /// Collapses all of the nets in the design and issues diagnostics.
    ///
    /// @a hierRefs has all of the references in the design that go through a hierarchical
    /// name or an interface port to name a net or interface in a port connection, primitive
    /// terminal, net alias, or the left-hand side of a continuous assignment.
    /// @a usesGlobalNets is true if any of those use a net declared outside of any instance.
    /// @a hasUWires is true if the design has any uwire nets.
    NetMerger(AnalysisContext& context, const ast::RootSymbol& root,
              std::span<const ast::HierarchicalReference* const> hierRefs, bool usesGlobalNets,
              bool hasUWires);
    ~NetMerger();

    /// Gets the simulated net types for the bits of a net.
    /// See AnalysisManager::getSimulatedNetTypes for details.
    void getSimulatedNetTypes(const ast::NetSymbol& net,
                              std::span<const ast::InstanceSymbol* const> instancePath,
                              SmallVectorBase<SimulatedNetRange>& results) const;

    /// Like getSimulatedNetTypes, but for a net that isn't collapsed with any others,
    /// so the result is always its declared type.
    static void getDeclaredNetTypes(const ast::NetSymbol& net,
                                    SmallVectorBase<SimulatedNetRange>& results);

private:
    class Impl;
    std::unique_ptr<Impl> impl;
};

} // namespace slang::analysis
