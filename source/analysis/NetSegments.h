//------------------------------------------------------------------------------
// NetSegments.h
// Splits port connections and other net expressions into nets, and checks
// that the nets on each side of a port can be connected
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <algorithm>
#include <span>

#include "slang/util/SmallVector.h"

namespace slang::ast {

class EvalContext;
class Expression;
class NetSymbol;
class NetType;
class PortConnection;
class Symbol;

} // namespace slang::ast

namespace slang::analysis {

class AnalysisContext;

/// One piece of a port connection or port expression.
struct NetSegment {
    /// The net this selects from, or nullptr if this part of the expression isn't
    /// a net (it's a variable or a constant, for example).
    const ast::NetSymbol* net = nullptr;

    /// The expression for this piece. This can be null for the internal side of a
    /// port.
    const ast::Expression* expr = nullptr;

    /// The lowest selected bit, numbered like ValueDriver::getBounds(). For a net of
    /// a user-defined nettype this counts whole nets instead (see getNetUnit).
    uint64_t offset = 0;

    /// The number of bits (or whole nets) selected.
    uint64_t width = 0;

    /// True if the net is named with a hierarchical reference.
    bool isHierarchical = false;

    /// The type of the net if this is a select of one that can't be merged, because
    /// it isn't constant or because it only covers part of a net with a user-defined
    /// nettype. In that case @a net is null, but the type still limits what it can
    /// connect to.
    const ast::NetType* unmergedNetType = nullptr;

    /// True if this selects from an interconnect net.
    bool isInterconnect() const;
};

/// Gets the number of bits that make up one net of the given net type. A net of a
/// user-defined nettype can't be divided up, no matter how wide its data type is
/// (IEEE 1800-2023 6.6.7), and it connects to a single bit of an interconnect. For
/// everything else this is 1.
uint64_t getNetUnit(const ast::NetType& netType);

/// Gets the total width of the given segments.
uint64_t getTotalWidth(std::span<const NetSegment> segments);

/// Whether any of the given segments select from an interconnect net.
bool hasInterconnect(std::span<const NetSegment> segments);

/// Strips any selects and member accesses off of an expression.
const ast::Expression& getPathBase(const ast::Expression& expr);

/// Gets the net that a symbol refers to, if any. This looks through modport ports
/// to the net in the interface, unless they have an explicit expression.
const ast::NetSymbol* getRefNet(const ast::Symbol& symbol);

/// Whether a symbol is a modport port with an explicit expression. These can name any
/// number of nets in the interface.
bool isExplicitModportPort(const ast::Symbol& symbol);

/// Adds a segment that covers an entire net.
void addWholeNet(const ast::NetSymbol& net, const ast::Expression* expr, bool isHierarchical,
                 SmallVectorBase<NetSegment>& segments);

/// Splits a connection or port expression into segments, lowest bits first.
/// Returns false if there's something in the expression that we can't track, in
/// which case the connection doesn't get merged.
bool collectNetSegments(const ast::Expression& expr, ast::EvalContext& evalContext,
                        SmallVectorBase<NetSegment>& segments);

/// Gets the segments for the internal side of a port. This only works for a
/// PortSymbol. Connections to a MultiPortSymbol are made to each of its ports
/// separately, so call this for each of those instead.
bool collectPortSegments(const ast::Symbol& port, ast::EvalContext& evalContext,
                         SmallVectorBase<NetSegment>& segments);

/// Lines up two lists of segments and calls func(a, b, offset, width) for each run of bits
/// that's in a single segment on both sides, where offset is where the run starts within a.
/// If the second list is shorter then b is null for the rest of the bits. Stops early if
/// func returns false.
template<typename F>
void forEachOverlap(std::span<const NetSegment> a, std::span<const NetSegment> b, F&& func) {
    auto it = b.begin();
    uint64_t used = 0;
    for (auto& seg : a) {
        for (uint64_t offset = 0; offset < seg.width;) {
            while (it != b.end() && used == it->width) {
                ++it;
                used = 0;
            }

            uint64_t width = seg.width - offset;
            const NetSegment* other = nullptr;
            if (it != b.end()) {
                other = &*it;
                width = std::min(width, it->width - used);
                used += width;
            }

            if (!func(seg, other, offset, width))
                return;
            offset += width;
        }
    }
}

/// Checks that the nets on each side of a port connection are allowed to connect.
/// Returns true if the connection means that the design needs net merging.
bool checkPortNets(AnalysisContext& context, const ast::PortConnection& conn,
                   const ast::Symbol& containingSymbol);

} // namespace slang::analysis
