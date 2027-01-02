//------------------------------------------------------------------------------
// NetSegments.cpp
// Splits port connections and other net expressions into nets, and checks
// that the nets on each side of a port can be connected
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "NetSegments.h"

#include <algorithm>
#include <ranges>

#include "slang/analysis/AnalysisManager.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/ValuePath.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/expressions/SelectExpressions.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/NetType.h"
#include "slang/ast/types/Type.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"

namespace slang::analysis {

using namespace ast;

bool NetSegment::isInterconnect() const {
    return net && net->netType.netKind == NetType::Interconnect;
}

uint64_t getNetUnit(const NetType& netType) {
    if (netType.isBuiltIn())
        return 1;

    return std::max<uint64_t>(netType.getCanonicalNetType().getDataType().getSelectableWidth(), 1);
}

uint64_t getTotalWidth(std::span<const NetSegment> segments) {
    uint64_t width = 0;
    for (auto& seg : segments)
        width += seg.width;
    return width;
}

bool hasInterconnect(std::span<const NetSegment> segments) {
    return std::ranges::any_of(segments, &NetSegment::isInterconnect);
}

const Expression& getPathBase(const Expression& expr) {
    auto e = &expr;
    while (true) {
        switch (e->kind) {
            case ExpressionKind::ElementSelect:
                e = &e->as<ElementSelectExpression>().value();
                break;
            case ExpressionKind::RangeSelect:
                e = &e->as<RangeSelectExpression>().value();
                break;
            case ExpressionKind::MemberAccess:
                e = &e->as<MemberAccessExpression>().value();
                break;
            default:
                return *e;
        }
    }
}

void addWholeNet(const NetSymbol& net, const Expression* expr, bool isHierarchical,
                 SmallVectorBase<NetSegment>& segments) {
    const auto width = net.getType().getSelectableWidth() / getNetUnit(net.netType);
    segments.push_back({&net, expr, 0, width, isHierarchical});
}

const NetSymbol* getRefNet(const Symbol& symbol) {
    if (symbol.kind == SymbolKind::Net)
        return &symbol.as<NetSymbol>();

    if (symbol.kind == SymbolKind::ModportPort) {
        auto& mp = symbol.as<ModportPortSymbol>();
        if (!mp.explicitConnection && mp.internalSymbol &&
            mp.internalSymbol->kind == SymbolKind::Net) {
            return &mp.internalSymbol->as<NetSymbol>();
        }
    }
    return nullptr;
}

bool isExplicitModportPort(const Symbol& symbol) {
    return symbol.kind == SymbolKind::ModportPort &&
           symbol.as<ModportPortSymbol>().explicitConnection;
}

bool collectNetSegments(const Expression& expr, EvalContext& evalContext,
                        SmallVectorBase<NetSegment>& segments) {
    auto& e = expr.unwrapImplicitConversions();
    if (e.bad())
        return false;

    if (e.kind == ExpressionKind::Concatenation) {
        // The operands of a packed concatenation are listed MSB first. For an
        // unpacked one they're elements from the left, which is how we number
        // array elements.
        auto operands = e.as<ConcatenationExpression>().operands();
        const bool isUnpacked = e.type->isUnpackedArray();
        for (size_t i = 0; i < operands.size(); i++) {
            auto& op = *operands[isUnpacked ? i : operands.size() - 1 - i];
            if (!collectNetSegments(op, evalContext, segments))
                return false;
        }
        return true;
    }

    uint64_t width = e.type->getSelectableWidth();
    const NetType* unmergedNetType = nullptr;
    auto& base = getPathBase(e);
    if (base.kind == ExpressionKind::NamedValue || base.kind == ExpressionKind::HierarchicalValue) {
        auto& sym = base.as<ValueExpressionBase>().symbol;

        // A modport port with an explicit expression might refer to a net in the
        // interface, but we don't track those.
        if (isExplicitModportPort(sym))
            return false;

        if (auto netPtr = getRefNet(sym)) {
            auto& net = *netPtr;
            const bool isHier = base.kind == ExpressionKind::HierarchicalValue;
            const uint64_t unit = getNetUnit(net.netType);
            const bool wholeNets = width % unit == 0;

            ValuePath path(e, evalContext);
            if (path.isFullyStatic() && path.rootSymbol() == &sym && wholeNets) {
                auto [lo, hi] = path.lspBounds;
                segments.push_back({&net, &e, lo / unit, (hi - lo + 1) / unit, isHier});
                return true;
            }

            // We don't track non-constant selects of interconnect nets.
            if (net.netType.netKind == NetType::Interconnect)
                return false;

            unmergedNetType = &net.netType;
            if (wholeNets)
                width /= unit;
        }
    }

    // This isn't a net, or it's a select that we can't merge.
    segments.push_back({nullptr, &e, 0, width, false, unmergedNetType});
    return true;
}

bool collectPortSegments(const Symbol& port, EvalContext& evalContext,
                         SmallVectorBase<NetSegment>& segments) {
    if (port.kind != SymbolKind::Port)
        return false;

    auto& ps = port.as<PortSymbol>();
    if (ps.isNullPort)
        return true;

    if (auto ie = ps.getInternalExpr())
        return collectNetSegments(*ie, evalContext, segments);

    if (ps.internalSymbol && ps.internalSymbol->kind == SymbolKind::Net)
        addWholeNet(ps.internalSymbol->as<NetSymbol>(), nullptr, false, segments);
    else
        segments.push_back({nullptr, nullptr, 0, ps.getType().getSelectableWidth()});
    return true;
}

static const Symbol* findAnyVars(const Expression& expr) {
    if (auto sym = expr.getSymbolReference()) {
        // A modport port stands for the interface symbol it names.
        auto target = sym;
        if (sym->kind == SymbolKind::ModportPort) {
            auto& mp = sym->as<ModportPortSymbol>();
            if (mp.explicitConnection)
                return findAnyVars(*mp.explicitConnection);
            target = mp.internalSymbol;
        }

        if (target && VariableSymbol::isKind(target->kind))
            return sym;
    }

    if (expr.kind == ExpressionKind::Concatenation) {
        for (auto op : expr.as<ConcatenationExpression>().operands()) {
            if (auto sym = findAnyVars(*op))
                return sym;
        }
    }

    return nullptr;
}

namespace {

struct NetTypeRange {
    const NetType* netType = nullptr;
    uint64_t width = 0;
};

} // namespace

// The net types of the nets in a port connection or port expression, most
// significant first, with adjacent parts of the same type combined. Parts
// that aren't nets are skipped.
static void getNetTypeRanges(std::span<const NetSegment> segments,
                             SmallVectorBase<NetTypeRange>& ranges) {
    for (auto& seg : std::views::reverse(segments)) {
        auto ntp = seg.net ? &seg.net->netType : seg.unmergedNetType;
        if (!ntp)
            continue;

        if (!ranges.empty() && ranges.back().netType == ntp)
            ranges.back().width += seg.width;
        else
            ranges.push_back({ntp, seg.width});
    }
}

// User-defined nettypes impose additional restrictions on port connections.
// These checks happen on bit ranges, as different bits may have different net types.
static void checkUserDefinedNets(AnalysisContext& context, const Symbol& instance,
                                 const PortSymbol& port, const Expression& connExpr,
                                 std::span<const NetSegment> internalSegs,
                                 std::span<const NetSegment> externalSegs) {
    SmallVector<NetTypeRange, 4> internal;
    SmallVector<NetTypeRange, 4> external;
    getNetTypeRanges(internalSegs, internal);
    getNetTypeRanges(externalSegs, external);

    // There might not be any nets, in which case we should just leave.
    if (internal.empty() && external.empty())
        return;

    auto expr = &connExpr;

    auto requireMatching = [&](const NetType& udnt) {
        // Types are more restricted; they must match instead of just being
        // assignment compatible. Also direction must be input or output.
        // We need to do this dance to get at the type of the connection prior
        // to it being converted to match the type of the port.
        auto exprType = expr->unwrapImplicitConversions().type.get();

        auto& type = port.getType();
        if (!type.isMatching(*exprType)) {
            auto& diag = context.addDiag(instance, diag::MismatchedUserDefPortConn,
                                         expr->sourceRange);
            diag << udnt.name;
            diag << type;
            diag << *exprType;
        }
        else if (port.direction != ArgumentDirection::In &&
                 port.direction != ArgumentDirection::Out) {
            auto& diag = context.addDiag(instance, diag::MismatchedUserDefPortDir,
                                         expr->sourceRange);
            diag << udnt.name;
        }
    };

    // Interconnects take on the type of whatever they're connected to.
    auto isInterconnect = [](const NetType& nt) { return nt.netKind == NetType::Interconnect; };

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
        if (&inNt.getCanonicalNetType() == &exNt.getCanonicalNetType() || isInterconnect(inNt) ||
            isInterconnect(exNt)) {
            return;
        }

        if (!inNt.isBuiltIn() || !exNt.isBuiltIn()) {
            // If both sides are user-defined nettypes they need to match.
            if (!inNt.isBuiltIn() && !exNt.isBuiltIn()) {
                auto& diag = context.addDiag(instance, diag::UserDefPortTwoSided,
                                             expr->sourceRange);
                diag << inNt.name << exNt.name;
            }
            else if (!inNt.isBuiltIn()) {
                requireMatching(inNt);
            }
            else {
                requireMatching(exNt);
            }
        }

        // Built-in net types are collapsed (and diagnosed) by the NetMerger.
        return;
    }

    // Otherwise check that user-defined nettypes aren't mixed with other net types.
    auto in = internal.begin();
    auto ex = external.begin();
    while (true) {
        auto& inNt = *in->netType;
        auto& exNt = *ex->netType;

        if ((!inNt.isBuiltIn() || !exNt.isBuiltIn()) && !isInterconnect(inNt) &&
            !isInterconnect(exNt)) {
            if (&inNt.getCanonicalNetType() != &exNt.getCanonicalNetType()) {
                context.addDiag(instance, diag::UserDefPortMixedConcat, expr->sourceRange)
                    << inNt.name << exNt.name;
                return;
            }
        }

        if (in->width < ex->width) {
            ex->width -= in->width;
            in++;
        }
        else {
            auto width = ex->width;
            ex++;

            if (in->width == width)
                in++;
            else
                in->width -= width;
        }

        if (in == internal.end() || ex == external.end())
            break;
    }
}

// Interconnects are untyped, so connections to them don't get the usual width checks when
// they're created. We do that here instead, where we know which nets have a user-defined
// nettype and so only need a single bit of the interconnect.
static void checkInterconnectWidth(AnalysisContext& context, const Symbol& containingSymbol,
                                   const PortSymbol& port, const Expression& connExpr,
                                   std::span<const NetSegment> internal,
                                   std::span<const NetSegment> external) {
    const uint64_t portWidth = getTotalWidth(internal);
    const uint64_t connWidth = getTotalWidth(external);
    if (portWidth == connWidth)
        return;

    auto& portType = port.getType();
    auto& connType = *connExpr.unwrapImplicitConversions().type;
    const bool isOutput = port.direction == ArgumentDirection::Out;
    if (portType.isUnpackedArray() || connType.isUnpackedArray()) {
        auto& diag = context.addDiag(containingSymbol, diag::BadAssignment, connExpr.sourceRange);
        if (isOutput)
            diag << portType << connType;
        else
            diag << connType << portType;
        return;
    }

    const uint64_t from = isOutput ? portWidth : connWidth;
    const uint64_t to = isOutput ? connWidth : portWidth;
    context.addDiag(containingSymbol, from > to ? diag::PortWidthTruncate : diag::PortWidthExpand,
                    connExpr.sourceRange)
        << from << to;
}

bool checkPortNets(AnalysisContext& context, const PortConnection& conn,
                   const Symbol& containingSymbol) {
    auto expr = conn.getExpression();
    if (!expr || expr->bad())
        return false;

    EvalContext evalContext(containingSymbol);
    SmallVector<NetSegment, 4> internal;
    SmallVector<NetSegment, 4> external;
    if (!collectPortSegments(conn.port, evalContext, internal) ||
        !collectNetSegments(*expr, evalContext, external)) {
        return false;
    }

    // If the net types differ, the two sides need collapsing, which runs over the
    // whole design after analysis. We also need it for uwires on inout ports, since
    // either side could have drivers.
    const NetType* firstType = nullptr;
    auto hasMismatch = [&](std::span<const NetSegment> segs) {
        for (auto& seg : segs) {
            if (!seg.net)
                continue;

            auto& nt = seg.net->netType.getCanonicalNetType();
            if (!firstType)
                firstType = &nt;
            else if (firstType != &nt)
                return true;
        }
        return false;
    };

    auto isUWire = [](const NetSegment& seg) {
        return seg.net && seg.net->netType.getCanonicalNetType().netKind == NetType::UWire;
    };

    auto& port = conn.port.as<PortSymbol>();
    const bool needsMerging = hasMismatch(internal) || hasMismatch(external) ||
                              (port.direction == ArgumentDirection::InOut &&
                               (std::ranges::any_of(internal, isUWire) ||
                                std::ranges::any_of(external, isUWire)));

    // An interconnect port can only be connected to nets [23.3.3.7.1]. Variables
    // are an error; anything else is a warning.
    bool allNets = true;
    if (hasInterconnect(internal)) {
        if (auto sym = findAnyVars(*expr)) {
            context.addDiag(containingSymbol, diag::InterconnectPortVar, expr->sourceRange)
                << sym->name;
            return needsMerging;
        }

        if (std::ranges::any_of(external, [](auto& seg) { return !seg.net; })) {
            allNets = false;
            context.addDiag(containingSymbol, diag::InterconnectPortExpr, expr->sourceRange)
                << port.name;
        }
    }

    if (allNets && (hasInterconnect(internal) || hasInterconnect(external)))
        checkInterconnectWidth(context, containingSymbol, port, *expr, internal, external);

    checkUserDefinedNets(context, containingSymbol, port, *expr, internal, external);

    // If either side is a uwire, the nets must be merged [23.3.3.6]. If the port is just
    // using its default value then there's nothing on the other side to merge with.
    if (conn.useDefault)
        return needsMerging;

    // Nets of a user-defined nettype aren't merged with others [23.3.3].
    auto isMergeable = [](const NetSegment& seg) {
        return seg.net && seg.net->netType.getCanonicalNetType().netKind != NetType::UserDefined;
    };
    forEachOverlap(
        internal, external, [&](const NetSegment& in, const NetSegment* ex, uint64_t, uint64_t) {
            if (!ex)
                return false;

            if ((isUWire(in) && !isMergeable(*ex)) || (isUWire(*ex) && !isMergeable(in))) {
                auto& net = isUWire(in) ? *in.net : *ex->net;
                context.addDiag(containingSymbol, diag::UWireNotMerged, expr->sourceRange)
                    << net.name;
                return false;
            }
            return true;
        });

    return needsMerging;
}

} // namespace slang::analysis
