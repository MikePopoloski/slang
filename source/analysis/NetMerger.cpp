//------------------------------------------------------------------------------
// NetMerger.cpp
// Net and port collapsing across the design hierarchy
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "NetMerger.h"

#include "BitDescriptions.h"
#include "IfacePaths.h"
#include "NetSegments.h"
#include <fmt/format.h>
#include <ranges>

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/SemanticFacts.h"
#include "slang/ast/ValuePath.h"
#include "slang/ast/expressions/AssertionExpr.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/NetType.h"
#include "slang/ast/types/Type.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/util/FlatMap.h"
#include "slang/util/Hash.h"

namespace slang::analysis {

using namespace ast;

namespace {

// NodeId indexes nodes and classInfo, SpaceId indexes spaces.
enum class NodeId : uint32_t {};
enum class SpaceId : uint32_t {};
constexpr NodeId NoNode{UINT32_MAX};
constexpr SpaceId NoSpace{UINT32_MAX};

constexpr uint64_t NoPos = UINT64_MAX;

// A vector indexed by one of the ID types.
template<typename TId, typename T>
class IdVector {
public:
    T& operator[](TId id) { return items[size_t(id)]; }
    const T& operator[](TId id) const { return items[size_t(id)]; }

    // The ID that the next added element will get.
    TId nextId() const { return TId(items.size()); }

    auto begin() { return items.begin(); }
    auto end() { return items.end(); }

    void push_back(const T& item) { items.push_back(item); }

    template<typename... Args>
    T& emplace_back(Args&&... args) {
        return items.emplace_back(std::forward<Args>(args)...);
    }

private:
    std::vector<T> items;
};

using MixedPair = std::pair<const NetType*, const NetType*>;

// Info about a class of collapsed bits. Only the entry for the class's root node
// is meaningful.
struct ClassInfo {
    const NetType* type;
    const NetSymbol* dominating;
    bool viaInterconnect;

    // Set if an interconnect in this class is part of something that we can't track,
    // so we don't know whether it's really unresolved.
    bool suppressed = false;

    // The last two net types we reported for being joined through an
    // interconnect, ordered by address. Later connections that join the same two
    // aren't reported again.
    MixedPair mixedReported{};

    // The first tri0 or tri1 that lost to this type. If a trireg outside later
    // beats this type, the tri0 or tri1 still beats the trireg.
    const NetType* pullType = nullptr;
    const NetSymbol* pullNet = nullptr;

    // Where this class starts in the stand-ins for a shared body. Only set if it's
    // connected to one of the body's ports.
    uint64_t standInPos = NoPos;

    // Creates the info for a net that hasn't been joined with anything yet.
    explicit ClassInfo(const NetSymbol& net) :
        type(&net.netType.getCanonicalNetType()), dominating(&net),
        viaInterconnect(type->netKind == NetType::Interconnect) {}

    // Updates this type for a connection to a class on the internal side. Returns
    // true if the two types conflict. In that case this type stays the same,
    // unless it's a port connection and the internal side is a uwire, which
    // always wins.
    bool combineType(const ClassInfo& internal, bool isPort) {
        const bool conflict = combineType(*internal.type, internal.dominating, isPort);
        if (internal.pullType)
            combineType(*internal.pullType, internal.pullNet, isPort);
        return conflict;
    }

private:
    bool combineType(const NetType& internal, const NetSymbol* net, bool isPort) {
        bool conflict;
        auto& result = NetType::getSimulatedNetType(internal, *type, conflict);
        if (&result != type && (isPort || !conflict)) {
            type = &result;
            dominating = net;
            pullType = nullptr;
        }
        else if (conflict && !pullType &&
                 (internal.netKind == NetType::Tri0 || internal.netKind == NetType::Tri1)) {
            pullType = &internal;
            pullNet = net;
        }
        return conflict;
    }
};

// A run of adjacent bits in a bit space. Nodes that get collapsed together form a
// class. They all have the same width, and bit i of one is collapsed with bit i
// of all the others. If only part of a node gets connected to something, we split
// it and every other node in its class at the same offset.
struct Node {
    NodeId parent;
    NodeId next; // The next member of the class. These form a ring.
    SpaceId space;
    uint64_t lo;
    uint64_t width;

    // Creates a node that's in a class by itself.
    Node(NodeId id, SpaceId space, uint64_t lo, uint64_t width) :
        parent(id), next(id), space(space), lo(lo), width(width) {}
};

struct InstanceContext;

// The bits of a net in one context. For a net with a user-defined nettype each "bit"
// is a whole net, since those can't be divided up. In that case `unit` is the number
// of real bits in each one (see getNetUnit).
//
// Each instance of a shared body also has one of these in its parent's context, to
// stand in for the nets connected to its ports. That one doesn't have a net.
struct BitSpace {
    const NetSymbol* net;
    uint64_t width;
    uint64_t unit;
    SmallVector<NodeId, 2> nodes; // Sorted by lo.
    const InstanceContext* ctx;
    const InstanceContext* standInFor = nullptr;

    BitSpace(const NetSymbol* net, uint64_t width, uint64_t unit, const InstanceContext* ctx) :
        net(net), width(width), unit(unit), ctx(ctx) {}

    bool isKind(NetType::NetKind kind) const {
        return net && net->netType.getCanonicalNetType().netKind == kind;
    }
};

// A range of bits in a bit space, or in something we don't track (NoSpace). This
// uses bit positions instead of nodes so that it stays valid when nodes are
// split.
struct BitSpan {
    SpaceId space;
    uint64_t lo;
    uint64_t width;
    const NetSymbol* net; // The net from the segment this came from.

    BitSpan(SpaceId space, uint64_t lo, uint64_t width, const NetSymbol* net) :
        space(space), lo(lo), width(width), net(net) {}
};

// A place where two lists of spans line up (see align). Node a in the first list
// and node b in the second cover the same bits, which start at the same offset in
// both lists.
struct NodeMatch {
    uint64_t offset;
    uint64_t width;
    NodeId a;
    NodeId b;
    const NetSymbol* netA;
    const NetSymbol* netB;

    NodeMatch(uint64_t offset, uint64_t width, NodeId a, NodeId b, const NetSymbol* netA,
              const NetSymbol* netB) :
        offset(offset), width(width), a(a), b(b), netA(netA), netB(netB) {}
};

// Tracks the walk of an instance's body. A shared context is used for every instance of
// the body, so that we only have to walk it once. Any other context is for one instance,
// though it can be inside of a shared one.
struct InstanceContext {
    const InstanceBodySymbol* body = nullptr;
    const InstanceSymbol* instance = nullptr;
    InstanceContext* parent = nullptr;
    bool isShared = false;

    // The rest of the fields are only used in shared contexts.

    // The root of each class that's connected to a port, in the order that
    // stand-ins have them.
    std::vector<NodeId> portClasses;
    uint64_t standInWidth = 0;

    // The bits of each port. The positions in these are for a stand-in.
    std::vector<SmallVector<BitSpan, 2>> portSpans;
};

// The context for a child instance. If it's shared then standIn is the instance's own
// stand-in, in the parent's context.
struct ChildLink {
    InstanceContext* ctx = nullptr;
    SpaceId standIn = NoSpace;
};

// Something that drives the bits of a net, found while walking the design.
struct NetDriver {
    SpaceId space;

    // True for a port connection that just merges the net with the one on the other side.
    // DriverTracker counts these as drivers of a uwire, so we need them to tell whether
    // it already reported an error.
    bool isMerge;

    uint64_t lo;
    uint64_t width;
    SourceRange range;

    NetDriver(SpaceId space, uint64_t lo, uint64_t width, SourceRange range, bool isMerge) :
        space(space), isMerge(isMerge), lo(lo), width(width), range(range) {}
};

// The drivers of a class. We only keep two of them, since all that matters is
// whether there's more than one.
struct ClassDrivers {
    // These are the first two in source order, so that what we report doesn't
    // depend on the order that we visit things in.
    SmallVector<std::pair<const NetSymbol*, SourceRange>, 2> drivers;

    // Set if one of the nets is a declared uwire that already has multiple
    // drivers by itself. DriverTracker reports those.
    bool alreadyReported = false;

    void add(const NetSymbol* net, SourceRange range) {
        auto it = std::ranges::find_if(drivers,
                                       [&](auto& d) { return range.start() < d.second.start(); });
        drivers.insert(it, std::pair{net, range});
        if (drivers.size() > 2)
            drivers.pop_back();
    }
};

struct BodyPort {
    const PortSymbol* port = nullptr; // Null for an interface port.
    bool valid = false;
    uint64_t width = 0;
    SmallVector<NetSegment, 2> segments;
};

struct BodyPorts {
    std::vector<BodyPort> ports;

    // False if the ports mean that every instance needs its own walk of the body.
    bool shareable = true;
};

// Bits of a port connection where the net types conflict. declaredConflict is true if
// the declared types of the two nets conflict too, and not just what they collapsed to.
struct ConflictRange {
    uint64_t lo;
    uint64_t hi;
    const NetType* internal;
    const NetType* external;
    bool declaredConflict;

    ConflictRange(uint64_t lo, uint64_t hi, const NetType* internal, const NetType* external,
                  bool declaredConflict) :
        lo(lo), hi(hi), internal(internal), external(external), declaredConflict(declaredConflict) {
    }
};

// Identifies a diagnostic we've reported: the port connection, a range of its
// bits, and the external and internal net types.
using DiagKey =
    std::tuple<const PortConnection*, uint64_t, uint64_t, const NetType*, const NetType*>;

// Finds all of the interconnect nets in an expression. Unlike visitSymbolReferences,
// this looks inside of invalid expressions too.
struct InterconnectRefVisitor {
    function_ref<void(const Expression&, const NetSymbol&)> callback;

    explicit InterconnectRefVisitor(
        function_ref<void(const Expression&, const NetSymbol&)> callback) : callback(callback) {}

    template<typename T>
    void visit(const T& expr) {
        if constexpr (std::is_base_of_v<Expression, T>) {
            switch (expr.kind) {
                case ExpressionKind::NamedValue:
                case ExpressionKind::HierarchicalValue: {
                    auto& sym = expr.template as<ValueExpressionBase>().symbol;
                    if (sym.kind == SymbolKind::Net &&
                        sym.template as<NetSymbol>().netType.netKind == NetType::Interconnect) {
                        callback(expr, sym.template as<NetSymbol>());
                    }
                    break;
                }
                case ExpressionKind::Invalid:
                    if (auto child = expr.template as<InvalidExpression>().child)
                        child->visit(*this);
                    return;
                default:
                    break;
            }
        }

        if constexpr (HasVisitExprs<T, InterconnectRefVisitor>)
            expr.visitExprs(*this);
    }
};

} // namespace

// Walks the design and collapses nets as it goes. Collapsed bits are tracked with
// a union-find over runs of bits. We finish each instance's body before connecting its
// ports, so the result doesn't depend on what's outside and most of the time all of the
// instances of a body can share it.
class NetMerger::Impl {
public:
    Impl(AnalysisContext& context, const RootSymbol& root,
         std::span<const HierarchicalReference* const> hierRefs, bool usesGlobalNets,
         bool hasUWires);

    void getSimulatedNetTypes(const NetSymbol& net,
                              std::span<const InstanceSymbol* const> instancePath,
                              SmallVectorBase<SimulatedNetRange>& results) const;

private:
    // Union-find over runs of bits.
    NodeId find(NodeId node);
    NodeId addNode(SpaceId space, uint64_t lo, uint64_t width, const ClassInfo& info);
    SpaceId netSpace(InstanceContext& ctx, const NetSymbol& net);

    // Joins the classes of two nodes, keeping the root of the first one. Returns
    // true if their net types conflict (see ClassInfo::combineType).
    bool joinNodes(NodeId keep, NodeId other, bool isPort = false);

    size_t nodePos(const BitSpace& space, uint64_t bit) const;

    // Splits a node, if we need to, so that one starts at the given bit.
    void cut(SpaceId space, uint64_t bit);

    template<typename F>
    void align(std::span<const BitSpan> a, std::span<const BitSpan> b, F&& func);

    template<typename F>
    void forEachPart(const BitSpan& span, F&& func) const;

    const BodyPorts& getBodyPorts(const InstanceBodySymbol& body);

    // Managing contexts, and finding nets and instances from within one.
    InstanceContext& newContext(const InstanceBodySymbol& body, const InstanceSymbol* instance,
                                InstanceContext* parent, bool isShared);
    InstanceContext* getChildContext(InstanceContext& parent, const InstanceSymbol& original);
    SpaceId resolveNet(InstanceContext& ctx, const NetSegment& seg);
    InstanceContext* followPath(InstanceContext& ctx, const HierarchicalReference& ref, size_t end);
    std::pair<InstanceContext*, const Symbol*> resolveIfacePath(InstanceContext& ctx,
                                                                const HierarchicalReference& ref);
    void resolveSegments(InstanceContext& ctx, std::span<const NetSegment> segments, uint64_t width,
                         SmallVectorBase<BitSpan>& spans);

    // The hierarchy walk.
    void visitBody(InstanceContext& ctx);
    void visitMembers(InstanceContext& ctx, const Scope& scope);
    void visitInstance(InstanceContext& ctx, const InstanceSymbol& instance);
    InstanceContext& getSharedContext(const InstanceSymbol& instance,
                                      const InstanceBodySymbol& body);
    void connectPorts(InstanceContext& ctx, const InstanceSymbol& instance,
                      const InstanceBodySymbol& body, const ChildLink& child);
    void reportConnection(const InstanceSymbol& instance, const PortConnection& conn,
                          const Expression& expr, uint64_t extWidth,
                          std::span<const ConflictRange> conflicts);
    void visitAlias(InstanceContext& ctx, const NetAliasSymbol& alias);
    void addDriver(SpaceId space, uint64_t lo, uint64_t width, SourceRange range,
                   bool isMerge = false);
    void addDrivers(InstanceContext& ctx, const Expression& expr, const Symbol& containingSymbol);
    void suppressUntracked(InstanceContext& ctx, const Expression& expr);
    void suppressInterconnects(InstanceContext& ctx, std::span<const NetSegment> segments);
    template<typename F>
    void forEachClass(InstanceContext& ctx, std::span<const NetSegment> segments, uint64_t width,
                      F&& func);

    // Things we do once the walk is finished.
    void reportUnresolvedInterconnects();
    void splitAtDrivers();
    void checkUWireDrivers();

    AnalysisContext& context;
    IdVector<NodeId, Node> nodes;
    IdVector<NodeId, ClassInfo> classInfo;
    IdVector<SpaceId, BitSpace> spaces;

    std::vector<std::unique_ptr<InstanceContext>> contexts;

    // The bit space of each net in each context. This map and `children` below
    // are shared by all of the contexts, since most of them only have a few
    // entries and giving each one its own map would use a lot more memory.
    flat_hash_map<std::pair<const InstanceContext*, const NetSymbol*>, SpaceId> netSpaces;
    flat_hash_map<std::pair<const InstanceContext*, const Symbol*>, ChildLink> children;

    flat_hash_map<const InstanceSymbol*, InstanceContext*> topContexts;
    InstanceContext* globalCtx = nullptr;
    flat_hash_map<const InstanceBodySymbol*, InstanceContext*> sharedContexts;
    flat_hash_map<const InstanceBodySymbol*, std::unique_ptr<BodyPorts>> bodyPorts;

    // The spaces made and the drivers found since we started walking the innermost shared
    // body, or the whole design if we're not in one. These can only be connected to each
    // other. We only collect drivers if there are uwires, since they don't matter otherwise.
    std::vector<SpaceId> openSpaces;
    std::vector<NetDriver> openDrivers;
    flat_hash_map<NodeId, ClassDrivers> classDrivers;

    // Instances that can't share a walk of their body, because of hierarchical
    // references. If a body is in here then none of its instances can.
    flat_hash_set<const Symbol*> unshared;
    bool usesGlobalNets;
    bool hasUWires;

    flat_hash_set<DiagKey> reportedDiags;
    flat_hash_set<const NetAliasSymbol*> reportedAliases;
};

static const NetType& canonical(const NetType& netType) {
    return netType.getCanonicalNetType();
}

// Gets the instance body or compilation unit that contains a symbol.
static const Symbol* getContainingUnit(const Symbol& symbol) {
    auto scope = symbol.getParentScope();
    if (!scope)
        return nullptr;
    if (auto body = scope->getContainingInstance())
        return body;
    return scope->getCompilationUnit();
}

// Gets the body to walk for an instance. When several instances share a body we
// always walk the canonical copy.
static const InstanceBodySymbol& getWalkBody(const InstanceSymbol& instance) {
    auto body = instance.getCanonicalBody();
    return body ? *body : instance.body;
}

static const Symbol* toWalkSymbol(const Symbol& symbol) {
    // When instances share a body we only walk the canonical copy, but a
    // hierarchical name can resolve to a symbol in one of the other copies. Find
    // the matching symbol in the copy we walk, by first doing the same for the
    // instance that contains it.
    auto unit = getContainingUnit(symbol);
    if (!unit || unit->kind != SymbolKind::InstanceBody)
        return &symbol;

    auto& body = unit->as<InstanceBodySymbol>();
    if (!body.parentInstance)
        return &symbol;

    auto inst = toWalkSymbol(*body.parentInstance);
    if (!inst)
        return nullptr;

    auto& walkBody = getWalkBody(inst->as<InstanceSymbol>());
    if (&walkBody == &body)
        return &symbol;

    // Both bodies come from the same definition with the same parameters, so their
    // members line up one to one.
    SmallVector<const Symbol*> chain;
    for (auto sym = &symbol; sym != &body; sym = &sym->getParentScope()->asSymbol())
        chain.push_back(sym);

    const Symbol* result = &walkBody;
    for (auto target : std::views::reverse(chain)) {
        // Match members by index. A port and its internal symbol can have the same
        // index, so check the kind and name too.
        auto matches = [&](const Symbol& m) {
            return m.getIndex() == target->getIndex() && m.kind == target->kind &&
                   m.name == target->name;
        };

        // Try looking it up by name first, since that works for most members.
        auto& scope = result->as<Scope>();
        result = scope.find(target->name);
        if (!result || !matches(*result)) {
            auto members = scope.members();
            auto found = std::ranges::find_if(members, matches);
            if (found == members.end())
                return nullptr;
            result = &*found;
        }
    }
    return result;
}

NetMerger::NetMerger(AnalysisContext& context, const RootSymbol& root,
                     std::span<const HierarchicalReference* const> hierRefs, bool usesGlobalNets,
                     bool hasUWires) :
    impl(std::make_unique<Impl>(context, root, hierRefs, usesGlobalNets, hasUWires)) {
}

NetMerger::~NetMerger() = default;

void NetMerger::getSimulatedNetTypes(const NetSymbol& net,
                                     std::span<const InstanceSymbol* const> instancePath,
                                     SmallVectorBase<SimulatedNetRange>& results) const {
    impl->getSimulatedNetTypes(net, instancePath, results);
}

NodeId NetMerger::Impl::find(NodeId node) {
    while (nodes[node].parent != node) {
        nodes[node].parent = nodes[nodes[node].parent].parent;
        node = nodes[node].parent;
    }
    return node;
}

NodeId NetMerger::Impl::addNode(SpaceId space, uint64_t lo, uint64_t width, const ClassInfo& info) {
    const auto id = nodes.nextId();
    nodes.emplace_back(id, space, lo, width);
    classInfo.push_back(info);

    auto& list = spaces[space].nodes;
    list.insert(std::ranges::upper_bound(list, lo, {}, [&](NodeId n) { return nodes[n].lo; }), id);
    return id;
}

SpaceId NetMerger::Impl::netSpace(InstanceContext& ctx, const NetSymbol& net) {
    auto [it, inserted] = netSpaces.try_emplace({&ctx, &net}, NoSpace);
    if (!inserted)
        return it->second;

    const auto unit = getNetUnit(net.netType);
    if (auto width = net.getType().getSelectableWidth() / unit) {
        it->second = spaces.nextId();
        openSpaces.push_back(it->second);
        spaces.emplace_back(&net, width, unit, &ctx);
        addNode(it->second, 0, width, ClassInfo(net));
        if (net.getInitializer())
            addDriver(it->second, 0, width, {net.location, net.location + net.name.length()});
    }
    return it->second;
}

bool NetMerger::Impl::joinNodes(NodeId keep, NodeId other, bool isPort) {
    auto ra = find(keep);
    auto rb = find(other);
    if (ra == rb)
        return false;

    SLANG_ASSERT(nodes[ra].width == nodes[rb].width);
    nodes[rb].parent = ra;

    auto& to = classInfo[ra];
    auto& from = classInfo[rb];
    const bool conflict = to.combineType(from, isPort);
    to.viaInterconnect |= from.viaInterconnect;
    to.suppressed |= from.suppressed;
    if (!to.mixedReported.first)
        to.mixedReported = from.mixedReported;

    // Swapping the next pointers splices the two rings together.
    std::swap(nodes[ra].next, nodes[rb].next);
    return conflict;
}

size_t NetMerger::Impl::nodePos(const BitSpace& space, uint64_t bit) const {
    // Find the last node that starts at or before the given bit.
    auto it = std::ranges::upper_bound(space.nodes, bit, {}, [&](NodeId n) { return nodes[n].lo; });
    SLANG_ASSERT(it != space.nodes.begin());
    return size_t(it - space.nodes.begin()) - 1;
}

void NetMerger::Impl::cut(SpaceId spaceId, uint64_t bit) {
    if (spaceId == NoSpace)
        return;

    auto& space = spaces[spaceId];
    if (bit == 0 || bit >= space.width)
        return;

    const auto node = space.nodes[nodePos(space, bit)];
    const uint64_t offset = bit - nodes[node].lo;
    if (offset == 0)
        return;

    // Every member of the class gets split at the same offset. The upper halves
    // form a new class, which starts out with a copy of the old one's info.
    const auto root = find(node);
    const auto info = classInfo[root];

    NodeId first = NoNode, prev = NoNode;
    NodeId member = root;
    do {
        auto& m = nodes[member];
        SLANG_ASSERT(offset < m.width);
        const auto next = m.next;
        const auto upperWidth = std::exchange(m.width, offset) - offset;
        const auto id = addNode(m.space, m.lo + offset, upperWidth, info);

        if (first == NoNode) {
            first = id;
        }
        else {
            // Add it to the end of the new ring.
            nodes[id].parent = first;
            std::swap(nodes[id].next, nodes[prev].next);
        }

        prev = id;
        member = next;
    } while (member != root);
}

template<typename F>
void NetMerger::Impl::forEachPart(const BitSpan& span, F&& func) const {
    // Calls func(node, offset, width) for each node in the span, in order, where offset
    // is where the part starts within the node. Untracked spans don't have any nodes.
    if (span.space == NoSpace)
        return;

    auto& space = spaces[span.space];
    const uint64_t end = span.lo + span.width;
    for (size_t i = nodePos(space, span.lo); i < space.nodes.size(); i++) {
        auto n = space.nodes[i];
        auto& node = nodes[n];
        if (node.lo >= end)
            break;

        const uint64_t lo = std::max(node.lo, span.lo);
        const uint64_t hi = std::min(node.lo + node.width, end);
        func(n, lo - node.lo, hi - lo);
    }
}

template<typename F>
void NetMerger::Impl::align(std::span<const BitSpan> a, std::span<const BitSpan> b, F&& func) {
    auto nodeAt = [this](SpaceId space, uint64_t bit) {
        return space == NoSpace ? NoNode : spaces[space].nodes[nodePos(spaces[space], bit)];
    };

    // Walk both lists together, cutting the nodes on each side so that they line
    // up with the other.
    uint64_t offset = 0, usedA = 0, usedB = 0;
    for (size_t i = 0, j = 0; i < a.size() && j < b.size();) {
        auto& sa = a[i];
        auto& sb = b[j];
        const uint64_t bitA = sa.lo + usedA;
        const uint64_t bitB = sb.lo + usedB;

        // If both nodes are in the same class then cutting one also splits the
        // other, so make both cuts before looking up either one.
        cut(sa.space, bitA);
        cut(sb.space, bitB);
        auto na = nodeAt(sa.space, bitA);
        auto nb = nodeAt(sb.space, bitB);

        uint64_t width = std::min(sa.width - usedA, sb.width - usedB);
        if (na != NoNode)
            width = std::min(width, nodes[na].width);
        if (nb != NoNode)
            width = std::min(width, nodes[nb].width);

        SLANG_ASSERT(width > 0);
        cut(sa.space, bitA + width);
        cut(sb.space, bitB + width);

        func(NodeMatch(offset, width, na, nb, sa.net, sb.net));

        offset += width;
        usedA += width;
        usedB += width;
        if (usedA == sa.width) {
            i++;
            usedA = 0;
        }
        if (usedB == sb.width) {
            j++;
            usedB = 0;
        }
    }
}

// Gets the ports of a body, replacing each multi-port with the individual ports
// inside it, since that's how connections are made.
static void getFlatPorts(const InstanceBodySymbol& body, SmallVectorBase<const Symbol*>& ports) {
    for (auto port : body.getPortList()) {
        if (port->kind == SymbolKind::MultiPort)
            ports.append_range(port->as<MultiPortSymbol>().ports);
        else
            ports.push_back(port);
    }
}

const BodyPorts& NetMerger::Impl::getBodyPorts(const InstanceBodySymbol& body) {
    auto& slot = bodyPorts[&body];
    if (slot)
        return *slot;

    slot = std::make_unique<BodyPorts>();
    SmallVector<const Symbol*> flatPorts;
    getFlatPorts(body, flatPorts);

    EvalContext evalContext(body);
    for (auto port : flatPorts) {
        auto& pb = slot->ports.emplace_back();
        if (port->kind == SymbolKind::InterfacePort)
            continue;

        pb.port = &port->as<PortSymbol>();
        if (!collectPortSegments(*port, evalContext, pb.segments)) {
            // The interconnects in these can be unresolved in some instances and not
            // in others, and we want to report each one that is.
            slot->shareable = false;
            continue;
        }

        pb.valid = true;
        pb.width = getTotalWidth(pb.segments);

        // The same goes for interconnect ports.
        if (hasInterconnect(pb.segments))
            slot->shareable = false;
    }
    return *slot;
}

InstanceContext& NetMerger::Impl::newContext(const InstanceBodySymbol& body,
                                             const InstanceSymbol* instance,
                                             InstanceContext* parent, bool isShared) {
    auto& ctx = *contexts.emplace_back(std::make_unique<InstanceContext>());
    ctx.body = &body;
    ctx.instance = instance;
    ctx.parent = parent;
    ctx.isShared = isShared;
    return ctx;
}

InstanceContext* NetMerger::Impl::getChildContext(InstanceContext& parent,
                                                  const InstanceSymbol& original) {
    auto mapped = toWalkSymbol(original);
    if (!mapped)
        return nullptr;

    auto& instance = mapped->as<InstanceSymbol>();
    if (auto it = children.find({&parent, &instance}); it != children.end())
        return it->second.ctx->isShared ? nullptr : it->second.ctx;

    // The path may have been resolved for some other instance that shares this
    // body, in which case it can lead to instances that aren't in this body at
    // all.
    if (instance.body.flags.has(InstanceFlags::Uninstantiated) ||
        getContainingUnit(instance) != parent.body) {
        return nullptr;
    }

    auto& ctx = newContext(getWalkBody(instance), &instance, &parent, false);
    children[{&parent, &instance}].ctx = &ctx;
    return &ctx;
}

SpaceId NetMerger::Impl::resolveNet(InstanceContext& ctx, const NetSegment& seg) {
    // Gets the bit space for a segment's net, or NoSpace if we can't track it.
    if (!seg.net)
        return NoSpace;

    if (!seg.isHierarchical) {
        auto unit = getContainingUnit(*seg.net);
        if (unit == ctx.body)
            return netSpace(ctx, *seg.net);
        if (unit && unit->kind == SymbolKind::CompilationUnit)
            return netSpace(*globalCtx, *seg.net);
        return NoSpace;
    }

    auto& ref = getPathBase(*seg.expr).as<HierarchicalValueExpression>().ref;
    if (ref.isViaIfacePort()) {
        auto [target, sym] = resolveIfacePath(ctx, ref);
        auto net = sym ? getRefNet(*sym) : nullptr;
        return net ? netSpace(*target, *net) : NoSpace;
    }

    // Find the context for the body that contains the net. Check this context and
    // its ancestors first, and if it's not one of those then follow the path.
    auto walkSym = toWalkSymbol(*seg.net);
    if (!walkSym)
        return NoSpace;

    auto& net = walkSym->as<NetSymbol>();
    auto unit = getContainingUnit(net);
    if (unit && unit->kind == SymbolKind::CompilationUnit)
        return netSpace(*globalCtx, net);

    for (auto c = &ctx; c; c = c->parent) {
        if (c->body == unit)
            return netSpace(*c, net);
    }

    auto target = followPath(ctx, ref, ref.path.size());
    return target && target->body == unit ? netSpace(*target, net) : NoSpace;
}

InstanceContext* NetMerger::Impl::followPath(InstanceContext& ctx, const HierarchicalReference& ref,
                                             size_t end) {
    // Follows a hierarchical path up to element `end` and returns the context it
    // leads to. First find the last instance in the path that's this context, one of
    // its ancestors, a child of one of those, or a top-level instance, and go down
    // from there. If there isn't one then the path starts in this context.
    auto findStart = [&]() -> std::pair<InstanceContext*, size_t> {
        for (size_t i = ref.path.size(); i > 0; i--) {
            auto sym = ref.path[i - 1].symbol;
            if (sym->kind != SymbolKind::Instance)
                continue;

            auto walkSym = toWalkSymbol(*sym);
            if (!walkSym)
                continue;

            auto unit = getContainingUnit(*walkSym);
            for (auto a = &ctx; a; a = a->parent) {
                if (a->instance == walkSym)
                    return {a, i};
                if (a->body == unit)
                    return {a, i - 1};
            }

            if (auto it = topContexts.find(&walkSym->as<InstanceSymbol>()); it != topContexts.end())
                return {it->second, i};
        }
        return {&ctx, 0};
    };

    auto [f, i] = findStart();
    for (; i < end && f; i++) {
        if (auto sym = ref.path[i].symbol; sym->kind == SymbolKind::Instance)
            f = getChildContext(*f, sym->as<InstanceSymbol>());
    }
    return f;
}

std::pair<InstanceContext*, const Symbol*> NetMerger::Impl::resolveIfacePath(
    InstanceContext& ctx, const HierarchicalReference& ref) {
    // Follow the interface port connections up through the contexts, one at a
    // time, until we get to an interface instance. We can't use the ports'
    // resolved connections for this, because when several instances share a body
    // those are resolved for whichever one owns it.
    //
    // `path` leads from there to what we're looking for. Each connection adds
    // its own part to the front.
    SmallVector<HierarchicalReference::Element> path(ref.path.subspan(1));
    auto portName = ref.path[0].symbol->name;
    auto f = &ctx;
    const Symbol* start = nullptr;
    while (!start) {
        if (!f->instance || !f->parent)
            return {};

        auto port = f->instance->body.findPort(portName);
        if (!port || port->kind != SymbolKind::InterfacePort)
            return {};

        auto& ifacePort = port->as<InterfacePortSymbol>();
        auto conn = f->instance->getPortConnection(ifacePort);
        auto expr = conn ? conn->getExpression() : nullptr;
        if (!expr || expr->kind != ExpressionKind::ArbitrarySymbol)
            return {};

        auto& ase = expr->as<ArbitrarySymbolExpression>();
        auto& hier = ase.hierRef;
        translatePortSelects(ifacePort, *ase.symbol, path);
        f = f->parent;

        if (hier.isViaIfacePort()) {
            // This goes through one of the parent's own interface ports, so keep
            // going up.
            path.insert(path.begin(), hier.path.begin() + 1, hier.path.end());
            portName = hier.path[0].symbol->name;
            continue;
        }

        if (!hier.path.empty()) {
            // Follow the hierarchical name to the context that contains the
            // interface instance. If the path ends in a modport then the instance
            // is the element before it.
            size_t end = hier.path.size() - 1;
            if (end > 0 && hier.path[end].symbol->kind == SymbolKind::Modport)
                end--;

            f = followPath(*f, hier, end);
            if (!f)
                return {};
        }
        start = ase.symbol;
    }

    // Now walk down the path, entering the context of each instance along the
    // way. We don't follow the interface ports of other interfaces, since their
    // connections are resolved in some other context.
    auto sym = walkIfacePath(
        *start, path,
        [&](const InstanceSymbol& inst) -> const InstanceBodySymbol* {
            f = getChildContext(*f, inst);
            return f ? f->body : nullptr;
        },
        [](const InterfacePortSymbol&) {
            return std::pair<const Symbol*, const ModportSymbol*>();
        });
    return {sym ? f : nullptr, sym};
}

void NetMerger::Impl::resolveSegments(InstanceContext& ctx, std::span<const NetSegment> segments,
                                      uint64_t width, SmallVectorBase<BitSpan>& spans) {
    // Gets the spans for the first `width` bits of the segments, combining the ones
    // that are next to each other.
    for (auto& seg : segments) {
        const uint64_t count = std::min(seg.width, width);
        if (!count)
            continue;

        width -= count;
        const auto space = resolveNet(ctx, seg);
        SLANG_ASSERT(space == NoSpace || seg.offset + count <= spaces[space].width);

        if (!spans.empty()) {
            auto& last = spans.back();
            if (last.space == space && last.net == seg.net &&
                (space == NoSpace || last.lo + last.width == seg.offset)) {
                last.width += count;
                continue;
            }
        }
        spans.emplace_back(space, space == NoSpace ? 0 : seg.offset, count, seg.net);
    }
}

NetMerger::Impl::Impl(AnalysisContext& context, const RootSymbol& root,
                      std::span<const HierarchicalReference* const> hierRefs, bool usesGlobalNets,
                      bool hasUWires) :
    context(context), usesGlobalNets(usesGlobalNets), hasUWires(hasUWires) {

    // Find what can't be shared because of hierarchical references in the design.
    for (auto ref : hierRefs) {
        // Don't share the body where the path starts. That's the body that contains
        // the reference, or one of its ancestors if it's an upward reference. A path
        // through an interface port can lead to a different net in each instance.
        if (auto first = toWalkSymbol(*ref->path[0].symbol))
            unshared.insert(getContainingUnit(*first));

        // Every instance along the path needs its own context so that the
        // reference can see (and change) its nets.
        for (auto& elem : ref->path) {
            if (elem.symbol->kind == SymbolKind::Instance) {
                if (auto walkSym = toWalkSymbol(*elem.symbol))
                    unshared.insert(walkSym);
            }
        }
    }

    // Nets declared in packages and compilation units are shared by the whole design.
    globalCtx = contexts.emplace_back(std::make_unique<InstanceContext>()).get();

    // Create all of the top-level contexts first, since hierarchical references
    // can reach into any of them.
    SmallVector<InstanceContext*> tops;
    for (auto inst : root.topInstances) {
        if (inst->body.flags.has(InstanceFlags::Uninstantiated))
            continue;

        auto& ctx = newContext(getWalkBody(*inst), inst, nullptr, false);
        topContexts[inst] = &ctx;
        tops.push_back(&ctx);
    }

    for (auto ctx : tops) {
        // The interconnect ports of a top-level module would get resolved by
        // whatever instantiates it in a larger design, so don't complain about
        // them here.
        for (auto& port : getBodyPorts(*ctx->body).ports)
            suppressInterconnects(*ctx, port.segments);

        visitBody(*ctx);
    }

    splitAtDrivers();
    checkUWireDrivers();
    reportUnresolvedInterconnects();

    // Point every node right at its root, so that queries don't need to call find.
    for (auto& node : nodes)
        node.parent = find(node.parent);
}

void NetMerger::Impl::visitBody(InstanceContext& ctx) {
    if (hasUWires) {
        for (auto& bp : getBodyPorts(*ctx.body).ports) {
            if (!bp.port || bp.port->direction != ArgumentDirection::In)
                continue;

            const SourceRange range{bp.port->location, bp.port->location + bp.port->name.length()};
            for (auto& seg : bp.segments)
                addDriver(resolveNet(ctx, seg), seg.offset, seg.width, range, /* isMerge */ true);
        }
    }

    // It's an error to put an interconnect in a port concatenation, so nothing gets
    // connected to it. Don't report it as unresolved too.
    EvalContext evalContext(*ctx.body);
    for (auto port : ctx.body->getPortList()) {
        if (port->kind == SymbolKind::MultiPort) {
            SmallVector<NetSegment> segs;
            for (auto inner : port->as<MultiPortSymbol>().ports)
                collectPortSegments(*inner, evalContext, segs);
            suppressInterconnects(ctx, segs);
        }
    }

    visitMembers(ctx, *ctx.body);
}

void NetMerger::Impl::visitMembers(InstanceContext& ctx, const Scope& scope) {
    for (auto& member : scope.members()) {
        switch (member.kind) {
            case SymbolKind::Instance:
                visitInstance(ctx, member.as<InstanceSymbol>());
                break;
            case SymbolKind::InstanceArray:
                visitMembers(ctx, member.as<InstanceArraySymbol>());
                break;
            case SymbolKind::GenerateBlock:
                if (!member.as<GenerateBlockSymbol>().isUninstantiated)
                    visitMembers(ctx, member.as<GenerateBlockSymbol>());
                break;
            case SymbolKind::GenerateBlockArray:
                if (member.as<GenerateBlockArraySymbol>().valid)
                    visitMembers(ctx, member.as<GenerateBlockArraySymbol>());
                break;
            case SymbolKind::NetAlias:
                visitAlias(ctx, member.as<NetAliasSymbol>());
                break;
            case SymbolKind::PrimitiveInstance: {
                EvalContext evalContext(member);
                for (auto expr : member.as<PrimitiveInstanceSymbol>().getPortConnections()) {
                    if (expr->kind == ExpressionKind::Assignment)
                        addDrivers(ctx, *expr, member);

                    SmallVector<NetSegment> segs;
                    if (!collectNetSegments(*expr, evalContext, segs)) {
                        suppressUntracked(ctx, *expr);
                        continue;
                    }

                    // Connecting an interconnect to a primitive resolves it to a scalar
                    // wire. Terminals are always a single bit.
                    forEachClass(ctx, segs, 1, [&](ClassInfo& info) {
                        if (info.type->netKind == NetType::Interconnect)
                            info.type = &scope.getCompilation().getWireNetType();
                    });
                }
                break;
            }
            case SymbolKind::UninstantiatedDef:
                // We don't know what's inside an unknown module, so any interconnects
                // connected to it might get resolved there.
                for (auto conn : member.as<UninstantiatedDefSymbol>().getPortConnections()) {
                    if (conn && conn->kind == AssertionExprKind::Simple)
                        suppressUntracked(ctx, conn->as<SimpleAssertionExpr>().expr);
                }
                break;
            case SymbolKind::ContinuousAssign: {
                auto& expr = member.as<ContinuousAssignSymbol>().getAssignment();
                if (expr.kind == ExpressionKind::Assignment)
                    addDrivers(ctx, expr, member);
                break;
            }
            case SymbolKind::ClockingBlock:
                for (auto& var : member.as<ClockingBlockSymbol>().membersOfType<ClockVarSymbol>()) {
                    auto expr = var.getInitializer();
                    if (expr && var.direction != ArgumentDirection::In)
                        addDrivers(ctx, *expr, member);
                }
                break;
            case SymbolKind::CheckerInstance:
                for (auto& conn : member.as<CheckerInstanceSymbol>().getPortConnections()) {
                    // Only the output ports have formal arguments.
                    if (conn.formal.kind == SymbolKind::FormalArgument) {
                        auto expr = std::get_if<const Expression*>(&conn.actual);
                        if (expr && *expr)
                            addDrivers(ctx, **expr, member);
                    }
                }
                break;
            case SymbolKind::Net: {
                // Create a space for every interconnect net, so that we report
                // the ones that never get connected to anything. If the type is
                // an error then that's already been reported.
                auto& net = member.as<NetSymbol>();
                if (net.netType.netKind == NetType::Interconnect && !net.getType().isError())
                    netSpace(ctx, net);
                break;
            }
            default:
                break;
        }
    }
}

void NetMerger::Impl::visitInstance(InstanceContext& ctx, const InstanceSymbol& instance) {
    if (instance.body.flags.has(InstanceFlags::Uninstantiated))
        return;

    auto& body = getWalkBody(instance);

    // There may already be a context if a hierarchical reference needed it.
    ChildLink link;
    if (auto it = children.find({&ctx, &instance}); it != children.end()) {
        link = it->second;
    }
    else {
        // Don't share the body if its nets can be reached without going through its
        // ports, or if it uses nets outside of it. That covers interfaces, instances
        // named in hierarchical references, and bodies with upward references. Nets
        // in packages and compilation units have the same problem, but they're rare,
        // so we just don't share anything if they're used.
        const bool canShare = body.getDefinition().definitionKind != DefinitionKind::Interface &&
                              !usesGlobalNets && !unshared.contains(&instance) &&
                              !unshared.contains(&body) &&
                              !body.getCompilation().hasUpwardReferences(body) &&
                              getBodyPorts(body).shareable;
        if (canShare) {
            auto& shared = getSharedContext(instance, body);
            link.ctx = &shared;

            // Add a stand-in for the nets that are connected to the body's ports.
            if (shared.standInWidth) {
                link.standIn = spaces.nextId();
                openSpaces.push_back(link.standIn);
                spaces.emplace_back(nullptr, shared.standInWidth, 1u, &ctx).standInFor = &shared;
                for (auto root : shared.portClasses) {
                    auto info = classInfo[root];
                    const auto pos = std::exchange(info.standInPos, NoPos);
                    addNode(link.standIn, pos, nodes[root].width, info);
                }
            }
        }
        else {
            link.ctx = &newContext(body, &instance, &ctx, false);
        }
        children[{&ctx, &instance}] = link;
    }

    if (!link.ctx->isShared)
        visitBody(*link.ctx);

    connectPorts(ctx, instance, body, link);
}

InstanceContext& NetMerger::Impl::getSharedContext(const InstanceSymbol& instance,
                                                   const InstanceBodySymbol& body) {
    if (auto it = sharedContexts.find(&body); it != sharedContexts.end())
        return *it->second;

    auto& ctx = newContext(body, &instance, nullptr, true);
    sharedContexts[&body] = &ctx;

    auto outerSpaces = std::exchange(openSpaces, {});
    auto outerDrivers = std::exchange(openDrivers, {});
    visitBody(ctx);
    for (auto& pb : getBodyPorts(body).ports) {
        auto& spans = ctx.portSpans.emplace_back();
        resolveSegments(ctx, pb.segments, pb.width, spans);

        for (auto& span : spans) {
            cut(span.space, span.lo);
            cut(span.space, span.lo + span.width);
        }
    }
    splitAtDrivers();

    // Nothing in the body can change now, so work out which classes are connected to
    // the ports, and switch the port bits over to their positions in a stand-in.
    for (auto& spans : ctx.portSpans) {
        SmallVector<BitSpan, 2> result;
        for (auto& span : spans) {
            if (span.space == NoSpace) {
                result.push_back(span);
                continue;
            }

            forEachPart(span, [&](NodeId node, uint64_t, uint64_t width) {
                auto root = find(node);
                auto& pos = classInfo[root].standInPos;
                if (pos == NoPos) {
                    pos = ctx.standInWidth;
                    ctx.standInWidth += width;
                    ctx.portClasses.push_back(root);
                }
                result.emplace_back(span.space, pos, width, span.net);
            });
        }
        spans = std::move(result);
    }

    checkUWireDrivers();
    openSpaces = std::move(outerSpaces);
    openDrivers = std::move(outerDrivers);
    return ctx;
}

// Whether a port connection merges the nets on each side. If only one side has a
// user-defined nettype then it's a continuous assignment instead [23.3.3]. Interconnects
// are different, since they take on the type of the other side.
static bool canMerge(const NetSymbol* internal, const NetSymbol* external) {
    if (!internal || !external)
        return false;

    const auto in = canonical(internal->netType).netKind;
    const auto ex = canonical(external->netType).netKind;
    return (in == NetType::UserDefined) == (ex == NetType::UserDefined) ||
           in == NetType::Interconnect || ex == NetType::Interconnect;
}

void NetMerger::Impl::connectPorts(InstanceContext& ctx, const InstanceSymbol& instance,
                                   const InstanceBodySymbol& body, const ChildLink& link) {
    auto& child = *link.ctx;
    auto& ports = getBodyPorts(body);
    SmallVector<const Symbol*> instPorts;
    getFlatPorts(instance.body, instPorts);

    EvalContext evalContext(instance);
    size_t nextPort = 0;
    for (auto connPtr : instance.getPortConnections()) {
        // Find the port in the canonical body that matches this connection.
        // They're in the same order except for multi-ports, which are reversed, so
        // try the next one first.
        auto& conn = *connPtr;
        size_t portIndex = nextPort;
        if (portIndex >= instPorts.size() || instPorts[portIndex] != &conn.port) {
            auto portIt = std::ranges::find(instPorts, &conn.port);
            if (portIt == instPorts.end())
                continue;
            portIndex = size_t(portIt - instPorts.begin());
        }

        nextPort = portIndex + 1;
        if (portIndex >= ports.ports.size())
            continue;

        auto& pb = ports.ports[portIndex];

        // If we can't track one side then don't complain that the interconnects on
        // the other side are unresolved.
        auto expr = conn.getExpression();
        const bool isOutput = pb.port && pb.port->direction == ArgumentDirection::Out;
        if (!pb.valid) {
            if (expr) {
                suppressUntracked(ctx, *expr);
                if (isOutput)
                    addDrivers(ctx, *expr, instance);
            }
            if (pb.port)
                suppressUntracked(child, *pb.port->getInternalExpr());
            continue;
        }

        if (!expr)
            continue;

        SmallVector<NetSegment> extSegs;
        bool canTrack = !expr->bad() && collectNetSegments(*expr, evalContext, extSegs);

        // An interconnect array whose elements don't have the same width as the other
        // side's is reported elsewhere. The bits don't line up so don't join them.
        const uint64_t extWidth = getTotalWidth(extSegs);
        uint64_t width = std::min(extWidth, pb.width);
        if (extWidth != pb.width && (hasInterconnect(extSegs) || hasInterconnect(pb.segments)) &&
            (conn.port.as<PortSymbol>().getType().isUnpackedArray() ||
             expr->unwrapImplicitConversions().type->isUnpackedArray())) {
            canTrack = false;
        }

        if (!canTrack) {
            suppressUntracked(ctx, *expr);
            suppressInterconnects(child, pb.segments);
            if (isOutput)
                addDrivers(ctx, *expr, instance);
            continue;
        }

        // An output port drives whatever it doesn't merge with, like the bits that
        // go past the end of the port or that line up with a variable inside.
        if (isOutput && hasUWires) {
            forEachOverlap(
                extSegs, pb.segments,
                [&](const NetSegment& ext, const NetSegment* in, uint64_t offset, uint64_t count) {
                    if (ext.net) {
                        addDriver(resolveNet(ctx, ext), ext.offset + offset, count,
                                  ext.expr->sourceRange, in && canMerge(in->net, ext.net));
                    }
                    else if (offset == 0) {
                        addDrivers(ctx, *ext.expr, instance);
                    }
                    return true;
                });
        }

        // Something that isn't a net resolves the whole interconnect port to a wire,
        // even if it's not wide enough to cover all of it.
        if (extWidth < pb.width && hasInterconnect(pb.segments) &&
            std::ranges::any_of(extSegs, [](auto& seg) { return !seg.net; })) {
            extSegs.push_back({nullptr, expr, 0, pb.width - extWidth});
            width = pb.width;
        }

        SmallVector<BitSpan> extSpans, intSpans;
        resolveSegments(ctx, extSegs, width, extSpans);
        if (child.isShared) {
            for (auto span : child.portSpans[portIndex]) {
                if (span.space != NoSpace)
                    span.space = link.standIn;
                intSpans.push_back(span);
            }
        }
        else {
            resolveSegments(child, pb.segments, width, intSpans);
        }

        SmallVector<ConflictRange> conflicts;
        align(extSpans, intSpans, [&](const NodeMatch& match) {
            auto e = match.a;
            auto in = match.b;
            auto intNet = match.netB;
            auto extNet = match.netA;

            if (e == NoNode || !canMerge(intNet, extNet)) {
                // Don't merge these. If an interconnect port is connected to
                // something that isn't a net, that gets reported elsewhere and we
                // just treat it as a wire.
                if (in != NoNode) {
                    auto& info = classInfo[find(in)];
                    if (info.type->netKind == NetType::Interconnect)
                        info.type = &body.getCompilation().getWireNetType();
                }
                return;
            }

            // The internal net may already be collapsed with others, through
            // another port or a hierarchical reference, so start with the type of
            // its class instead of its own type.
            auto& extInfo = classInfo[find(e)];
            const auto intInfo = in != NoNode ? classInfo[find(in)] : ClassInfo(*intNet);
            auto& ti = *intInfo.type;
            auto& te = *extInfo.type;

            const uint64_t lo = match.offset;
            const uint64_t hi = match.offset + match.width - 1;

            // A user-defined nettype can only be joined with a net of the same
            // nettype. Direct connections are checked elsewhere, so here we only
            // look for ones made through an interconnect. Don't report it if
            // these are the same two types that we last reported for the class.
            const bool viaIc = extInfo.viaInterconnect || intInfo.viaInterconnect;
            const MixedPair mixed = std::less<>()(&ti, &te) ? MixedPair(&ti, &te)
                                                            : MixedPair(&te, &ti);
            const bool mixedReported = extInfo.mixedReported == mixed ||
                                       intInfo.mixedReported == mixed;
            if (viaIc && !mixedReported && (!ti.isBuiltIn() || !te.isBuiltIn()) && &ti != &te &&
                ti.netKind != NetType::Interconnect && te.netKind != NetType::Interconnect) {
                if (reportedDiags.insert({&conn, lo, hi, &te, &ti}).second) {
                    auto& diag = context.addDiag(instance, diag::InterconnectMixedNetTypes,
                                                 expr->sourceRange);
                    diag << te.name << ti.name;
                    diag.addNote(diag::NoteDeclarationHere, extInfo.dominating->location);
                }
                extInfo.mixedReported = mixed;
            }

            // If there's no internal node to join then just update the type.
            const bool conflict = in != NoNode ? joinNodes(e, in, /* isPort */ true)
                                               : extInfo.combineType(intInfo, /* isPort */ true);

            // Don't report a conflict if the internal type matches the declared
            // type of the external net. That means the external type was changed
            // by some other connection, and we already reported it there.
            auto& extDeclared = canonical(extNet->netType);
            if (conflict && &ti != &extDeclared) {
                bool declaredConflict;
                NetType::getSimulatedNetType(canonical(intNet->netType), extDeclared,
                                             declaredConflict);
                if (!conflicts.empty() && conflicts.back().hi + 1 == lo &&
                    conflicts.back().internal == &ti && conflicts.back().external == &te) {
                    conflicts.back().hi = hi;
                    conflicts.back().declaredConflict &= declaredConflict;
                }
                else {
                    conflicts.emplace_back(lo, hi, &ti, &te, declaredConflict);
                }
            }
        });

        reportConnection(instance, conn, *expr, extWidth, conflicts);
    }
}

void NetMerger::Impl::reportConnection(const InstanceSymbol& instance, const PortConnection& conn,
                                       const Expression& expr, uint64_t extWidth,
                                       std::span<const ConflictRange> conflicts) {
    for (auto [lo, hi, internal, external, declaredConflict] : conflicts) {
        if (!reportedDiags.insert({&conn, lo, hi, external, internal}).second)
            continue;

        Diagnostic* diag;
        if (lo == 0 && hi + 1 == extWidth) {
            // An implicit named connection between nets with dissimilar declared
            // types is an error, where an explicit one would only be a warning
            // [23.3.2.3].
            auto code = conn.isImplicit && declaredConflict ? diag::ImplicitConnNetInconsistent
                                                            : diag::NetInconsistent;
            diag = &context.addDiag(instance, code, expr.sourceRange);
            *diag << external->name << internal->name;
        }
        else {
            // If the connection is a plain vector then use its own indices for
            // the bits. Otherwise just count up from the LSB.
            int64_t hiIndex = int64_t(hi), loIndex = int64_t(lo);
            auto& type = *expr.unwrapImplicitConversions().type;
            if (type.isSimpleBitVector() && type.getBitWidth() == extWidth) {
                auto range = type.getFixedRange();
                auto index = [&](uint64_t offset) {
                    return range.isDescending() ? int64_t(range.right) + int64_t(offset)
                                                : int64_t(range.right) - int64_t(offset);
                };
                hiIndex = index(hi);
                loIndex = index(lo);
            }

            diag = &context.addDiag(instance, diag::NetRangeInconsistent, expr.sourceRange);
            *diag << external->name << hiIndex << loIndex << internal->name;
        }

        diag->addNote(diag::NoteDeclarationHere, conn.port.location);
    }
}

void NetMerger::Impl::visitAlias(InstanceContext& ctx, const NetAliasSymbol& alias) {
    auto refs = alias.getNetReferences();
    if (refs.size() < 2)
        return;

    // Hierarchical references aren't allowed in an alias unless they go through
    // an interface port. That's already been reported, so don't join anything.
    EvalContext evalContext(alias);
    SmallVector<NetSegment> firstSegs;
    if (std::ranges::any_of(refs, [](auto ref) { return ref->hasHierarchicalReference(); }) ||
        !collectNetSegments(*refs[0], evalContext, firstSegs)) {
        for (auto ref : refs)
            suppressUntracked(ctx, *ref);
        return;
    }

    auto declaredType = [](std::span<const NetSegment> ss) -> const NetType* {
        for (auto& seg : ss) {
            if (seg.net)
                return &seg.net->netType;
        }
        return nullptr;
    };
    const auto firstType = declaredType(firstSegs);
    const uint64_t firstWidth = getTotalWidth(firstSegs);

    for (size_t k = 1; k < refs.size(); k++) {
        SmallVector<NetSegment> segs;
        bool canJoin = collectNetSegments(*refs[k], evalContext, segs);

        // It's already an error for the nets to have different declared types.
        // Don't join them, since that would just lead to more errors.
        auto type = declaredType(segs);
        if (firstType && type && firstType != type)
            canJoin = false;

        // It's an error if the widths don't match, so don't complain about any bits
        // that are left over.
        const uint64_t otherWidth = getTotalWidth(segs);
        if (!canJoin || firstWidth != otherWidth) {
            suppressUntracked(ctx, *refs[0]);
            suppressUntracked(ctx, *refs[k]);
        }

        if (!canJoin)
            continue;

        const uint64_t width = std::min(firstWidth, otherWidth);
        SmallVector<BitSpan> spans, firstPart;
        resolveSegments(ctx, segs, width, spans);
        resolveSegments(ctx, firstSegs, width, firstPart);

        align(firstPart, spans, [&](const NodeMatch& p) {
            if (p.a == NoNode || p.b == NoNode)
                return;

            // If the types conflict then the net on the right wins, which matches
            // what other tools do.
            auto& leftType = *classInfo[find(p.a)].type;
            auto& rightType = *classInfo[find(p.b)].type;
            if (joinNodes(p.b, p.a) && reportedAliases.insert(&alias).second) {
                auto& diag = context.addDiag(alias, diag::NetAliasInconsistent,
                                             refs[k]->sourceRange);
                diag << leftType.name << rightType.name;
            }
        });
    }
}

void NetMerger::Impl::addDriver(SpaceId spaceId, uint64_t lo, uint64_t width, SourceRange range,
                                bool isMerge) {
    if (hasUWires && spaceId != NoSpace && (!isMerge || spaces[spaceId].isKind(NetType::UWire)))
        openDrivers.emplace_back(spaceId, lo, width, range, isMerge);
}

void NetMerger::Impl::addDrivers(InstanceContext& ctx, const Expression& expr,
                                 const Symbol& containingSymbol) {
    // Adds drivers for all of the nets that are assigned to by the given expression.
    if (!hasUWires || expr.bad())
        return;

    EvalContext evalContext(containingSymbol);
    auto addPath = [&](InstanceContext& target, const ValuePath& path, SourceRange range,
                       auto& self) -> void {
        auto symbol = path.lsp ? path.rootSymbol() : nullptr;
        if (!symbol)
            return;

        const bool isHierarchical = path.rootExpr->kind == ExpressionKind::HierarchicalValue;
        if (auto net = getRefNet(*symbol)) {
            if (&target != &ctx) {
                // This came from a modport, which might be in some other copy of the body.
                auto walkNet = toWalkSymbol(*net);
                if (!walkNet)
                    return;
                net = &walkNet->as<NetSymbol>();
            }

            const uint64_t unit = getNetUnit(net->netType);
            const uint64_t lo = path.lspBounds.first / unit;
            const uint64_t hi = path.lspBounds.second / unit;
            const NetSegment seg{net, path.lsp, lo, hi - lo + 1, isHierarchical};
            addDriver(resolveNet(target, seg), lo, seg.width, range);
        }
        else if (isExplicitModportPort(*symbol) && isHierarchical) {
            // This has an explicit expression, so drive the nets that it names
            // inside of the interface. The last part of the path is the modport port.
            auto ref = path.rootExpr->as<HierarchicalValueExpression>().ref;
            ref.path = ref.path.first(ref.path.size() - 1);

            auto [parent, iface] = resolveIfacePath(target, ref);
            if (!iface || iface->kind != SymbolKind::Instance)
                return;

            if (auto inner = getChildContext(*parent, iface->as<InstanceSymbol>())) {
                path.expandIndirectRefs(context.alloc, evalContext,
                                        [&](const ValuePath& p) { self(*inner, p, range, self); });
            }
        }
    };

    auto& target = expr.kind == ExpressionKind::Assignment ? expr.as<AssignmentExpression>().left()
                                                           : expr;
    ValuePath::visitPaths(
        target, evalContext,
        [&](const ValuePath& path) { addPath(ctx, path, path.fullExpr->sourceRange, addPath); },
        /* skipSelectors */ true);
}

void NetMerger::Impl::suppressUntracked(InstanceContext& ctx, const Expression& expr) {
    // If we can't track a connection, because it has a dynamic select or an error
    // for example, then we don't know whether its interconnects get resolved.
    // Don't report them.
    auto suppress = [&](const Expression& ref, const NetSymbol& net) {
        SmallVector<NetSegment> segs;
        addWholeNet(net, &ref, ref.kind == ExpressionKind::HierarchicalValue, segs);
        suppressInterconnects(ctx, segs);
    };
    InterconnectRefVisitor visitor(suppress);
    expr.visit(visitor);
}

void NetMerger::Impl::suppressInterconnects(InstanceContext& ctx,
                                            std::span<const NetSegment> segments) {
    for (auto& seg : segments) {
        if (!seg.isInterconnect())
            continue;

        forEachClass(ctx, {&seg, 1}, seg.width, [](ClassInfo& info) { info.suppressed = true; });
    }
}

template<typename F>
void NetMerger::Impl::forEachClass(InstanceContext& ctx, std::span<const NetSegment> segments,
                                   uint64_t width, F&& func) {
    // Calls func(info) for the class of each node in the first `width` bits.
    SmallVector<BitSpan> spans;
    resolveSegments(ctx, segments, width, spans);

    for (auto& span : spans) {
        cut(span.space, span.lo);
        cut(span.space, span.lo + span.width);
    }

    for (auto& span : spans)
        forEachPart(span, [&](NodeId node, uint64_t, uint64_t) { func(classInfo[find(node)]); });
}

static const Symbol& getDiagSymbol(const BitSpace& space) {
    // The symbols we walk belong to whichever instance owns the body. For any other instance
    // that would show the wrong path, so report on that instance's own body. If the net is
    // inside of a shared body then report on that, which covers all of its instances.
    const Symbol* result = space.net;
    for (auto ctx = space.ctx; ctx && ctx->instance; ctx = ctx->parent) {
        if (ctx->isShared)
            return *ctx->body;

        if (ctx == space.ctx || &ctx->instance->body != ctx->body)
            result = &ctx->instance->body;
    }
    return *result;
}

void NetMerger::Impl::reportUnresolvedInterconnects() {
    // Report each unresolved class once, on the net that has its root node. Each net
    // is only reported once too, even if several instances share it.
    flat_hash_set<const NetSymbol*> reported;
    for (auto& space : spaces) {
        if (!space.isKind(NetType::Interconnect))
            continue;

        auto isResolved = [&](NodeId node) {
            return classInfo[find(node)].type->netKind != NetType::Interconnect;
        };
        auto shouldReport = [&](NodeId node) {
            return find(node) == node && !isResolved(node) && !classInfo[node].suppressed;
        };

        auto& net = *space.net;
        if (std::ranges::none_of(space.nodes, shouldReport) || !reported.insert(&net).second)
            continue;

        auto code = std::ranges::any_of(space.nodes, isResolved) ? diag::UnresolvedInterconnectBits
                                                                 : diag::UnresolvedInterconnect;

        context.addDiag(getDiagSymbol(space), code, net.location) << net.name;
    }
}

void NetMerger::Impl::splitAtDrivers() {
    // Split nodes at the bounds of each driver, so that a driver covers either
    // all of a node or none of it.
    for (auto& driver : openDrivers) {
        cut(driver.space, driver.lo);
        cut(driver.space, driver.lo + driver.width);
    }
}

// Gets the path to a symbol from the instance that contains it, including any
// generate blocks and instance arrays. This is the same for every instance
// that shares the body.
static std::string getLocalPath(const Symbol& symbol) {
    auto path = symbol.getHierarchicalPath();
    auto scope = symbol.getParentScope();
    if (auto body = scope ? scope->getContainingInstance() : nullptr) {
        if (auto pi = body->parentInstance) {
            auto parentPath = pi->getHierarchicalPath();
            if (path.starts_with(parentPath))
                return path.substr(parentPath.size());
        }
    }
    return "." + std::string(symbol.name);
}

static std::string getContextPath(const InstanceContext& ctx) {
    // The parent's body may be shared by many instances, so we can't just ask this
    // instance for its path. Build it from the path of the parent's context instead.
    // For a shared body start with the name of the module, so that we don't single out
    // one of its instances.
    if (ctx.isShared)
        return std::string(ctx.body->getDefinition().name);

    if (!ctx.parent)
        return ctx.instance->getHierarchicalPath();

    return getContextPath(*ctx.parent) + getLocalPath(*ctx.instance);
}

void NetMerger::Impl::checkUWireDrivers() {
    if (!hasUWires)
        return;

    // Gets the drivers for the node's class, or null if we don't need them because there's
    // no uwire in the class, and it isn't connected to a port that could lead to one.
    auto getClassDrivers = [&](NodeId node) -> ClassDrivers* {
        auto root = find(node);
        auto& info = classInfo[root];
        if (info.type->netKind != NetType::UWire && info.standInPos == NoPos)
            return nullptr;
        return &classDrivers[root];
    };

    // If something drives several bits that are joined together then each of those counts
    // as a separate driver.
    flat_hash_set<NodeId> drivenUWires;
    for (auto& driver : openDrivers) {
        auto& space = spaces[driver.space];
        const bool isUWire = space.isKind(NetType::UWire);
        const BitSpan span(driver.space, driver.lo, driver.width, space.net);
        forEachPart(span, [&](NodeId node, uint64_t, uint64_t) {
            auto drivers = getClassDrivers(node);
            if (!drivers)
                return;

            if (!driver.isMerge)
                drivers->add(space.net, driver.range);

            if (isUWire && !drivenUWires.insert(node).second)
                drivers->alreadyReported = true;
        });
    }

    // Add the drivers from inside of shared bodies. Each instance has its own copy.
    for (auto t : openSpaces) {
        if (!spaces[t].standInFor)
            continue;

        for (auto inner : spaces[t].standInFor->portClasses) {
            auto it = classDrivers.find(inner);
            if (it == classDrivers.end())
                continue;

            const auto innerDrivers = it->second;
            const BitSpan span(t, classInfo[inner].standInPos, nodes[inner].width, nullptr);
            forEachPart(span, [&](NodeId node, uint64_t, uint64_t) {
                if (auto drivers = getClassDrivers(node)) {
                    for (auto& [net, range] : innerDrivers.drivers)
                        drivers->add(net, range);
                    drivers->alreadyReported |= innerDrivers.alreadyReported;
                }
            });
        }
    }

    // If a class is connected to a port of a shared body then it gets checked in the
    // contexts that instantiate it instead. This goes through the nodes in order of
    // their bit spaces, which is the order we first saw each net.
    flat_hash_set<std::tuple<SourceLocation, SourceLocation, const NetSymbol*, std::string>>
        reported;
    for (auto t : openSpaces) {
        for (auto node : spaces[t].nodes) {
            auto root = find(node);
            auto& info = classInfo[root];
            if (info.type->netKind != NetType::UWire || info.standInPos != NoPos)
                continue;

            auto it = classDrivers.find(root);
            if (it == classDrivers.end() || it->second.drivers.size() < 2 ||
                it->second.alreadyReported) {
                continue;
            }

            // Erase the drivers so that we don't check them again for the other nodes
            // in the class.
            auto [firstNet, firstRange] = it->second.drivers[0];
            auto [secondNet, secondRange] = it->second.drivers[1];
            classDrivers.erase(it);

            // Find the uwire in the class, or if it's inside of a shared body then use some other
            // net that's connected to it, to show which instance has the problem. There might not
            // be one, if the body's port isn't connected to anything.
            auto uwire = info.dominating;
            auto shown = NoNode;
            auto curr = root;
            do {
                auto net = spaces[nodes[curr].space].net;
                if (net == uwire || (net && shown == NoNode))
                    shown = curr;

                if (net == uwire)
                    break;
                curr = nodes[curr].next;
            } while (curr != root);

            auto shownNet = uwire;
            const Symbol* symbol = secondNet;
            std::string path(uwire->name);
            if (shown != NoNode) {
                auto& n = nodes[shown];
                auto& space = spaces[n.space];
                shownNet = space.net;
                symbol = &getDiagSymbol(space);
                path = space.ctx == globalCtx
                           ? shownNet->getHierarchicalPath()
                           : getContextPath(*space.ctx) + getLocalPath(*shownNet);

                // If the class only has some of the net's bits then describe them using
                // the net's own indices. If a single select can't cover them then just
                // give the range of bits.
                if (n.width != space.width) {
                    const BitRange range{n.lo * space.unit, (n.lo + n.width) * space.unit - 1};
                    SmallVector<std::string, 2> names;
                    if (describeBits(shownNet->getType(), {&range, 1}, "", names, 1) &&
                        !names[0].empty()) {
                        path += names[0];
                    }
                    else if (range.first == range.second) {
                        path += fmt::format(" (bits {})", range.first);
                    }
                    else {
                        path += fmt::format(" (bits {}:{})", range.second, range.first);
                    }
                }
            }

            // Several classes can have the same two drivers, so make sure we don't report them
            // again for each one.
            if (!reported.emplace(firstRange.start(), secondRange.start(), shownNet, path).second)
                continue;

            Diagnostic* diag;
            if (shownNet == uwire && uwire == secondNet) {
                diag = &context.addDiag(*symbol, diag::MergedUWireDriversOwn, secondRange);
                *diag << path;
            }
            else {
                diag = &context.addDiag(*symbol, diag::MergedUWireDrivers, secondRange);
                if (shownNet == uwire)
                    *diag << secondNet->name << path;
                else
                    *diag << path << uwire->name;
            }

            diag->addNote(diag::NoteDrivenHere, firstRange);
            if (shownNet != uwire)
                diag->addNote(diag::NoteNamedDeclaredHere, shownNet->location) << shownNet->name;
            if (uwire != secondNet)
                diag->addNote(diag::NoteNamedDeclaredHere, uwire->location) << uwire->name;
        }
    }
}

void NetMerger::getDeclaredNetTypes(const NetSymbol& net,
                                    SmallVectorBase<SimulatedNetRange>& results) {
    const uint64_t width = net.getType().getSelectableWidth();
    results.push_back({{0, width ? width - 1 : 0}, &canonical(net.netType), nullptr});
}

void NetMerger::Impl::getSimulatedNetTypes(const NetSymbol& net,
                                           std::span<const InstanceSymbol* const> instancePath,
                                           SmallVectorBase<SimulatedNetRange>& results) const {
    auto declared = [&] { getDeclaredNetTypes(net, results); };

    // Build the instance path if the caller didn't provide one.
    SmallVector<const InstanceSymbol*> pathBuf;
    if (instancePath.empty()) {
        auto unit = getContainingUnit(net);
        while (unit && unit->kind == SymbolKind::InstanceBody) {
            auto inst = unit->as<InstanceBodySymbol>().parentInstance;
            if (!inst)
                break;

            pathBuf.push_back(inst);
            unit = getContainingUnit(*inst);
        }
        std::ranges::reverse(pathBuf);
        instancePath = pathBuf;
    }

    // Find the link for each step of the path.
    SmallVector<ChildLink> path;
    if (instancePath.empty()) {
        if (getContainingUnit(net)->kind != SymbolKind::CompilationUnit)
            return declared();
        path.push_back({globalCtx});
    }
    else {
        auto it = topContexts.find(instancePath[0]);
        if (it == topContexts.end())
            return declared();

        path.push_back({it->second});
        for (auto inst : instancePath.subspan(1)) {
            // The path (and the net) might have symbols from an instance's own
            // copy of a body, when we walked a different copy.
            auto link = children.find({path.back().ctx, toWalkSymbol(*inst)});
            if (link == children.end())
                return declared();
            path.push_back(link->second);
        }
    }

    auto walkNet = toWalkSymbol(net);
    if (!walkNet)
        return declared();

    auto it = netSpaces.find({path.back().ctx, &walkNet->as<NetSymbol>()});
    if (it == netSpaces.end() || it->second == NoSpace)
        return declared();

    auto& space = spaces[it->second];
    uint64_t pos = 0;
    auto addRange = [&](uint64_t width, const NetType& type, const NetSymbol* dom) {
        // Nodes are measured in the net's units, but the results are in bits.
        width *= space.unit;

        // Only report a dominating net if collapsing changed the net's type.
        if (&type == &canonical(net.netType) || dom == walkNet)
            dom = nullptr;

        const uint64_t lo = pos;
        const uint64_t hi = pos + width - 1;
        pos += width;
        if (!results.empty()) {
            auto& last = results.back();
            if (last.bounds.second + 1 == lo && last.netType == &type &&
                last.dominatingNet == dom) {
                last.bounds.second = hi;
                return;
            }
        }
        results.push_back({{lo, hi}, &type, dom});
    };

    // Finds the final type for some of the bits in a node, in the context at the
    // given depth. If the class is connected to a port of a shared body then this
    // follows it out into the context that instantiated it.
    auto resolve = [&](size_t depth, NodeId node, uint64_t offset, uint64_t width,
                       auto& self) -> void {
        auto& local = classInfo[nodes[node].parent];
        if (local.standInPos == NoPos)
            return addRange(width, *local.type, local.dominating);

        // Follow it out to the stand-in for this instance.
        while (!path[depth].ctx->isShared)
            depth--;

        SLANG_ASSERT(path[depth].standIn != NoSpace);
        const BitSpan span(path[depth].standIn, local.standInPos + offset, width, nullptr);
        forEachPart(span, [&](NodeId outer, uint64_t outerOffset, uint64_t count) {
            self(depth - 1, outer, outerOffset, count, self);
        });
    };

    for (auto node : space.nodes)
        resolve(path.size() - 1, node, 0, nodes[node].width, resolve);
}

} // namespace slang::analysis
