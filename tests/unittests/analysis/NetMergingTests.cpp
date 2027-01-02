// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "AnalysisTests.h"

#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/types/NetType.h"

// Gets the simulated net types of @a netName in the instance at @a instPath,
// formatted as "[hi:lo]type" entries with "<-name" appended when collapsing
// changed the type. The path is dot separated, starts at a top-level instance,
// and includes any generate blocks leading to the net.
static std::string simTypes(const AnalysisManager& am, Compilation& comp, std::string_view instPath,
                            std::string_view netName) {
    SmallVector<const InstanceSymbol*> path;
    const Scope* scope = &comp.getRoot();
    while (!instPath.empty()) {
        auto dot = instPath.find('.');
        auto name = instPath.substr(0, dot);
        instPath = dot == std::string_view::npos ? std::string_view() : instPath.substr(dot + 1);

        std::optional<int32_t> index;
        SmallVector<int32_t> indices;
        if (auto bracket = name.find('['); bracket != std::string_view::npos) {
            for (auto rest = name.substr(bracket); !rest.empty();) {
                auto close = rest.find(']');
                indices.push_back(std::stoi(std::string(rest.substr(1, close - 1))));
                rest = rest.substr(close + 1);
            }
            index = indices[0];
            name = name.substr(0, bracket);
        }

        auto sym = scope->find(name);
        REQUIRE(sym);
        if (sym->kind == SymbolKind::GenerateBlockArray) {
            // Generate blocks are part of the path to the net, not the instance path.
            REQUIRE(index);
            for (auto entry : sym->as<GenerateBlockArraySymbol>().entries) {
                if (entry->arrayIndex && *entry->arrayIndex == *index)
                    scope = entry;
            }
            continue;
        }
        if (sym->kind == SymbolKind::GenerateBlock) {
            scope = &sym->as<GenerateBlockSymbol>();
            continue;
        }
        for (auto i : indices) {
            auto& arr = sym->as<InstanceArraySymbol>();
            sym = arr.elements[size_t(i - arr.range.lower())];
        }
        auto& inst = sym->as<InstanceSymbol>();
        path.push_back(&inst);
        scope = inst.getCanonicalBody() ? inst.getCanonicalBody() : &inst.body;
    }

    auto sym = scope->find(netName);
    REQUIRE(sym);

    SmallVector<SimulatedNetRange> results;
    am.getSimulatedNetTypes(sym->as<NetSymbol>(), path, results);

    std::string result;
    for (auto& range : results) {
        if (!result.empty())
            result += ' ';
        result += fmt::format("[{}:{}]{}", range.bounds.second, range.bounds.first,
                              range.netType->name);
        if (range.dominatingNet)
            result += fmt::format("<-{}", range.dominatingNet->getHierarchicalPath());
    }
    return result;
}

TEST_CASE("Net collapsing follows instance order") {
    auto& code = R"(
module dut_and(inout wand w); endmodule
module dut_or(inout wor w); endmodule

module top;
    wire w1, w2;
    dut_and a1(w1);
    dut_or o1(w1);

    dut_or o2(w2);
    dut_and a2(w2);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::NetInconsistent);

    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:8:15: warning: net type 'wand' of connection is inconsistent with net type 'wor' of port [-Wnet-inconsistent]
    dut_or o1(w1);
              ^~
source:3:25: note: declared here
module dut_or(inout wor w); endmodule
                        ^
source:11:16: warning: net type 'wor' of connection is inconsistent with net type 'wand' of port [-Wnet-inconsistent]
    dut_and a2(w2);
               ^~
source:2:27: note: declared here
module dut_and(inout wand w); endmodule
                          ^
)");

    CHECK(simTypes(am, compilation, "top", "w1") == "[0:0]wand<-top.a1.w");
    CHECK(simTypes(am, compilation, "top", "w2") == "[0:0]wor<-top.o1.w");
    CHECK(simTypes(am, compilation, "top.o1", "w") == "[0:0]wand<-top.a1.w");
    CHECK(simTypes(am, compilation, "top.a1", "w") == "[0:0]wand");
    CHECK(simTypes(am, compilation, "top.a2", "w") == "[0:0]wor<-top.o1.w");
}

TEST_CASE("Net collapsing is depth first") {
    auto& code = R"(
module leaf_and(inout wand q); endmodule
module leaf_or(inout wor q); endmodule
module mid_wire(inout wire p); leaf_and l(p); endmodule

module top;
    wire w;
    mid_wire m(w);
    leaf_or o(w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    // The wand two levels down is reached before the wor connected directly.
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(simTypes(am, compilation, "top", "w") == "[0:0]wand<-top.m.l.q");
    CHECK(simTypes(am, compilation, "top.m", "p") == "[0:0]wand<-top.m.l.q");
    CHECK(simTypes(am, compilation, "top.o", "q") == "[0:0]wand<-top.m.l.q");
}

TEST_CASE("Net collapsing down a chain of ports") {
    auto& code = R"(
module leaf(inout tri0 q); endmodule
module mid(inout wand p); leaf l(p); endmodule
module top;
    trireg a;
    mid m(a);
endmodule

module leaf2(inout wor q); endmodule
module mid2(inout wor p); leaf2 l(p); endmodule
module top2;
    wand a;
    mid2 m(a);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    // In mid the wand wins against the tri0 port, and in top the trireg wins
    // against the wand port, both with a warning. The tri0 dominates the trireg
    // though, so that's what they all end up as. In top2 the wand conflicts with
    // mid2's port, but not again with leaf2's port.
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 3);
    for (auto& diag : diags)
        CHECK(diag.code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "a") == "[0:0]tri0<-top.m.l.q");
    CHECK(simTypes(am, compilation, "top.m", "p") == "[0:0]tri0<-top.m.l.q");
    CHECK(simTypes(am, compilation, "top.m.l", "q") == "[0:0]tri0");
    CHECK(simTypes(am, compilation, "top2.m.l", "q") == "[0:0]wand<-top2.a");
}

TEST_CASE("Net collapsing remembers a pull type that lost inside a shared body") {
    // The tri0 loses to the wand and the wor, but it dominates a trireg outside.
    auto& code = R"(
module leaf0(inout tri0 q); endmodule
module leaf1(inout tri1 q); endmodule
module leafo(inout wor q); endmodule
module mid(inout wand p); leaf0 l(p); endmodule
module mid2(inout wor p); leafo o(p); leaf1 l(p); leaf0 m(p); endmodule
module top;
    trireg a; mid m1(a);
    wand b;   mid m2(b);
    wire c;   mid m3(c);
    supply1 d; mid m4(d);
    trireg e; mid2 m5(e);
    wire f;   mid2 m6(f);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    analyze(code, compilation, am);

    CHECK(simTypes(am, compilation, "top", "a") == "[0:0]tri0<-top.m1.l.q");
    CHECK(simTypes(am, compilation, "top.m1.l", "q") == "[0:0]tri0");
    CHECK(simTypes(am, compilation, "top.m2.l", "q") == "[0:0]wand<-top.b");
    CHECK(simTypes(am, compilation, "top", "c") == "[0:0]wand<-top.m1.p");
    CHECK(simTypes(am, compilation, "top.m4", "p") == "[0:0]supply1<-top.d");
    CHECK(simTypes(am, compilation, "top", "e") == "[0:0]tri1<-top.m5.l.q");
    CHECK(simTypes(am, compilation, "top", "f") == "[0:0]wor<-top.m5.p");
}

TEST_CASE("Simulated net types differ per instance") {
    auto& code = R"(
module leaf(inout wire p);
    assign p = 1;
    assign p = 0;
endmodule

module top;
    wand a;
    wor o;
    wire n;
    leaf under_wand(a);
    leaf under_wor(o);
    leaf under_wire(n);
    leaf under_wand2(a);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top.under_wand", "p") == "[0:0]wand<-top.a");
    CHECK(simTypes(am, compilation, "top.under_wor", "p") == "[0:0]wor<-top.o");
    CHECK(simTypes(am, compilation, "top.under_wire", "p") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.under_wand2", "p") == "[0:0]wand<-top.a");
}

TEST_CASE("Net collapsing is per bit") {
    auto& code = R"(
module c_wand1(inout wand p); endmodule
module c_wand2(inout wand [1:0] p); endmodule
module c_cat({a, b});
    inout wand a;
    inout wor b;
endmodule
module c_slice(.p(x[1]));
    inout wand [1:0] x;
endmodule

module top;
    wire [3:0] w;
    c_wand2 c1(w[2:1]);

    wire [1:0] narrow;
    c_wand1 c2(narrow);

    wire [1:0] cat;
    c_cat c3(cat);

    wire [1:0] arr;
    c_wand1 c4[1:0](arr);

    wire s;
    c_slice c5(s);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    for (auto& diag : diags)
        CHECK(diag.code == diag::PortWidthTruncate);

    CHECK(simTypes(am, compilation, "top", "w") == "[0:0]wire [2:1]wand<-top.c1.p [3:3]wire");
    CHECK(simTypes(am, compilation, "top", "narrow") == "[0:0]wand<-top.c2.p [1:1]wire");
    CHECK(simTypes(am, compilation, "top", "cat") == "[0:0]wor<-top.c3.b [1:1]wand<-top.c3.a");
    CHECK(simTypes(am, compilation, "top", "arr") == "[1:0]wand<-top.c2.p");
    CHECK(simTypes(am, compilation, "top", "s") == "[0:0]wand<-top.c5.x");
    CHECK(simTypes(am, compilation, "top.c5", "x") == "[1:0]wand");
}

TEST_CASE("Net collapsing splits joined nets apart") {
    // Connecting part of a net splits it, along with everything already joined to it.
    auto& code = R"(
module leaf_and(inout wand [1:0] p); endmodule
module leaf_or(inout wor p); endmodule
module leaf_or2(inout wor p); endmodule
module tie(inout wire [3:0] a, inout wire [3:0] b);
    alias a = b;
endmodule
module mid(inout wire [7:0] q);
    leaf_or2 o(q[5]);
endmodule

module top;
    wire [7:0] a, b, c;
    alias a = b;
    leaf_and l(b[3:2]);
    mid m1(c);
    mid m2(a);

    // d[i] == d[i + 1], so all of d collapses together.
    wire [4:0] d;
    tie t(d[3:0], d[4:1]);
    leaf_or o(d[2]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());

    auto split = "[1:0]wire [3:2]wand<-top.l.p [4:4]wire [5:5]wor<-top.m1.o.p [7:6]wire";
    CHECK(simTypes(am, compilation, "top", "a") == split);
    CHECK(simTypes(am, compilation, "top", "b") == split);
    CHECK(simTypes(am, compilation, "top.m2", "q") == split);
    CHECK(simTypes(am, compilation, "top", "c") == "[4:0]wire [5:5]wor<-top.m1.o.p [7:6]wire");
    CHECK(simTypes(am, compilation, "top.m1", "q") == "[4:0]wire [5:5]wor<-top.m1.o.p [7:6]wire");
    CHECK(simTypes(am, compilation, "top", "d") == "[4:0]wor<-top.o.p");
    CHECK(simTypes(am, compilation, "top.t", "a") == "[3:0]wor<-top.o.p");
}

TEST_CASE("Net collapsing through aliases") {
    auto& code = R"(
module c_wand(inout wand p); endmodule
module c_wor(inout wor p); endmodule

module top;
    wire a, b;
    alias a = b;
    c_wand c1(a);
    c_wor c2(b);

    wire c, d;
    c_wand c3(c);
    c_wor c4(d);
    alias c = d;

    wire e, f;
    c_wand c5(e);
    c_wor c6(f);
    alias f = e;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::NetAliasInconsistent);
    CHECK(diags[2].code == diag::NetAliasInconsistent);

    // An alias written before the instances makes one net, collapsed in instance
    // order. An alias written after them joins two collapsed nets, and the
    // right-hand net's type wins, as Questa does.
    CHECK(simTypes(am, compilation, "top", "a") == "[0:0]wand<-top.c1.p");
    CHECK(simTypes(am, compilation, "top", "b") == "[0:0]wand<-top.c1.p");
    CHECK(simTypes(am, compilation, "top", "c") == "[0:0]wor<-top.c2.p");
    CHECK(simTypes(am, compilation, "top", "f") == "[0:0]wand<-top.c1.p");
}

TEST_CASE("Interconnect net resolution") {
    auto& code = R"(
module d_wand(inout wand p); endmodule
module d_wor(inout wor p); endmodule
module pass(interconnect p); d_wand dw(p); endmodule
module sink(interconnect p); endmodule
module sink_in(input interconnect p); endmodule

module top;
    interconnect i1;
    pass p(i1);
    d_wor b(i1);

    interconnect i2 [0:1];
    d_wand a0(i2[0]);
    sink s(i2[1]);

    interconnect i3;
    buf (i3, 1'b1);

    wire w;
    sink_in s2(w & w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[2].code == diag::InterconnectPortExpr);

    CHECK(simTypes(am, compilation, "top", "i1") == "[0:0]wand<-top.p.dw.p");
    // Elements of unpacked arrays are numbered from the left.
    CHECK(simTypes(am, compilation, "top", "i2") == "[0:0]wand<-top.p.dw.p [1:1]interconnect");
    CHECK(simTypes(am, compilation, "top", "i3") == "[0:0]wire");
}

TEST_CASE("uwire port connection that isn't merged") {
    auto& code = R"(
module m(input uwire u);
endmodule

module top;
    logic l;
    wire w;
    m m1(l);
    m m2(w);
    m m3(w & w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UWireNotMerged);
    CHECK(diags[1].code == diag::UWireNotMerged);
}

TEST_CASE("Net collapsing through interface ports") {
    auto& code = R"(
interface bus;
    wire w;
endinterface

module c_wand(inout wand p); endmodule
module c_wor(inout wor p); endmodule

module m(bus b);
    c_wand c(b.w);
endmodule

module top;
    bus i1();
    bus i2();
    m m1(i1);
    m m2(i2);
    c_wor o1(i1.w);
    c_wor o2(i2.w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    // m2 shares m1's body, but its interface port leads to a different interface.
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top.i1", "w") == "[0:0]wand<-top.m1.c.p");
    CHECK(simTypes(am, compilation, "top.i2", "w") == "[0:0]wand<-top.m1.c.p");
}

TEST_CASE("Net collapsing through aliases of interface port nets") {
    auto& code = R"(
interface bus;
    wire w;
endinterface

module c_wand(inout wand p); endmodule

module m(bus b);
    wire x;
    alias x = b.w;
    c_wand c(x);
endmodule

module top;
    bus i1();
    bus i2();
    m m1(i1);
    m m2(i2);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    // m2 shares m1's body, but its alias leads to a different interface.
    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());

    CHECK(simTypes(am, compilation, "top.i1", "w") == "[0:0]wand<-top.m1.c.p");
    CHECK(simTypes(am, compilation, "top.i2", "w") == "[0:0]wand<-top.m1.c.p");
}

TEST_CASE("Simulated net types of shared bodies under supply nets") {
    auto& code = R"(
module cellm(inout p, input a);
    wire x;
    inner i(p, x);
endmodule

module inner(inout q, inout r);
endmodule

module top;
    supply1 vdd;
    wire a;
    cellm u0(vdd, a);
    cellm u1(vdd, a);
    cellm u2(vdd, a);
    cellm v(a, a);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top.u2", "p") == "[0:0]supply1<-top.vdd");
    CHECK(simTypes(am, compilation, "top.u2.i", "q") == "[0:0]supply1<-top.vdd");
    CHECK(simTypes(am, compilation, "top.u2.i", "r") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.v.i", "q") == "[0:0]wire");
}

TEST_CASE("Simulated net types without any collapsing") {
    auto& code = R"(
module m(inout wand [3:0] p); endmodule
module top;
    wand [3:0] w;
    m m1(w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;
    CHECK(simTypes(am, compilation, "top", "w") == "[3:0]wand");
    CHECK(simTypes(am, compilation, "top.m1", "p") == "[3:0]wand");
}

TEST_CASE("Interconnect nets with packed dimensions") {
    auto& code = R"(
module d(inout wand [1:0] p); endmodule
module d1(inout wor p); endmodule
module top;
    interconnect [7:0] a;
    interconnect [3:0][1:0] b [0:1];
    d u1(a[1:0]);
    d1 u2(a[7]);
    d u3(a[5-:2]);
    d u4(b[0][3]);
    d1 u5(b[1][2][1]);
    buf (b[0][2][0], 1'b1);

    interconnect [3:0] c;
    d u6(c[3:2]);
    d u7(c[1:0]);

    interconnect [1:0] e;
    d u8(e[2:1]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[1].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[2].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[3].code == diag::PortWidthExpand);

    auto& compDiags = compilation.getAllDiagnostics();
    REQUIRE(compDiags.size() == 1);
    CHECK(compDiags[0].code == diag::RangeOOB);

    CHECK(simTypes(am, compilation, "top", "a") ==
          "[1:0]wand<-top.u1.p [3:2]interconnect [5:4]wand<-top.u1.p [6:6]interconnect "
          "[7:7]wor<-top.u2.p");
    CHECK(simTypes(am, compilation, "top", "c") == "[3:0]wand<-top.u1.p");
}

TEST_CASE("User-defined nettypes joined through an interconnect") {
    auto& code = R"(
nettype real rnet;
module r(inout rnet p); endmodule
module w(inout wire p); endmodule
module top;
    interconnect i;
    r r1(i);
    w w1(i);

    interconnect j;
    r r2(j);
    r r3(j);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InterconnectMixedNetTypes);
}

TEST_CASE("Multiple drivers of nets collapsed into a uwire") {
    auto& code = R"(
module m(input uwire u);
endmodule

module n(output o);
    assign o = 1;
endmodule

module top;
    wire w;
    assign w = 1;
    assign w = 0;
    m m1(w);

    wire x;
    assign x = 1;
    m m2(x);

    uwire y;
    n n1(y);
    n n2(y);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
    CHECK(diags[1].code == diag::MultipleUWireDrivers);
}

TEST_CASE("Names of the bits collapsed into a uwire") {
    auto& code = R"(
module u1(input uwire p); endmodule
module u2(input uwire [1:0] p); endmodule
module u4(input uwire [3:0] p); endmodule
typedef struct packed { logic [3:0] a; logic [3:0] b; } s_t;

module top;
    wire [3:0] arr [0:2];
    u1 c1(arr[1][2]);
    assign arr[1] = 0;
    assign arr[1] = 1;

    wire [3:0][1:0] pk;
    u4 c2(pk[2:1]);
    assign pk = 0;
    assign pk = 1;

    wire [3:0][1:0] odd;
    u2 c3({odd[2][0], odd[1][1]});
    assign odd = 0;
    assign odd = 1;

    wire s_t st;
    u2 c4(st[5:4]);
    u4 c5(st[3:0]);
    assign st = 0;
    assign st = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    std::vector<std::string> names;
    for (auto& diag : diags) {
        if (diag.code == diag::MergedUWireDrivers)
            names.push_back(std::get<std::string>(diag.args[0]));
    }

    // Bits that don't make up a single select are named by position.
    CHECK(names == std::vector<std::string>{"top.arr[1][2]", "top.pk[2:1]", "top.odd (bits 4:3)",
                                            "top.st.a[1:0]", "top.st.b"});
}

TEST_CASE("Net collapsing inside generate blocks and instance arrays") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module leaf_or(inout wor p); endmodule
module leaf_or2(inout wor p); endmodule
module mid #(parameter bit OR = 0)(inout wire [3:0] q);
    if (OR) begin : g
        leaf_or o(q[0]);
    end
    else begin : g
        leaf_and a(q[0]);
    end

    for (genvar i = 1; i < 3; i++) begin : loop
        leaf_and a(q[i]);
    end

    leaf_or2 arr[1:0][1:0] ({q[3], q[3], q[3], q[3]});
endmodule

module top;
    wire [3:0] x, y;
    mid m1(x);
    mid #(1) m2(y);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top", "x") ==
          "[2:0]wand<-top.m1.g.a.p [3:3]wor<-top.m1.arr[0][0].p");
    CHECK(simTypes(am, compilation, "top", "y") ==
          "[0:0]wor<-top.m2.g.o.p [2:1]wand<-top.m1.g.a.p [3:3]wor<-top.m1.arr[0][0].p");
    CHECK(simTypes(am, compilation, "top.m2", "q") ==
          "[0:0]wor<-top.m2.g.o.p [2:1]wand<-top.m1.g.a.p [3:3]wor<-top.m1.arr[0][0].p");
}

TEST_CASE("Net collapsing with ports of top-level modules") {
    // Top-level ports aren't connected to anything, but their nets are
    // collapsed with whatever they connect to inside.
    auto& code = R"(
module leaf_or(inout wor p); endmodule
module top(inout wand [1:0] tp, inout wire ti);
    leaf_or l1(tp[1]);
    leaf_or l2(ti);
endmodule

module top2(inout interconnect ip);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "tp") == "[1:0]wand");
    CHECK(simTypes(am, compilation, "top", "ti") == "[0:0]wor<-top.l1.p");
    CHECK(simTypes(am, compilation, "top2", "ip") == "[0:0]interconnect");
}

TEST_CASE("Net collapsing through hierarchical references") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module leaf_in(input wand p); endmodule
module holder;
    wire w;
    wire [1:0] v;
    if (1) begin : g
        wire x;
    end
endmodule

// Only read, so h3 still shares the body of h.
module reader;
    leaf_in l(top.h3.w);
    leaf_in l2(top.h3.g.x);
endmodule

// Up to top, then back down into a sibling.
module user; leaf_and l(top.h2.v[1]); endmodule

// Into a different top-level instance.
module deep; leaf_and l(other.h.w); endmodule
module mid; deep d(); endmodule

module top;
    holder h();
    holder h2();
    leaf_and l(h.w);
    user u();
    mid m();
    reader r();
    holder h3();
endmodule

module other;
    holder h();
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top.h", "w") == "[0:0]wand<-top.l.p");
    CHECK(simTypes(am, compilation, "top.h", "v") == "[1:0]wire");
    CHECK(simTypes(am, compilation, "top.h2", "w") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.h2", "v") == "[0:0]wire [1:1]wand<-top.l.p");
    CHECK(simTypes(am, compilation, "other.h", "w") == "[0:0]wand<-top.l.p");
    CHECK(simTypes(am, compilation, "top.h3", "w") == "[0:0]wand<-top.r.l.p");
    CHECK(simTypes(am, compilation, "top.h3", "v") == "[1:0]wire");
    CHECK(simTypes(am, compilation, "top.h3.g", "x") == "[0:0]wand<-top.r.l.p");
    CHECK(simTypes(am, compilation, "top.h.g", "x") == "[0:0]wire");
}

TEST_CASE("Net collapsing through chains of interface ports") {
    auto& code = R"(
interface ifc; wire w; wire [1:0] v; endinterface
module leaf_and(inout wand p); endmodule
module leaf_or(inout wor p); endmodule

module inner(ifc i); leaf_and l(i.w); endmodule
module outer(ifc o); inner in(o); leaf_or l(o.v[1]); endmodule
module arrs(ifc a[2]); leaf_or l(a[1].w); endmodule

// The interface is declared in a body that two instances share.
module mid; ifc x(); outer u(x); endmodule

module top;
    ifc x();
    outer u(x);
    ifc ys[2]();
    arrs r(ys);
    mid m1();
    mid m2();
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top.x", "w") == "[0:0]wand<-top.u.in.l.p");
    CHECK(simTypes(am, compilation, "top.x", "v") == "[0:0]wire [1:1]wor<-top.u.l.p");
    CHECK(simTypes(am, compilation, "top.ys[0]", "w") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.ys[1]", "w") == "[0:0]wor<-top.u.l.p");
    CHECK(simTypes(am, compilation, "top.m1.x", "w") == "[0:0]wand<-top.u.in.l.p");
    CHECK(simTypes(am, compilation, "top.m2.x", "w") == "[0:0]wand<-top.u.in.l.p");
}

TEST_CASE("Net collapsing of interconnect arrays and joined interconnects") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module leaf_or(inout wor p); endmodule
module twin(.a(x), .b(x));
    inout interconnect x;
endmodule

module top;
    interconnect ica [1:0];
    leaf_and la(ica[0]);
    leaf_or lo(ica[1]);

    // These are already resolved when twin joins them.
    interconnect e1, e2;
    leaf_and l1(e1);
    leaf_and l2(e2);
    twin t(.a(e1), .b(e2));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top", "ica") == "[0:0]wor<-top.lo.p [1:1]wand<-top.la.p");
    CHECK(simTypes(am, compilation, "top", "e1") == "[0:0]wand<-top.la.p");
    CHECK(simTypes(am, compilation, "top", "e2") == "[0:0]wand<-top.la.p");
    CHECK(simTypes(am, compilation, "top.t", "x") == "[0:0]wand<-top.la.p");
}

TEST_CASE("Interconnect ports connected to expressions") {
    auto& code = R"(
module leaf_and(input wand p); endmodule
module icq(input interconnect p); leaf_and l(p); endmodule
module icr(input interconnect [1:0] p); endmodule

module top;
    wire [1:0] w;
    icq b(.p(w + 1'b1));
    icq c(.p(w[0] + 1'b1));
    icr d(.p({w[0], 1'b1}));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 3);

    // These are reported in the instantiating scope, not in one of the
    // instances that share the port's body.
    auto& top = *compilation.getRoot().topInstances[0];
    for (auto& diag : diags) {
        CHECK(diag.code == diag::InterconnectPortExpr);
        CHECK(diag.symbol->getParentScope() == &top.body);
    }

    // The part that isn't a net resolves as a wire.
    CHECK(simTypes(am, compilation, "top.b", "p") == "[0:0]wand<-top.b.l.p");
    CHECK(simTypes(am, compilation, "top.d", "p") == "[0:0]wire [1:1]wire<-top.w");
}

TEST_CASE("Merged uwire with many drivers") {
    auto& code = R"(
module drv(output uwire p); assign p = 1; endmodule
module top;
    wire w;
    drv d1(w);
    drv d2(w);
    drv d3(w);
    assign w = 0;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    auto uwire = std::ranges::count_if(diags,
                                       [](auto& d) { return d.code == diag::MergedUWireDrivers; });
    CHECK(uwire == 1);
    CHECK(simTypes(am, compilation, "top", "w") == "[0:0]uwire<-top.d1.p");
}

TEST_CASE("Net collapsing through interconnects in several instances") {
    auto& code = R"(
module leaf_or(inout wor p); endmodule
module live(inout wand [1:0] q, inout wire [1:0] r);
    interconnect ic;
    leaf_or l1(ic);
    leaf_or l2(r[1]);
endmodule

module top;
    wire [3:0] w;
    live a(.q(w[1:0]), .r(w[3:2]));
    live b(.q(w[3:2]), .r(w[1:0]));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NetRangeInconsistent);
    CHECK(diags[1].code == diag::NetRangeInconsistent);

    CHECK(simTypes(am, compilation, "top", "w") == "[2:0]wand<-top.a.q [3:3]wor<-top.a.l1.p");
    CHECK(simTypes(am, compilation, "top.a", "r") == "[0:0]wand<-top.a.q [1:1]wor<-top.a.l1.p");
    CHECK(simTypes(am, compilation, "top.b", "q") == "[0:0]wand [1:1]wor<-top.a.l1.p");
    CHECK(simTypes(am, compilation, "top.b", "r") == "[1:0]wand<-top.a.q");
}

TEST_CASE("Interconnect with an invalid type isn't also unresolved") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    interconnect [] a;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    auto diags = compilation.getAllDiagnostics();
    compilation.freeze();

    AnalysisManager am;
    am.analyze(compilation);
    CHECK(am.getDiagnostics().empty());
}

TEST_CASE("Simulated net type queries without an instance path") {
    auto& code = R"(
wand gw;
module leaf_or(inout wor p); endmodule
module mid; wire m; leaf_or l(m); endmodule
module top;
    mid mi();
    leaf_or l(gw);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);

    auto query = [&](const NetSymbol& net) {
        SmallVector<SimulatedNetRange> results;
        am.getSimulatedNetTypes(net, {}, results);
        REQUIRE(results.size() == 1);
        return std::string(results[0].netType->name);
    };

    // A net in a compilation unit, and one in a nested instance whose path
    // is built from its parents.
    auto& root = compilation.getRoot();
    auto& gw = root.compilationUnits[0]->find("gw")->as<NetSymbol>();
    CHECK(query(gw) == "wand");

    auto& top = root.topInstances[0]->as<InstanceSymbol>();
    auto& mi = top.body.find("mi")->as<InstanceSymbol>();
    CHECK(query(mi.body.find("m")->as<NetSymbol>()) == "wor");
}

TEST_CASE("Net collapsing with internal nets that are already collapsed") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module leaf_or(inout wor p); endmodule
module l(inout wire x); endmodule

// The same net in two ports, in a body that's shared and in one that isn't.
module twin(.a(x), .b(x));
    inout x;
    wire x;
endmodule
module twin_live(.a(x), .b(x));
    inout x;
    wire x;
    interconnect ic;
    leaf_or lo(ic);
endmodule

module top;
    wand w1;
    wire w2, w3, w4, t;
    twin u(.a(w1), .b(w2));
    twin_live v(.a(w3), .b(w1));
    twin_live v2(.a(w4), .b(w4));

    // A hierarchical reference reaches u1.x before u1 is connected to t.
    leaf_and k(.p(u1.x));
    l u1(.x(t));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top", "w2") == "[0:0]wand<-top.w1");
    CHECK(simTypes(am, compilation, "top", "w3") == "[0:0]wand<-top.w1");
    CHECK(simTypes(am, compilation, "top.u", "x") == "[0:0]wand<-top.w1");
    CHECK(simTypes(am, compilation, "top.v", "x") == "[0:0]wand<-top.w1");
    CHECK(simTypes(am, compilation, "top", "w4") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top", "t") == "[0:0]wand<-top.k.p");
    CHECK(simTypes(am, compilation, "top.u1", "x") == "[0:0]wand<-top.k.p");
}

TEST_CASE("Net collapsing through nets in the compilation unit") {
    // Every instance of m is joined to g, so they can't share one result.
    auto& code = R"(
wire g;
module m(inout wire a);
    alias a = g;
endmodule
module leaf_and(inout wand q); endmodule

module top;
    wire w1, w2;
    m m1(.a(w1));
    m m2(.a(w2));
    leaf_and x(.q(w2));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top", "w1") == "[0:0]wand<-top.x.q");
    CHECK(simTypes(am, compilation, "top.m1", "a") == "[0:0]wand<-top.x.q");
    CHECK(simTypes(am, compilation, "top.m2", "a") == "[0:0]wand<-top.x.q");
}

TEST_CASE("Collapsed uwire driven through the compilation unit by cached instances") {
    auto& code = R"(
wire v;
module u(input uwire p); endmodule
module m; assign v = 1; endmodule

module top;
    m a();
    m b();
    u c(v);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
}

TEST_CASE("Net collapsing through a relative reference to a sibling") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module l(inout wire x); endmodule
module d; leaf_and k(.p(u1.x)); endmodule

module top;
    wire t;
    l u1(.x(t));
    d d1();
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top", "t") == "[0:0]wand<-top.d1.k.p");
    CHECK(simTypes(am, compilation, "top.u1", "x") == "[0:0]wand<-top.d1.k.p");
}

TEST_CASE("Merged uwire drivers through ports") {
    auto& code = R"(
module u(input uwire p); endmodule

// The inout port is how p is driven from outside, not a driver of its own.
module one(inout wire p);
    assign p = 1;
    u u1(.p(p));
endmodule

// Unconnected, but still driven twice.
module two(inout wire p);
    assign p = 1;
    assign p = 0;
    u u1(.p(p));
endmodule

// A variable behind an output port drives the outside net.
module drv(output logic q); assign q = 1; endmodule

module top;
    wire a, b;
    one o(.p(a));
    two t();
    drv d1(.q(b));
    drv d2(.q(b));
    u ub(.p(b));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
    CHECK(diags[1].code == diag::MergedUWireDrivers);

    CHECK(std::get<std::string>(diags[0].args[0]) == "p");
    CHECK(std::get<std::string>(diags[1].args[0]) == "top.b");
}

TEST_CASE("Net collapsing of multidimensional interconnect arrays") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module leaf_or(inout wor p); endmodule
module pair(inout interconnect p [2]);
    leaf_or o0(p[0]);
    leaf_and a1(p[1]);
endmodule

module top;
    interconnect ic [2][2];
    leaf_and a(ic[0][0]);
    leaf_or b(ic[0][1]);
    pair q(ic[1]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    // Elements are numbered from the left, as for other unpacked arrays.
    // Paths to the dominating nets name the shared bodies of each leaf module.
    CHECK(simTypes(am, compilation, "top", "ic") ==
          "[0:0]wand<-top.a.p [2:1]wor<-top.b.p [3:3]wand<-top.a.p");
    CHECK(simTypes(am, compilation, "top.q", "p") == "[0:0]wor<-top.b.p [1:1]wand<-top.a.p");
}

TEST_CASE("Net collapsing through aliases of collapsed nets") {
    auto& code = R"(
module leaf_and(inout wand p); endmodule
module m(inout wire a, inout wire b);
    alias a = b;
endmodule

module top;
    wire x, y, w;
    leaf_and l(x);
    alias x = y;

    // Both ports are already joined when the alias is seen.
    m u(w, w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    analyze(code, compilation, am);
    CHECK(simTypes(am, compilation, "top", "y") == "[0:0]wand<-top.l.p");
    CHECK(simTypes(am, compilation, "top", "w") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.u", "a") == "[0:0]wire");
}

TEST_CASE("Net collapsing through other kinds of interface connections") {
    auto& code = R"(
interface sub; wire s; endinterface
interface ifc;
    wire w;
    sub sb();
    for (genvar i = 0; i < 2; i++) begin : g
        wire gw;
    end
endinterface

module leaf_and(inout wand p); endmodule
module leaf_and2(inout wand p); endmodule
module leaf_or(inout wor p); endmodule

module inner(ifc i);
    leaf_and l(i.w);
    leaf_or o(i.g[1].gw);
endmodule
module subuser(sub s); leaf_and2 l(s.s); endmodule
module outer(ifc o); subuser su(o.sb); endmodule

// Connected by hierarchical name, including into a body that would
// otherwise be shared.
module mid; ifc z(); endmodule
module hier;
    inner in(top.x);
    inner in2(top.mm.z);
endmodule

module top;
    ifc x();
    ifc y();
    mid m0();
    hier h();
    mid mm();
    outer u(y);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    CHECK(simTypes(am, compilation, "top.x", "w") == "[0:0]wand<-top.h.in.l.p");
    CHECK(simTypes(am, compilation, "top.x.g[0]", "gw") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.x.g[1]", "gw") == "[0:0]wor<-top.h.in.o.p");
    CHECK(simTypes(am, compilation, "top.y", "w") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.y.sb", "s") == "[0:0]wand<-top.u.su.l.p");
    CHECK(simTypes(am, compilation, "top.mm.z", "w") == "[0:0]wand<-top.h.in.l.p");
    CHECK(simTypes(am, compilation, "top.m0.z", "w") == "[0:0]wire");
}

TEST_CASE("Interconnects in connections that can't be tracked") {
    auto& code = R"(
module child(input wire p); endmodule
module top;
    interconnect ic1 [1:0];
    logic k;
    child c1(ic1[k]);

    interconnect ic2 [1:0];
    wire o;
    buf b(o, ic2[k]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    // None of the interconnects are known to be unresolved.
    auto diags = analyze(code, compilation, am);
    for (auto& diag : diags) {
        CHECK(diag.code != diag::UnresolvedInterconnect);
        CHECK(diag.code != diag::UnresolvedInterconnectBits);
    }
}

TEST_CASE("Net collapsing of interconnects through aliases and primitive arrays") {
    auto& code = R"(
module child(input wand p); endmodule
module child4(input wor [3:0] p); endmodule
module top;
    interconnect a, b;
    alias a = b;
    child c(a);

    interconnect [3:0] d, e;
    alias d = e;
    child4 c4(d);

    interconnect h;
    wire o;
    buf b1(o, h);

    interconnect [1:0] i;
    wire [1:0] o2;
    buf b2[1:0](o2, i);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());

    CHECK(simTypes(am, compilation, "top", "b") == "[0:0]wand<-top.c.p");
    CHECK(simTypes(am, compilation, "top", "e") == "[3:0]wor<-top.c4.p");
    CHECK(simTypes(am, compilation, "top", "h") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top", "i") == "[1:0]wire");
}

TEST_CASE("Net collapsing of interconnects connected to arrays of instances") {
    auto& code = R"(
module cb(input wor p); endmodule
module c2(input wand [1:0] p); endmodule
module c3(inout wor [1:0] p); endmodule
module g(input wand q); endmodule
module c(input interconnect p [1:0]);
    g g0(p[0]);
endmodule
module top;
    interconnect [1:0] pk;
    cb b[1:0](pk);

    interconnect [0:3] up;
    c2 cc[1:0](up);

    // The slices straddle the elements of the inner dimension.
    interconnect [1:0][2:0] st;
    c3 e[2:0](st);

    interconnect ic [3:0];
    c u0(ic[1:0]);
    c u1(ic[3:2]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnresolvedInterconnectBits);

    CHECK(simTypes(am, compilation, "top", "pk") == "[1:0]wor<-top.b[0].p");
    CHECK(simTypes(am, compilation, "top", "up") == "[3:0]wand<-top.cc[0].p");
    CHECK(simTypes(am, compilation, "top", "st") == "[5:0]wor<-top.e[0].p");

    // ic[1] and ic[3] are never connected to a net.
    CHECK(simTypes(am, compilation, "top", "ic") ==
          "[0:0]interconnect [1:1]wand<-top.u0.g0.q [2:2]interconnect [3:3]wand<-top.u0.g0.q");
}

TEST_CASE("Net collapsing through hierarchical references into shared bodies") {
    auto& code = R"(
module leaf(input wire l); wire n; endmodule
module gb(input wor p); endmodule
module mid; leaf lf(1'b0); endmodule
module up; mid md(); endmodule
module c(input wire o); endmodule
module top;
    mid m1();
    mid m2();
    gb z(m2.lf.n);

    up u1();
    up u2();
    gb y(u2.md.lf.n);

    uwire w1, w2;
    c c1(w1);
    c c2(w2);
    assign c1.o = 1'b0;
    assign w2 = 1'b1;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    // The hierarchical driver of c1.o is only a driver of w1, not w2.
    auto diags = analyze(code, compilation, am);
    for (auto& diag : diags)
        CHECK(diag.code != diag::MergedUWireDrivers);

    CHECK(simTypes(am, compilation, "top.m1.lf", "n") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.m2.lf", "n") == "[0:0]wor<-top.z.p");
    CHECK(simTypes(am, compilation, "top.u1.md.lf", "n") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.u2.md.lf", "n") == "[0:0]wor<-top.z.p");

    // Without a path, the net's own instances are used.
    auto& root = compilation.getRoot();
    auto& m2 = root.topInstances[0]->body.find("m2")->as<InstanceSymbol>();
    auto& lf = m2.body.find("lf")->as<InstanceSymbol>();
    SmallVector<SimulatedNetRange> results;
    am.getSimulatedNetTypes(lf.body.find("n")->as<NetSymbol>(), {}, results);
    REQUIRE(results.size() == 1);
    CHECK(results[0].netType->netKind == NetType::WOr);
}

TEST_CASE("Net collapsing of a net in more than one port") {
    auto& code = R"(
module child(.p(a), .q(a));
    input wire a;
endmodule
module top;
    wand x1; wor y1;
    child c1(.p(x1), .q(y1));
    wand x2; wor y2;
    child c2(.p(x2), .q(y2));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "x1") == "[0:0]wor<-top.y1");
    CHECK(simTypes(am, compilation, "top", "x2") == "[0:0]wor<-top.y2");
    CHECK(simTypes(am, compilation, "top.c2", "a") == "[0:0]wor<-top.y2");
}

TEST_CASE("Net collapsing of multiport ports on arrays of instances") {
    auto& code = R"(
module M4(.p0({n0[1:0], n1}));
    output [1:0] n0;
    supply0 [1:0] n0;
    output [1:0] n1;
    wor [1:0] n1;
endmodule
module top;
    wire [1:0] n0;
    wand [2:0] n1;
    M4 i1[1:0](.p0({n0[0], n1[2], n0[1], n1[2], n1[2:0], n0[0]}));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetRangeInconsistent);

    // The rightmost instance gets the low bits of the connection, so its n1
    // is {n1[0], n0[0]} on the outside. The other's is {n0[1], n1[2]}, and
    // n0[0] and n1[2] are also connected to the supply0 n0 of one of them.
    CHECK(simTypes(am, compilation, "top.i1[0]", "n1") ==
          "[0:0]supply0<-top.i1[0].n0 [1:1]wand<-top.n1");
    CHECK(simTypes(am, compilation, "top.i1[1]", "n1") == "[0:0]supply0<-top.i1[0].n0 [1:1]wor");
}

TEST_CASE("Net collapsing of unpacked array concatenations") {
    auto& code = R"(
module g(input supply0 t); endmodule
module child(input wor q [0:1]);
    g gq0(q[0]);
endmodule
module top;
    wire a, b;
    child c(.q({a, b}));
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());

    // q[0] is the leftmost element, which is a.
    CHECK(simTypes(am, compilation, "top", "a") == "[0:0]supply0<-top.c.gq0.t");
    CHECK(simTypes(am, compilation, "top", "b") == "[0:0]wor<-top.c.q");
}

TEST_CASE("Net collapsing of very wide nets") {
    auto& code = R"(
module c(input wand [2097151:0] p); endmodule
module d(input wor [2097151:0] p); endmodule
module e(input wand [63:0] p [0:(1<<27)-1]); endmodule
module f(input wor [63:0] p); endmodule
module top;
    wire [2097151:0] w;
    c c1(w);
    d d1(w[1048575:1048574]);

    // More than 2^32 bits, connected whole, in part, and through an interconnect.
    wire [63:0] big [0:(1<<27)-1];
    e e1(big);
    f f1(big[(1<<27)-1]);

    interconnect [63:0] ic [0:(1<<27)-1];
    e e2(ic);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "w") == "[2097151:0]wand<-top.c1.p");
    CHECK(simTypes(am, compilation, "top.d1", "p") == "[1:0]wand<-top.c1.p [2097151:2]wor");
    CHECK(simTypes(am, compilation, "top", "big") == "[8589934591:0]wand<-top.e1.p");
    CHECK(simTypes(am, compilation, "top.f1", "p") == "[63:0]wand<-top.e1.p");
    CHECK(simTypes(am, compilation, "top", "ic") == "[8589934591:0]wand<-top.e1.p");
}

TEST_CASE("Net collapsing of large and partly driven interconnect arrays") {
    auto& code = R"(
module u(input uwire p); endmodule
module u2(input uwire [1:0] p); endmodule
module m4(input wand [3:0] p [0:3]); endmodule
module wo(input wor [3:0] p); endmodule
module la(input wand p); endmodule
module pass(interconnect p [0:(1<<30)-1]); la l(p[3]); endmodule
module top;
    // Drivers of interconnects only count for the bits they drive.
    interconnect ic [0:3];
    u u1(ic[2]);
    buf b1(ic[2], 1'b1);
    buf b2(ic[2], 1'b0);
    u u3(ic[1]);
    buf b3(ic[1], 1'b1);

    interconnect [1:0] sz [0:1];
    u2 u4(sz[1]);
    buf b4(sz[1][0], 1'b1);
    buf b5(sz[1][0], 1'b0);
    buf b6(sz[1][1], 1'b1);

    // A whole array of elements with packed dimensions, then part of it again.
    interconnect [3:0] s [0:3];
    m4 a(s);
    wo w(s[1]);

    interconnect x, y;
    la l1(y);
    alias x = y;

    // Huge arrays cost no more than small ones.
    interconnect h1 [0:(1<<30)-1];
    interconnect h2 [0:(1<<30)-1];
    interconnect [7:0] h3 [0:(1<<30)-1];
    alias h1 = h2;
    pass p1(h1);
    la l2(h2[5]);
    wo w2(h3[2][3:0]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    // The aliased huge arrays share their classes, so they're reported once.
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[1].code == diag::MergedUWireDrivers);
    CHECK(diags[2].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[3].code == diag::MergedUWireDrivers);
    CHECK(diags[4].code == diag::NetInconsistent);
    CHECK(diags[5].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[6].code == diag::UnresolvedInterconnectBits);

    CHECK(simTypes(am, compilation, "top", "ic") ==
          "[0:0]interconnect [2:1]uwire<-top.u1.p [3:3]interconnect");
    CHECK(simTypes(am, compilation, "top", "sz") == "[1:0]interconnect [3:2]uwire<-top.u4.p");
    CHECK(simTypes(am, compilation, "top", "s") == "[15:0]wand<-top.a.p");
    CHECK(simTypes(am, compilation, "top.w", "p") == "[3:0]wand<-top.a.p");
    CHECK(simTypes(am, compilation, "top", "x") == "[0:0]wand<-top.l1.p");
    // Paths to dominating nets name the shared body of each leaf module.
    CHECK(simTypes(am, compilation, "top", "h2") ==
          "[2:0]interconnect [3:3]wand<-top.l1.p [4:4]interconnect [5:5]wand<-top.l1.p "
          "[1073741823:6]interconnect");
    CHECK(simTypes(am, compilation, "top", "h3") ==
          "[15:0]interconnect [19:16]wor<-top.w.p [8589934591:20]interconnect");
}

TEST_CASE("Net collapsing of slices of interconnect arrays with offset ranges") {
    auto& code = R"(
module m(interconnect p [1:0]);
    m2 x(p[1]);
    m2 y(p[0]);
endmodule
module m2(input wand q); endmodule
module top;
    interconnect ic1 [7:4];
    interconnect ic2 [4:7];
    interconnect ic3 [3:0];
    m u1(ic1[6:5]);
    m u2(ic2[5:6]);
    m u3(ic3[3:2]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 3);
    for (auto& diag : diags)
        CHECK(diag.code == diag::UnresolvedInterconnectBits);

    CHECK(simTypes(am, compilation, "top", "ic1") ==
          "[0:0]interconnect [2:1]wand<-top.u1.x.q [3:3]interconnect");
    CHECK(simTypes(am, compilation, "top", "ic2") ==
          "[0:0]interconnect [2:1]wand<-top.u1.x.q [3:3]interconnect");
    CHECK(simTypes(am, compilation, "top", "ic3") == "[1:0]wand<-top.u1.x.q [3:2]interconnect");
}

TEST_CASE("Net collapsing through shared children") {
    auto& code = R"(
nettype logic mynet;
module leafa(input wand q); endmodule
module leafo(input wor q); endmodule
module leafu(input mynet q); endmodule

// Joins its two ports, which become a wor net.
module j(inout wire a, inout wire b); alias a = b; endmodule

// Passes its port to a user-defined nettype net. That's a continuous
// assignment, not a merge, so the net types aren't mixed.
module c(input wire q); leafu u(q); endmodule

// Joins its port with a net of the same type, through a child that has the
// same net in both of its ports.
module dup(.p(x), .q(x)); inout wire x; endmodule
module k2(inout wor n0); trior n2; dup d(n0, n2); endmodule

module top;
    wand x; wor y;
    j u(x, y);

    interconnect ic;
    leafo o(ic);
    c c1(ic);
    leafu u1(ic);

    trior t2;
    k2 i2(t2);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NetInconsistent);
    CHECK(diags[1].code == diag::InterconnectMixedNetTypes);

    CHECK(simTypes(am, compilation, "top", "x") == "[0:0]wor<-top.y");
    CHECK(simTypes(am, compilation, "top", "y") == "[0:0]wor");
    CHECK(simTypes(am, compilation, "top.i2", "n0") == "[0:0]trior<-top.t2");
}

TEST_CASE("Merged uwire drivers from primitives through hierarchical references") {
    auto& code = R"(
module leaf(input uwire p); endmodule
module mid; wire w; leaf l(w); endmodule
module top;
    wire a, c;
    mid m1();
    mid m2();
    buf b1(m1.w, a);
    buf b2(m1.w, c);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
}

TEST_CASE("Net collapsing of interconnect arrays on arrays of instances") {
    auto& code = R"(
module leafa(input wand p); endmodule
module m(interconnect p); leafa l(p); endmodule
module n(interconnect p); endmodule
module top;
    interconnect ic [1:0];
    m u[1:0](ic);

    wand w [1:0];
    n v[1:0](w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());

    CHECK(simTypes(am, compilation, "top", "ic") == "[1:0]wand<-top.u[0].l.p");
    CHECK(simTypes(am, compilation, "top.u[1]", "p") == "[0:0]wand<-top.u[0].l.p");
    CHECK(simTypes(am, compilation, "top.v[1]", "p") == "[0:0]wand<-top.w");
}

TEST_CASE("Net collapsing through modports") {
    auto& code = R"(
interface I; wire w; modport mp(inout w); endinterface
module leaf(input wand p); endmodule
module leaf2(input wor p); endmodule
module h(I.mp i); leaf l(i.w); endmodule
module top;
    I i0();
    h hh(i0);
    leaf2 a(i0.w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top.i0", "w") == "[0:0]wand<-top.hh.l.p");
}

TEST_CASE("Net collapsing through interface paths with array selects and modports") {
    auto& code = R"(
interface J; wire w; endinterface
interface I;
    for (genvar k = 1; k <= 2; k++) begin : g
        wire w;
    end
    J arr[4:5] ();
    wire m;
    modport mp(inout m);
endinterface
module sub(inout wand x); endmodule
module sub2(inout wand y); endmodule
module leaf(I i);
    sub s1(i.g[2].w);
    sub2 s2(i.arr[5].w);
endmodule
module leafm(I.mp i);
    sub s(i.m);
endmodule
module top;
    I ifc();
    leaf l(ifc);
    I ifc2();
    leafm m(ifc2.mp);
    I ifcs[2:3] ();
    leafm ma(ifcs[3].mp);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;

    // Selects in the path are positions, not declared indices.
    CHECK(simTypes(am, compilation, "top.ifc.g[1]", "w") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.ifc.g[2]", "w") == "[0:0]wand<-top.l.s1.x");
    CHECK(simTypes(am, compilation, "top.ifc.arr[4]", "w") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.ifc.arr[5]", "w") == "[0:0]wand<-top.l.s2.y");

    // A connection to a modport reaches the interface instance's nets.
    CHECK(simTypes(am, compilation, "top.ifc2", "m") == "[0:0]wand<-top.l.s1.x");
    CHECK(simTypes(am, compilation, "top.ifcs[2]", "m") == "[0:0]wire");
    CHECK(simTypes(am, compilation, "top.ifcs[3]", "m") == "[0:0]wand<-top.l.s1.x");
}

TEST_CASE("Interconnect ports of top-level modules still collapse") {
    auto& code = R"(
module leafa(input wand q); endmodule
module leafo(input wor q); endmodule
module top(interconnect p, interconnect r);
    leafa a(p);
    leafo o(p);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "p") == "[0:0]wand<-top.a.q");
    CHECK(simTypes(am, compilation, "top", "r") == "[0:0]interconnect");
}

TEST_CASE("Hierarchical drivers under shared ancestors") {
    auto& code = R"(
module leaf(input uwire p); endmodule
module mid; wire w; leaf l(w); assign w = 1'b1; endmodule
module b; mid m(); assign m.w = 1'b0; endmodule
module c; mid m(); endmodule
module a; b x(); c y(); endmodule
module top; a a1(); a a2(); endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
}

TEST_CASE("Interconnects in connections that are in error aren't also unresolved") {
    auto tree = SyntaxTree::fromText(R"(
module m(input wand [1:0] p); endmodule
module leafa(input wand [1:0] p); endmodule
module mp(.p({a, b})); inout interconnect a; inout interconnect b; leafa l({a, b}); endmodule
module top;
    interconnect [2:0] ic;
    m u[1:0](ic);

    wire [7:0] w;
    mp v(w);

    wand a; wor b;
    alias a = b;

    // Interconnects can't be connected to unknown modules
    // or concatenated with other things.
    interconnect ic2;
    blackbox bb(ic2);

    interconnect ic3 [3:0];
    logic l;
    int i;
    mi u2({l, ic3[i]});
endmodule
module mi(input interconnect p); endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
    compilation.freeze();

    // The errors in the connections and the alias are the only ones.
    AnalysisManager am;
    am.analyze(compilation);
    CHECK(am.getDiagnostics().empty());
}

TEST_CASE("Net collapsing of interconnects inside shared bodies") {
    auto& code = R"(
module sa(input wand p); endmodule
module so(input wor p); endmodule

// Resolved inside, and joined to its port through a child.
module leaf(inout wire q);
    interconnect ic;
    sa a(ic);
    pass p(ic, q);
endmodule
module pass(.x(n), .y(n)); inout wire n; endmodule

module top;
    wire w1, w2;
    leaf l1(w1);
    leaf l2(w2);
    so o(w2);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "w1") == "[0:0]wand<-top.l1.a.p");
    CHECK(simTypes(am, compilation, "top", "w2") == "[0:0]wand<-top.l1.a.p");
    CHECK(simTypes(am, compilation, "top.l2", "ic") == "[0:0]wand<-top.l1.a.p");
}

TEST_CASE("Net collapsing of unpacked concatenations that mix nets and variables") {
    // The variable's elements take up their place in the port,
    // so the net after it lines up with the second element.
    auto& code = R"(
module c(input wand p[2][2]); endmodule
module top;
    logic v[2];
    wor x[2];
    c c1({v, x});
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetRangeInconsistent);
    CHECK(simTypes(am, compilation, "top.c1", "p") == "[1:0]wand [3:2]wor<-top.x");
}

TEST_CASE("Arrays connected to interconnect ports of instance arrays") {
    // An array that fits the instance array is sliced among the instances, and it's an
    // error if it doesn't.
    auto tree = SyntaxTree::fromText(R"(
module m(inout interconnect p); endmodule
module top;
    wire n[4];
    wire k[2];
    m u[1:0](.p(n));
    m v[1:0](.p(k));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PortConnArrayMismatch);

    auto connType = [&](std::string_view path) {
        auto& inst = compilation.getRoot().lookupName<InstanceSymbol>(path);
        auto expr =
            inst.getPortConnection(inst.body.findPort("p")->as<PortSymbol>())->getExpression();
        REQUIRE(expr);
        return expr->unwrapImplicitConversions().type->toString();
    };

    CHECK(connType("top.v[1]") == "logic");
}

TEST_CASE("Collapsed uwire drivers through interface ports of instances that share a body") {
    // m2 shares m1's body, so its driver of i.w is a copy made for it.
    auto& code = R"(
interface I; wire w; endinterface
module u(input uwire p); endmodule
module m(I i); assign i.w = 1; endmodule
module top;
    I i();
    m m1(i);
    m m2(i);
    u x(i.w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
}

TEST_CASE("Dynamic selects of nets connected to uwire ports aren't merged") {
    auto& code = R"(
module m(input uwire a); endmodule
module top;
    wire w[4];
    int i;
    m u(w[i]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:6:9: warning: 'uwire' net 'a' is not merged with the other side of this port connection, which is not a net with a built-in net type or a constant select of one [-Wuwire-not-merged]
    m u(w[i]);
        ^~~~
)");
}

TEST_CASE("Nets aren't merged across a port with a user-defined nettype on only one side") {
    // Such a connection is a continuous assignment from source to sink [23.3.3].
    auto& code = R"(
nettype logic [3:0] T;
module b(input wire [3:0] y); endmodule
module c(input T z); endmodule
module u(input uwire [3:0] q); endmodule

module top;
    wire [3:0] w;
    T t;
    b b1(t);
    c c1(w);
    u u1(t);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UWireNotMerged);

    CHECK(simTypes(am, compilation, "top", "w") == "[3:0]wire");
    CHECK(simTypes(am, compilation, "top", "t") == "[3:0]T");
    CHECK(simTypes(am, compilation, "top.b1", "y") == "[3:0]wire");
    CHECK(simTypes(am, compilation, "top.u1", "q") == "[3:0]uwire");
}

TEST_CASE("Output port drivers of uwire-collapsed nets are found per connection and per bit") {
    // Connections made by .* share a source range, and a port can contain both
    // a variable and a net; only the variable is a real driver.
    auto& code = R"(
module m(input uwire x);
endmodule
module m2(input uwire [1:0] x);
endmodule

module v(output wire a, output var logic b);
    assign b = 1;
endmodule

module vc(output .o({p, q}));
    var logic p;
    wire q;
    assign p = 1;
endmodule

module top;
    wire a, b;
    m m1(b);
    v v1(.*);
    v v2(.*);

    wire [1:0] w;
    m2 m3(w);
    vc c1(w);
    vc c2(w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MergedUWireDrivers);
    CHECK(diags[1].code == diag::MergedUWireDrivers);
}

TEST_CASE("Interconnects without dimensions are a single bit") {
    auto& code = R"(
module w1(input wand x); endmodule
module w2(input wire [1:0] x); endmodule
module w2o(output wire [1:0] x); endmodule
module a2(input wire [3:0] x [0:1]); endmodule
module c(input interconnect y); w1 w(y); endmodule

module top;
    interconnect u;
    w2 a(u);

    interconnect [3:0] q;
    c c1(q);

    interconnect r;
    w2o o1(r);

    interconnect s [0:1];
    a2 e(s);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::PortWidthExpand);
    CHECK(diags[1].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[2].code == diag::PortWidthTruncate);
    CHECK(diags[3].code == diag::PortWidthTruncate);
    CHECK(diags[4].code == diag::BadAssignment);

    CHECK(simTypes(am, compilation, "top", "q") == "[0:0]wand<-top.c1.w.x [3:1]interconnect");
}

TEST_CASE("Selects, aliases, and instance arrays that don't fit an interconnect") {
    auto tree = SyntaxTree::fromText(R"(
module w1(input wire x); endmodule
module w2(input wire [1:0] x); endmodule
module top;
    interconnect a;
    w1 m1(a[1]);

    interconnect b;
    interconnect [3:0] c;
    alias b = c;

    interconnect d;
    w2 m2 [1:0](d);
    interconnect [2:0] e;
    w2 m3 [1:0](e);

    interconnect f, g, h;
    alias {f, g, h} = c;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::CannotIndexScalar);
    CHECK(diags[1].code == diag::IndexOOB);
    CHECK(diags[2].code == diag::NetAliasWidthMismatch);
    CHECK(diags[3].code == diag::PortConnArrayMismatch);
    CHECK(diags[4].code == diag::PortConnArrayMismatch);
    CHECK(diags[5].code == diag::NetAliasWidthMismatch);
}

TEST_CASE("Interconnect arrays connected to arrays of instances") {
    // These are based on the example in the LRM [6.6.8].
    auto& code = R"(
nettype real realNet;
module driver_l(output wire logic out [0:1]); endmodule
module cmp_l(input wand logic in [0:1]); endmodule
module driver_r(output realNet out [0:1]); endmodule
module cmp_r(input realNet in [0:1]); endmodule

module top;
    interconnect a [0:3][0:1];
    driver_l d1 [0:3](a);
    cmp_l c1 [0:3](a);

    interconnect b [0:3][0:1];
    driver_r d2 [0:3](b);
    cmp_r c2 [0:3](b);

    interconnect c [0:1];
    driver_l d3(c);
    cmp_l c3(c);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    for (auto& diag : diags)
        CHECK(diag.code == diag::NetInconsistent);

    CHECK(simTypes(am, compilation, "top", "a") == "[7:0]wand<-top.c1[0].in");
    CHECK(simTypes(am, compilation, "top", "b") == "[7:0]realNet<-top.d2[0].out");
    CHECK(simTypes(am, compilation, "top", "c") == "[1:0]wand<-top.c1[0].in");
}

TEST_CASE("Nets of user-defined nettypes connect to a single interconnect bit") {
    auto& code = R"(
typedef real pair_t [2];
nettype logic [7:0] vnet;
nettype pair_t pnet;
module v(inout vnet p); endmodule
module r(inout pnet p); endmodule
module two(inout interconnect [1:0] p); v v1(p[1]); buf (p[0], 1'b1); endmodule

module top;
    // A single instance.
    interconnect a;
    v v1(a);
    interconnect b;
    r r1(b);

    // One bit for each instance, even if the port's data type has the same
    // width as the whole interconnect.
    interconnect [1:0] c;
    v v2 [1:0](c);
    interconnect [7:0] d;
    v v3 [7:0](d);
    interconnect [1:0] e;
    r r2 [1:0](e);

    // A single bit goes to every instance.
    interconnect f;
    v v4 [1:0](f);

    // Mixed with other nets in a concatenation.
    vnet g;
    wire w;
    two t({g, w});

    // The data type's width doesn't matter, so this is a mismatch.
    interconnect [7:0] h;
    v v5(h);

    // Only whole nets can be merged.
    vnet i;
    one o(i[3]);
endmodule
module one(input interconnect p); endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UnresolvedInterconnectBits);
    CHECK(diags[1].code == diag::PortWidthTruncate);
    CHECK(diags[2].code == diag::InterconnectPortExpr);

    CHECK(simTypes(am, compilation, "top", "a") == "[0:0]vnet<-top.v1.p");
    CHECK(simTypes(am, compilation, "top", "b") == "[0:0]pnet<-top.r1.p");
    CHECK(simTypes(am, compilation, "top", "c") == "[1:0]vnet<-top.v1.p");
    CHECK(simTypes(am, compilation, "top", "d") == "[7:0]vnet<-top.v1.p");
    CHECK(simTypes(am, compilation, "top", "e") == "[1:0]pnet<-top.r1.p");
    CHECK(simTypes(am, compilation, "top", "f") == "[0:0]vnet<-top.v1.p");
    CHECK(simTypes(am, compilation, "top", "g") == "[7:0]vnet");
    CHECK(simTypes(am, compilation, "top.t", "p") == "[0:0]wire<-top.w [1:1]vnet<-top.g");
    CHECK(simTypes(am, compilation, "top", "h") == "[0:0]vnet<-top.v1.p [7:1]interconnect");
}

TEST_CASE(
    "Interconnect diagnostics in shared bodies, after bad selects, and through shared children") {
    auto& code = R"(
module c(input wire x); endmodule
module a(input wand x); endmodule
module o(input wor x); endmodule

// Instances share a body, and only one of them has its interconnect resolved.
module m(); interconnect n; endmodule

// Collapsed into a wand net outside of a child that is shared.
module mid(input wire y); o o1(y); endmodule

module top;
    m x1();
    m x2();
    c c1(x1.n);

    interconnect [3:0] ic;
    a a1(ic[foo]);

    wire w1;
    a a2(w1);
    mid m1(w1);
endmodule
)";

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(code));
    auto compDiags = compilation.getAllDiagnostics();
    REQUIRE(compDiags.size() == 1);
    CHECK(compDiags[0].code == diag::UndeclaredIdentifier);
    compilation.freeze();

    // The interconnect behind the bad select isn't reported as unresolved.
    AnalysisManager am;
    am.analyze(compilation);
    auto diags = am.getDiagnostics();
    REQUIRE(diags.size() == 2);
    auto inconsistent = std::ranges::find(diags, diag::NetInconsistent, &Diagnostic::code);
    REQUIRE(inconsistent != diags.end());
    CHECK(std::ranges::count(diags, diag::UnresolvedInterconnect, &Diagnostic::code) == 1);
}

TEST_CASE("Net aliases with hierarchical references don't merge anything") {
    auto& code = R"(
module a(input wand x); endmodule
module o(input wor x); endmodule
module s; wire n; endmodule

module top;
    wire p;
    s s1();
    a a1(p);
    alias s1.n = p;
    o o1(s1.n);
endmodule
)";

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(code));
    auto compDiags = compilation.getAllDiagnostics();
    REQUIRE(compDiags.size() == 1);
    CHECK(compDiags[0].code == diag::NetAliasHierarchical);
    compilation.freeze();

    // Otherwise s1.n would be collapsed into a wand net and conflict with o1.
    AnalysisManager am;
    am.analyze(compilation);
    CHECK(am.getDiagnostics().empty());
}

TEST_CASE("Interconnect ports of top-level modules aren't reported as unresolved") {
    auto& code = R"(
module top(interconnect [1:0] a, input interconnect b);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());
}

TEST_CASE("Interconnect port with a bad connection isn't also unresolved") {
    auto& code = R"(
`default_nettype none
module a(input interconnect [1:0] p); endmodule
module top;
    a a1(nope);
endmodule
)";

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(code));
    auto compDiags = compilation.getAllDiagnostics();
    REQUIRE(compDiags.size() == 1);
    CHECK(compDiags[0].code == diag::UndeclaredIdentifier);
    compilation.freeze();

    AnalysisManager am;
    am.analyze(compilation);
    CHECK(am.getDiagnostics().empty());
}

TEST_CASE("Modport expression ports aren't treated as non-nets") {
    auto& code = R"(
module s(input uwire [1:0] i); endmodule
module a(input interconnect p); endmodule
interface I; wire [3:0] w; modport mp(input .x(w[1:0]), input w); endinterface
module u(I.mp ip);
    s s1(ip.x);
    a a1(ip.x[0]);
    a a2(ip.w[3]);
endmodule
module o(output wire q); assign q = 0; endmodule
module top;
    I i1();
    u u1(i1);
    o o1(i1.w[3]);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());
}

TEST_CASE("Parameters connected to interconnect ports are only a warning") {
    auto& code = R"(
module a(input interconnect p); endmodule
module top;
    localparam P = 1'b1;
    a a1(P);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InterconnectPortExpr);
}

TEST_CASE("Net declaration assignments count as drivers of merged uwire nets") {
    auto& code = R"(
module d(input wire i); assign i = 1; endmodule
module top;
    uwire x = 1;
    d d1(x);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    CHECK(std::ranges::count(diags, diag::MergedUWireDriversOwn, &Diagnostic::code) == 1);
}

TEST_CASE("Aliased uwire nets are checked for multiple drivers") {
    auto& code = R"(
module top;
    uwire c, d;
    alias c = d;
    assign c = 1;
    assign d = 0;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MergedUWireDriversOwn);
}

TEST_CASE("Nets in an alias with differing net types aren't joined") {
    auto& code = R"(
module top;
    uwire u; wire v;
    alias u = v;
    assign u = 1;
    assign v = 0;
    interconnect i; wire e;
    alias i = e;
endmodule
)";

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(code));
    auto compDiags = compilation.getAllDiagnostics();
    REQUIRE(compDiags.size() == 2);
    CHECK(compDiags[0].code == diag::NetAliasCommonNetType);
    compilation.freeze();

    AnalysisManager am;
    am.analyze(compilation);
    CHECK(am.getDiagnostics().empty());
}

TEST_CASE("Instance arrays connected to arrays of interfaces") {
    auto& code = R"(
interface I; wire w; endinterface
module tie2(inout wire a, inout wire b); alias a = b; endmodule
module mid(I i, inout wire x); tie2 j(i.w, x); endmodule
module pass(I p[1:0], inout wire [1:0] x); mid m[1:0] (p, x); endmodule
module pass2(I p[3:0], inout wire [1:0] x); mid m[1:0] (p[2:1], x); endmodule
module pass3(I p[1:0][1:0], inout wire [3:0] x); mid m[1:0][1:0] (p, x); endmodule

module top;
    wand wa; wor wo; triand ta; trior to;
    I a[1:0] ();
    mid m[1:0] (a, {wo, wa});
    I d[1:0] ();
    pass ps(d, {wo, wa});
    I e[3:0] ();
    pass2 ps2(e, {wo, wa});
    I g[1:0][1:0] ();
    mid mg[1:0][1:0] (g, {to, ta, wo, wa});
    I h[1:0][1:0] ();
    pass3 ps3(h, {to, ta, wo, wa});
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    CHECK(diags.empty());

    auto type = [&](std::string_view inst) {
        auto result = simTypes(am, compilation, inst, "w");
        return result.substr(0, result.find('<'));
    };
    CHECK(type("top.a[0]") == "[0:0]wand");
    CHECK(type("top.a[1]") == "[0:0]wor");
    CHECK(type("top.d[0]") == "[0:0]wand");
    CHECK(type("top.d[1]") == "[0:0]wor");
    CHECK(type("top.e[0]") == "[0:0]wire");
    CHECK(type("top.e[1]") == "[0:0]wand");
    CHECK(type("top.e[2]") == "[0:0]wor");
    CHECK(type("top.e[3]") == "[0:0]wire");
    CHECK(type("top.g[0][0]") == "[0:0]wand");
    CHECK(type("top.g[0][1]") == "[0:0]wor");
    CHECK(type("top.g[1][0]") == "[0:0]triand");
    CHECK(type("top.g[1][1]") == "[0:0]trior");
    CHECK(type("top.h[0][0]") == "[0:0]wand");
    CHECK(type("top.h[0][1]") == "[0:0]wor");
    CHECK(type("top.h[1][0]") == "[0:0]triand");
    CHECK(type("top.h[1][1]") == "[0:0]trior");
}

TEST_CASE("Merged uwire drivers in a shared body are reported per instance") {
    auto& code = R"(
module drv(output wire o); assign o = 1; endmodule
module snk(input uwire i); endmodule
module subA(input wire x);
    snk s(x); drv d1(x); drv d2(x);
endmodule
module subB(input wire y);
    snk s(y); drv d1(y); drv d2(y);
endmodule
module top;
    wire a, b;
    subA sa(a);
    subB sb(b);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:2:35: warning: 'top.a' is collapsed into 'uwire' net 'i', which has multiple drivers [-Wuwire-merged-drivers]
module drv(output wire o); assign o = 1; endmodule
                                  ^
source:2:35: note: driven here
module drv(output wire o); assign o = 1; endmodule
                                  ^
source:11:10: note: 'a' declared here
    wire a, b;
         ^
source:3:24: note: 'i' declared here
module snk(input uwire i); endmodule
                       ^
source:2:35: warning: 'top.b' is collapsed into 'uwire' net 'i', which has multiple drivers [-Wuwire-merged-drivers]
module drv(output wire o); assign o = 1; endmodule
                                  ^
source:2:35: note: driven here
module drv(output wire o); assign o = 1; endmodule
                                  ^
source:11:13: note: 'b' declared here
    wire a, b;
            ^
source:3:24: note: 'i' declared here
module snk(input uwire i); endmodule
                       ^
)");
}

TEST_CASE("Merged uwire driver diagnostics name the uwire net") {
    auto& code = R"(
module m(input uwire x); endmodule
module d(input wire i); assign i = 1; endmodule
module top;
    wire w;
    m m1(w);
    assign w = 0;
    assign w = 1;

    uwire u;
    d d1(u);
    assign u = 0;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:3:32: warning: input net port 'i' coerced to 'inout' [-Wport-coercion]
module d(input wire i); assign i = 1; endmodule
                               ^
source:3:21: note: declared here
module d(input wire i); assign i = 1; endmodule
                    ^
source:8:12: warning: 'top.w' is collapsed into 'uwire' net 'x', which has multiple drivers [-Wuwire-merged-drivers]
    assign w = 1;
           ^
source:7:12: note: driven here
    assign w = 0;
           ^
source:5:10: note: 'w' declared here
    wire w;
         ^
source:2:22: note: 'x' declared here
module m(input uwire x); endmodule
                     ^
source:12:12: warning: 'uwire' net 'top.u' has multiple drivers through the nets collapsed into it [-Wuwire-merged-drivers]
    assign u = 0;
           ^
source:3:32: note: driven here
module d(input wire i); assign i = 1; endmodule
                               ^
)");
}

TEST_CASE("Mixed nettypes through an interconnect are reported once per net") {
    auto& code = R"(
nettype logic lnet;
module w_in(input wire i); endmodule
module mid(input interconnect p);
    w_in x(p);
    w_in y(p);
    w_in z(p);
endmodule
module top;
    lnet l;
    mid m1(l);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:11:12: error: interconnect joins a 'lnet' net with a 'wire' net; a user-defined nettype can only be joined with nets of the same nettype
    mid m1(l);
           ^
source:10:10: note: declared here
    lnet l;
         ^
)");
}

TEST_CASE("Net range inconsistency uses the connection's indices") {
    auto& code = R"(
module m(input wand [1:0] p); endmodule
module top;
    wor [0:3] v;
    m m1(v);
    wor [7:4] w;
    m m2(w);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:5:10: warning: net type 'wor' of connection bits [2:3] is inconsistent with net type 'wand' of corresponding port range [-Wnet-inconsistent]
    m m1(v);
         ^
source:2:27: note: declared here
module m(input wand [1:0] p); endmodule
                          ^
source:7:10: warning: net type 'wor' of connection bits [5:4] is inconsistent with net type 'wand' of corresponding port range [-Wnet-inconsistent]
    m m2(w);
         ^
source:2:27: note: declared here
module m(input wand [1:0] p); endmodule
                          ^
)");
}

TEST_CASE("Interface port arrays connected to arrays of the opposite direction") {
    // The port's elements match the connected ones left to left, so ip[1]
    // of each one is a[1] and b[1].
    auto& code = R"(
interface ifc; wire [1:0] n; endinterface
module t0(input tri0 [1:0] a); endmodule
module t1(input tri1 [1:0] a); endmodule
module tA(input wand [1:0] a); endmodule
module tr(input wor [1:0] a); endmodule
module d(ip); ifc ip[0:1]; tr k(ip[1].n); endmodule
module top;
    ifc a[2:0]();
    t0 m0(a[0].n); t1 m1(a[1].n); tA m2(a[2].n);
    d x(a[2:1]);
    ifc b[1:0]();
    d y(b);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    analyze(code, compilation, am);
    CHECK(simTypes(am, compilation, "top.x.k", "a") == "[1:0]tri1<-top.m1.a");
    CHECK(simTypes(am, compilation, "top.y.k", "a") == "[1:0]wor");
    CHECK(simTypes(am, compilation, "top.b[0]", "n") == "[1:0]wor<-top.x.k.a");
    CHECK(simTypes(am, compilation, "top.b[1]", "n") == "[1:0]wire");
}

TEST_CASE("Top-level instance that shares a body with an instance in another top") {
    auto& code = R"(
module sink(inout wand p); endmodule
module inner(inout wire io); wire w; sink s1(io), s2(w); endmodule
module a_top; wire t; inner i(t); endmodule
)";

    // a_top is elaborated first, so the top-level instance of inner uses the body from
    // a_top.i and its own body is never elaborated.
    CompilationOptions options;
    options.topModules = {"a_top"sv, "inner"sv};

    Compilation compilation(options);
    AnalysisManager am;
    analyze(code, compilation, am);

    auto tops = compilation.getRoot().topInstances;
    REQUIRE(tops.size() == 2);
    CHECK(tops[1]->name == "inner");
    CHECK(tops[1]->getCanonicalBody());

    CHECK(simTypes(am, compilation, "inner", "io") == "[0:0]wand<-a_top.i.s1.p");
    CHECK(simTypes(am, compilation, "inner", "w") == "[0:0]wand<-a_top.i.s1.p");
    CHECK(simTypes(am, compilation, "a_top", "t") == "[0:0]wand<-a_top.i.s1.p");
}

TEST_CASE("Instance arrays connected through a modport of an interface port") {
    auto& code = R"(
interface I; wire w; modport mp(inout w); endinterface
module d(inout wand q); endmodule
module leaf(I.mp p); d d1(p.w); endmodule
module mid(I ip); leaf u[2](.p(ip.mp)); endmodule
module top; I a(), b(); mid m1(a), m2(b); endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    analyze(code, compilation, am);
    CHECK(simTypes(am, compilation, "top.a", "w") == "[0:0]wand<-top.m1.u[0].d1.q");
    CHECK(simTypes(am, compilation, "top.b", "w") == "[0:0]wand<-top.m1.u[0].d1.q");
}

TEST_CASE("Merged uwire drivers at the same location in different classes are all reported") {
    // Both classes are driven by the same assignment in m2's body, so the two
    // diagnostics share a location but name different nets. Neither should be
    // dropped, with or without instance caching.
    auto& code = R"(
module m2(.p0({n0, n0}), .p1(n0));
    input n0; wire n0;
    assign n0 = 1'b0;
endmodule
module m1(.p0({n4, n3}));
    uwire n0;
    input n3, n4; wire n3, n4;
    m2 u0(.p0({n0, n3}), .p1(n4));
endmodule
module top;
    wire [1:0] n0;
    uwire n4;
    m1 u0[0:1](.p0(n0));
    for (genvar g = 0; g < 2; g++) begin : u1_g
        m2 u1(.p0({n4, n4}), .p1(n4));
    end
endmodule
)";

    for (auto flags : {CompilationFlags::None, CompilationFlags::DisableInstanceCaching}) {
        CompilationOptions coptions;
        coptions.flags |= flags;
        Compilation compilation(coptions);
        AnalysisManager am;
        auto diags = analyze(code, compilation, am);
        CHECK(std::ranges::count(diags, diag::MergedUWireDrivers, &Diagnostic::code) == 2);
    }
}

TEST_CASE("Merged uwire driver diagnostics name nets by their full paths") {
    // Nets in generate blocks and instance array elements of shared bodies,
    // and different bits of one net, are each reported on their own.
    auto check = [](std::string_view code, std::vector<std::string> expected) {
        for (auto flags : {CompilationFlags::None, CompilationFlags::DisableInstanceCaching}) {
            CompilationOptions coptions;
            coptions.flags |= flags;
            Compilation compilation(coptions);
            AnalysisManager am;
            auto diags = analyze(std::string(code), compilation, am);

            std::vector<std::string> names;
            for (auto& diag : diags) {
                if (diag.code == diag::MergedUWireDrivers ||
                    diag.code == diag::MergedUWireDriversOwn) {
                    names.push_back(std::get<std::string>(diag.args[0]));
                }
            }
            std::ranges::sort(names);
            CHECK(names == expected);
        }
    };

    // The interconnect ports keep these bodies from being shared.
    check(R"(
module drv(output wire o); assign o = 1; endmodule
module snk(input uwire u); endmodule
module sub(inout wire z, inout interconnect i);
    snk k(z); drv d1(z); drv d2(z);
endmodule
module wrap(inout interconnect i);
    sub s[1:0] ();
    if (1) begin : g
        sub gs ();
    end
endmodule
module top;
    wrap w1();
    wrap w2();
endmodule
)",
          {"top.w1.g.gs.z", "top.w1.s[0].z", "top.w1.s[1].z", "top.w2.g.gs.z", "top.w2.s[0].z",
           "top.w2.s[1].z"});

    // Instances of a shared body that aren't connected to anything are only
    // reported once.
    check(R"(
module drv(output wire o); assign o = 1; endmodule
module snk(input uwire u); endmodule
module sub(.q1(z), .q2(z)); inout wire z;
    snk k(z); drv d1(z); drv d2(z);
endmodule
module top;
    sub s1();
    sub s2();
endmodule
)",
          {"o"});

    check(R"(
module drv(output wire o); assign o = 1; endmodule
module snk(input uwire i); endmodule
module sub(input wire x);
    snk s(x); drv d1(x); drv d2(x);
endmodule
module top;
    for (genvar g = 0; g < 2; g++) begin : gen
        wire e;
        sub su(e);
    end
endmodule
)",
          {"top.gen[0].e", "top.gen[1].e"});

    check(R"(
module drv(output wire o); assign o = 1; endmodule
module snk(input uwire u); endmodule
module sub(.q1(z), .q2(z)); inout wire z;
    snk k(z); drv d1(z); drv d2(z);
endmodule
module wrap(input wire [1:0] y);
    sub s[1:0] (y, y);
endmodule
module top;
    wire [1:0] a, b;
    wrap w1(a);
    wrap w2(b);
endmodule
)",
          {"top.a[0]", "top.a[1]", "top.b[0]", "top.b[1]"});

    // Elements of unpacked and packed arrays, where only a[0] and b[0][0]
    // have two drivers.
    check(R"(
module drv(output wire o); assign o = 1; endmodule
module snk(input uwire u); endmodule
module sub2(.q1(z), .q2(z)); inout wire z;
    snk k(z); drv d1(z); drv d2(z);
endmodule
module sub1(inout wire z);
    snk k(z); drv d1(z);
endmodule
module wrap(input wire y [1:0], input wire [1:0][1:0] p);
    sub2 s0 (y[0], y[0]);
    sub1 s1 (y[1]);
    sub2 s2 (p[0], p[0]);
    sub1 s3 (p[1]);
endmodule
module top;
    wire a [1:0];
    wire [1:0][1:0] b;
    wrap w1(a, b);
endmodule
)",
          {"top.a[0]", "top.b[0][0]"});
}

TEST_CASE("Different mixed nettype joins through one interconnect are each reported") {
    auto& code = R"(
nettype logic lnet;
nettype logic mnet;
module w_in(input wire i); endmodule
module m_in(input mnet i); endmodule
module mid(input interconnect p);
    w_in x(p);
    w_in z(p);
    m_in y(p);
endmodule
module top;
    lnet l;
    mid m1(l);
endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    CHECK(std::ranges::count(diags, diag::InterconnectMixedNetTypes, &Diagnostic::code) == 2);
}

TEST_CASE("Drivers of uwire nets connected to inout ports") {
    // An inout port isn't a driver unless something inside drives it.
    auto& code = R"(
module quiet(inout uwire p); endmodule
module drv(inout uwire p); assign p = 1; endmodule
module out(output uwire p); assign p = 1; endmodule
module mid(inout uwire p); drv d(p); endmodule

module top;
    uwire ok1, ok2, ok3, bad1, bad2, bad3;
    uwire [1:0] ok4, bad4;

    quiet q1(ok1), q2(ok1);
    assign ok1 = 1;

    mid m1(ok2);
    quiet q3(ok2);

    out o1(ok3);
    quiet q4(ok3);

    drv d1(ok4[0]), d2(ok4[1]);

    drv d3(bad1);
    assign bad1 = 1;

    mid m2(bad2), m3(bad2);

    // Both drivers are on the same net, so this should only be reported once.
    quiet q5(bad3);
    assign bad3 = 1;
    assign bad3 = 0;

    drv d4(bad4[1]);
    assign bad4 = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    std::vector<std::string> names;
    for (auto& diag : diags) {
        CHECK((diag.code == diag::MergedUWireDrivers || diag.code == diag::MergedUWireDriversOwn ||
               diag.code == diag::MultipleUWireDrivers));
        names.push_back(std::get<std::string>(diag.args[0]));
    }
    std::ranges::sort(names);
    CHECK(names == std::vector<std::string>{"bad3", "p", "top.bad1", "top.bad4[1]"});
}

TEST_CASE("Inout connections to interface nets in instances that share a body") {
    // Each interface net has one driver. The inout connections don't count.
    auto& code = R"(
interface I; wire w; endinterface
module sink(input uwire u); endmodule
module quiet(inout wire p); endmodule
module m(I i); quiet q(i.w); sink s(i.w); endmodule
module top;
    I i1(), i2();
    m m1(i1);
    m m2(i2);
    assign i1.w = 1;
    assign i2.w = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager am;

    auto diags = analyze(code, compilation, am);
    CHECK_DIAGS_EMPTY;
}

// Gets the code and the first argument (if it's a string) of each diagnostic,
// ignoring the coercion warnings for multiply driven ports.
static std::vector<std::pair<DiagCode, std::string>> mergeDiags(std::string_view code) {
    Compilation compilation;
    AnalysisManager am;
    std::vector<std::pair<DiagCode, std::string>> results;
    for (auto& diag : analyze(std::string(code), compilation, am)) {
        if (diag.code == diag::OutputPortCoercion || diag.code == diag::InputPortCoercion)
            continue;

        auto arg = diag.args.empty() ? nullptr : std::get_if<std::string>(&diag.args[0]);
        results.push_back({diag.code, arg ? *arg : ""});
    }
    return results;
}

using MergeDiags = std::vector<std::pair<DiagCode, std::string>>;

TEST_CASE("Output connections to interface nets merge instead of driving") {
    // Through a modport.
    CHECK(mergeDiags(R"(
interface I; uwire w; modport mp(output w); endinterface
module leaf(output wire q); assign q = 1; endmodule
module m(I.mp ip); leaf l(.q(ip.w)); endmodule
module top; I i0(); m a(i0); endmodule
)")
              .empty());

    // In the second of two instances that share a body.
    CHECK(mergeDiags(R"(
interface I; uwire w; endinterface
module leaf(output wire q); assign q = 1; endmodule
module leafi(inout wire q); endmodule
module m(I ip); leaf l(.q(ip.w)); endmodule
module top; I i0(), i1(); m a(i0); m b(i1); leafi x(i1.w); endmodule
)")
              .empty());
}

TEST_CASE("Merged uwire drivers through interface ports drive the right instance") {
    const auto defs = R"(
interface I; wire w; endinterface
module d(I ip); assign ip.w = 1; endmodule
module u(input uwire x); endmodule
)"s;

    CHECK(
        mergeDiags(defs + "module top; I a(), b(); d d1(a), d2(a); u u1(b.w); endmodule").empty());
    CHECK(mergeDiags(defs + "module top; I a(), b(); d d1(b), d2(b); u u1(b.w); endmodule") ==
          MergeDiags{{diag::MergedUWireDrivers, "top.b.w"}});
}

TEST_CASE("Merged uwire drivers through explicit modport ports") {
    auto result = mergeDiags(R"(
module u(input uwire x); endmodule
interface I;
    wire [3:0] w;
    modport mp(output .x(w[1:0]), output .y({w[3], w[2]}));
endinterface
module d(I p); assign p.w[3] = 1; endmodule
module e(I.mp p); assign p.x[1] = 1; assign p.x = 2; assign p.y[1] = 1; endmodule
module f(I.mp p); e e1(p); endmodule
module top;
    I i(), j(), k();
    f f1(i.mp); f f2(j); f f3(k);
    d d1(k);
    u u1(i.w[1]), u2(j.w[1]), u3(k.w[3]), u4(j.w[3]);
endmodule
)");
    std::ranges::sort(result, {}, [](auto& p) { return p.second; });
    CHECK(result == MergeDiags{{diag::MergedUWireDrivers, "top.i.w[1]"},
                               {diag::MergedUWireDrivers, "top.j.w[1]"},
                               {diag::MergedUWireDrivers, "top.k.w[3]"}});
}

TEST_CASE("Merged uwire drivers from clocking blocks, checkers, and patterns") {
    CHECK(mergeDiags(R"(
module u(input uwire x); endmodule
checker c(input logic a, output logic q); assign q = a; endchecker
module top(input clk);
    wire a, b, e, f;
    logic v;
    u u1(a), u2(b), u3(e);

    assign a = 1;
    clocking cb @(posedge clk); output a; endclocking

    assign b = 1;
    c c1(v, b);

    assign e = 1;
    assign '{e, f} = 2'b1;
endmodule
)") == MergeDiags{{diag::MergedUWireDrivers, "top.a"},
                  {diag::MergedUWireDrivers, "top.b"},
                  {diag::MergedUWireDrivers, "top.e"}});
}

TEST_CASE("One assignment to bits that are joined together is several uwire drivers") {
    const auto defs = R"(
module u(input uwire x); endmodule
module two(inout wire [1:0] p); assign p = 0; endmodule
)"s;

    CHECK(mergeDiags(defs + R"(
module top; wire [1:0] w; alias w[0] = w[1]; assign w = 0; u u1(w[0]); endmodule
)") == MergeDiags{{diag::MergedUWireDrivers, "top.w[1]"}});
    CHECK(mergeDiags(defs + "module top; wire w; two t(.p({w, w})); u u1(w); endmodule") ==
          MergeDiags{{diag::MergedUWireDrivers, "top.w"}});
}

TEST_CASE("Merged uwire drivers inside of shared bodies of the same module") {
    // The two kinds of mid have separate bodies, and the error is in both.
    auto& code = R"(
interface D(output wire o); assign o = 1; endinterface
interface S(input uwire x); endinterface
interface I; wire w; D d1(w), d2(w); S s(w); endinterface
module mid #(parameter N = 1); I i(); wire [N-1:0] n; endmodule
module top; mid #(1) a1(), a2(); mid #(2) b1(), b2(); endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MergedUWireDrivers);

    // This is only set if some of the instances don't have the error.
    CHECK(!diags[0].coalesceCount);
}

TEST_CASE("Merged uwire drivers inside of shared bodies name the module") {
    // Two modules that make the same mistake are both reported.
    const auto defs = R"(
module drv(output wire o); assign o = 1; endmodule
module u(input uwire x); endmodule
)"s;
    CHECK(mergeDiags(defs + R"(
module A; wire w; u u1(w); drv d1(w); drv d2(w); endmodule
module B; wire w; u u1(w); drv d1(w); drv d2(w); endmodule
module top; A a1(), a2(); B b1(), b2(); endmodule
)") == MergeDiags{{diag::MergedUWireDrivers, "A.w"}, {diag::MergedUWireDrivers, "B.w"}});

    // The interface isn't shared, but the module it's in is.
    CHECK(mergeDiags(R"(
interface J(inout wire p); assign p = 1; endinterface
interface I; uwire w; J j(w); assign w = 1; endinterface
module mid; I i(); endmodule
module top; mid m1(); mid m2(); endmodule
)") == MergeDiags{{diag::MergedUWireDriversOwn, "mid.i.w"}});

    // A net that isn't in any instance.
    CHECK(mergeDiags(R"(
uwire g;
module drv(inout wire p); assign p = 1; endmodule
module top; drv d1(g); assign g = 1; endmodule
)") == MergeDiags{{diag::MergedUWireDriversOwn, "g"}});
}

TEST_CASE("Uwire ports that use their default value have nothing to merge with") {
    CHECK(mergeDiags(R"(
module sub(input uwire en = 1'b1); endmodule
module top; sub s1(); sub s2(.en(1'b0)); endmodule
)") == MergeDiags{{diag::UWireNotMerged, "en"}});
}

TEST_CASE("Interconnect ports connected to narrower expressions are resolved") {
    CHECK(mergeDiags(R"(
module sub(input interconnect [1:0] p); endmodule
module top; sub s1('1); sub s2(1'b1); endmodule
)") == MergeDiags{{diag::InterconnectPortExpr, "p"}, {diag::InterconnectPortExpr, "p"}});
}

TEST_CASE("Interconnects in invalid port concatenations aren't also unresolved") {
    for (auto code : {R"(
module m(.p({a, b})); input interconnect [1:0] a; input wire b; endmodule
module top; wire [2:0] w; m m1(w); endmodule
)",
                      R"(
module m(.p({a, b})); input wire [1:0] a; input wire b; endmodule
module top; interconnect [2:0] w; m m1(w); endmodule
)"}) {
        Compilation compilation;
        compilation.addSyntaxTree(SyntaxTree::fromText(code));
        CHECK(compilation.getAllDiagnostics().size() == 1);
        compilation.freeze();

        AnalysisManager am;
        am.analyze(compilation);
        CHECK(am.getDiagnostics().empty());
    }
}

TEST_CASE("Implicit connections of nets with the same declared type are only a warning") {
    CHECK(mergeDiags(R"(
module leaf(input uwire u); endmodule
module mid(inout wand p); leaf l(p); endmodule
module top; wand p; mid m(.p); endmodule
)") == MergeDiags{{diag::NetInconsistent, "wand"}, {diag::NetInconsistent, "wand"}});
}

TEST_CASE("Packed interconnects in interfaces with several instances") {
    CHECK(mergeDiags(R"(
interface I; interconnect [1:0] w; endinterface
module leaf(output wire [1:0] p); endmodule
module m(I ip); leaf l(.p(ip.w)); endmodule
module top; I i0(), i1(); m a(i0); m b(i1); endmodule
)")
              .empty());
}

TEST_CASE("Net collapsing through package nets") {
    // Both instances of sh connect to the same net, so a and b are joined.
    auto& code = R"(
package P; wire pw; endpackage
module t(.p(i), .q(i)); inout i; wire i; endmodule
module sh(inout wire x); t t1(x, P::pw); endmodule
module d(inout wand w); endmodule
module c(inout wor w); endmodule
module top; wire a, b; sh s1(a); sh s2(b); c c1(a); d d1(b); endmodule
)";

    Compilation compilation;
    AnalysisManager am;
    auto diags = analyze(code, compilation, am);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetInconsistent);

    auto net = compilation.getPackage("P")->find("pw");
    REQUIRE(net);
    SmallVector<SimulatedNetRange> ranges;
    am.getSimulatedNetTypes(net->as<NetSymbol>(), {}, ranges);
    REQUIRE(ranges.size() == 1);
    CHECK(ranges[0].netType->netKind == NetType::WOr);
}

TEST_CASE("Simulated net types of several designs in one analysis manager") {
    auto parse = [](Compilation& comp, std::string_view type) {
        comp.addSyntaxTree(
            SyntaxTree::fromText(fmt::format("module leaf(inout {} p); endmodule\n"
                                             "module top; wire w; leaf l(w); endmodule",
                                             type)));
        comp.getAllDiagnostics();
        comp.freeze();
    };

    Compilation c1, c2, c3;
    parse(c1, "wand");
    parse(c2, "wor");
    parse(c3, "wire");

    AnalysisManager am;
    am.analyze(c1);
    am.analyze(c2);
    am.analyze(c3);
    CHECK(simTypes(am, c1, "top", "w") == "[0:0]wand<-top.l.p");
    CHECK(simTypes(am, c2, "top", "w") == "[0:0]wor<-top.l.p");
    CHECK(simTypes(am, c3, "top", "w") == "[0:0]wire");
}
