// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

TEST_CASE("user-defined primitives") {
    auto tree = SyntaxTree::fromText(R"(
primitive srff (q, s, r);
    output q; reg q;
    input s, r;
    initial q = 1'b1;
    table
        // s r q q+
        1 0 : ? : 1 ;
        f 0 : 1 : - ;
        0 r : ? : 0 ;
        0 f : 0 : - ;
        1 1 : ? : 0 ;
        p ? : ? : 0 ;
        n ? : ? : - ;
        ? n : ? : 0 ;
        ? p : ? : 0 ;
    endtable
endprimitive : srff

primitive p2 (output reg a = 1'bx, input b, input c);
    table 00:0:0; endtable
endprimitive

module m;
    logic q;
    srff sf1(q, 1, 0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("UDP with wildcard ports from an extern declaration") {
    auto tree = SyntaxTree::fromText(R"(
extern primitive s1(output reg o, input a);
primitive s1(.*);
    table
        0 : ? : 1;
        r : ? : 0;
        1 : ? : -;
    endtable
endprimitive

extern primitive c1(output o, input a);
primitive c1(.*);
    table
        0 : 1;
        1 : 0;
    endtable
endprimitive

extern primitive s2(output reg o, input a);
primitive s2(.*);
    table
        0 : 1;
    endtable
endprimitive

extern primitive c2(output o, input a);
primitive c2(.*);
    table
        0 : 1 : 1;
        (01) : 0;
        1 : -;
    endtable
endprimitive

module top;
    wire o1, o2, o3, o4;
    reg a;
    s1 u1(o1, a);
    c1 u2(o2, a);
    s2 u3(o3, a);
    c2 u4(o4, a);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Ignore the off-by-default warnings about incomplete tables.
    Diagnostics diags;
    for (auto& diag : compilation.getAllDiagnostics()) {
        if (diag.code != diag::UdpCoverage)
            diags.push_back(diag);
    }

    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::UdpSequentialState);
    CHECK(diags[1].code == diag::UdpCombState);
    CHECK(diags[2].code == diag::UdpEdgeInComb);
    CHECK(diags[3].code == diag::UdpInvalidMinus);
}

TEST_CASE("Gates") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire foo;
    wire a, b, c;
    pullup (supply0, pull1) (foo);
    pmos #3 asdf [3:0][4][5] (foo, 1'b1, 1'b0), blah (foo, 1, 0), (foo, 1, 0);
    rtranif1 (foo, foo, 1), asdf2(foo, foo, 0);

    pmos #6 (a, b, c);

    and (a, 1, 0, 1, 0, 0, 0, 1, 0);
    buf (a, b, c, 1);

    logic [3:0] out, in, en;
    bufif0 ar[3:0] (out, in, en);

    wire [7:0] value1;
    wire [7:0] value2;
    cmos buffer[7:0](value2, value1, 1'b1, 1'b0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("UDP errors") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1 (input a, b, output c);
    output b;
    table 00:0; endtable
endprimitive

primitive p1 (output a, input b);
    table 0:0; endtable
endprimitive

primitive p2 (output a);
    table 00:0; endtable
endprimitive

primitive p3 (a, b);
    input b;
    output a;
    output reg a;
    table 0:0:0; endtable
endprimitive

primitive p4 (a, b);
    input b;
    output a;
    reg a;
    reg a;
    input c;
    output d;
    table 0:0:0; endtable
endprimitive

primitive p5 (a, b);
    reg a;
    input b;
    output reg a;
    table 0:0:0; endtable
endprimitive

primitive p6 (a, b, c);
    input b;
    output a;
    reg b;
    table 00:0:0; endtable
endprimitive

primitive p7 (a, b, c);
    output b;
    output a;
    initial a = 1;
    table 00:0; endtable
endprimitive

primitive p8 (a, b);
    output reg a = 1;
    input b;
    initial a = 1'bx;
    table 0:0:0; endtable
endprimitive

primitive p9 (a, b);
    output reg a;
    input b;
    initial c = 1'bx;
    table 0:0:0; endtable
endprimitive

primitive p10 (a, b);
    output reg a;
    input b;
    initial a = 3;
    table 0:0:0; endtable
endprimitive

module p10; endmodule

module m;
endmodule

primitive m(output a, input b);
    table 0:0; endtable
endprimitive

primitive p11 (a, b);
    output reg a;
    input b;
    initial a = 1'b1;
    table 0: endtable
endprimitive

primitive p12 (a, b, c);
    output reg a;
    input b, c;
    table
        000:0:0;
        0:0:0;
    endtable
endprimitive

primitive p13 (a, b, c);
    output reg a;
    input b, c;
    table
        0(10):0:0;
        0f:0:1;
    endtable
endprimitive

primitive p14 (a, b, c);
    output reg a;
    input b, c;
    table
        xx:0:0;
    endtable
endprimitive

primitive p15 (a, b);
    output a;
    input b;
    table
        0:0;
        0:1;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 27);
    CHECK(diags[0].code == diag::PrimitiveOutputFirst);
    CHECK(diags[1].code == diag::PrimitiveAnsiMix);
    CHECK(diags[2].code == diag::DuplicateDefinition);
    CHECK(diags[3].code == diag::PrimitiveTwoPorts);
    CHECK(diags[4].code == diag::PrimitivePortDup);
    CHECK(diags[5].code == diag::PrimitiveRegDup);
    CHECK(diags[6].code == diag::PrimitivePortUnknown);
    CHECK(diags[7].code == diag::PrimitivePortUnknown);
    CHECK(diags[8].code == diag::PrimitivePortDup);
    CHECK(diags[9].code == diag::PrimitivePortMissing);
    CHECK(diags[10].code == diag::PrimitiveRegInput);
    CHECK(diags[11].code == diag::UdpCombState);
    CHECK(diags[12].code == diag::PrimitivePortMissing);
    CHECK(diags[13].code == diag::PrimitiveDupOutput);
    CHECK(diags[14].code == diag::PrimitiveInitialInComb);
    CHECK(diags[15].code == diag::PrimitiveDupInitial);
    CHECK(diags[16].code == diag::PrimitiveWrongInitial);
    CHECK(diags[17].code == diag::PrimitiveInitVal);
    CHECK(diags[18].code == diag::Redefinition);
    CHECK(diags[19].code == diag::Redefinition);
    CHECK(diags[20].code == diag::ExpectedUdpSymbol);
    CHECK(diags[21].code == diag::UdpWrongInputCount);
    CHECK(diags[22].code == diag::UdpWrongInputCount);
    CHECK(diags[23].code == diag::UdpCoverage);
    CHECK(diags[24].code == diag::UdpDupDiffOutput);
    CHECK(diags[25].code == diag::UdpAllX);
    CHECK(diags[26].code == diag::UdpDupDiffOutput);
}

TEST_CASE("UDP instances error checking") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1 (output a, input b);
    table 0:0; endtable
endprimitive

module m;
    logic foo[3];
    wire a, b;
    p1 #(3, 4) (a, b);
    p1 #(foo) (a, b);
    p1 #(.baz(1), .bar(2)) (a, b);
    p1 #(3, 4, 5) (a, b);
    p1 #3 (a, b);
    p1 (supply0, strong1) #(1:2:3, 3:2:1) asdf(a, b);
    p1 (,);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::DelayNotNumeric);
    CHECK(diags[1].code == diag::ExpectedNetDelay);
    CHECK(diags[2].code == diag::Delay3UdpNotAllowed);
    CHECK(diags[3].code == diag::EmptyUdpPort);
    CHECK(diags[4].code == diag::EmptyUdpPort);
}

TEST_CASE("Module mixup with primitive instance") {
    auto tree = SyntaxTree::fromText(R"(
module n;
endmodule

module m;
    n #  3 n1();
    n (supply0, strong1) n2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InstanceWithDelay);
    CHECK(diags[1].code == diag::InstanceWithStrength);
}

TEST_CASE("Module escaped name instead of primitive") {
    auto tree = SyntaxTree::fromText(R"(
module \and (output a, input b, c);
endmodule

module m;
    wire a1, b1, c1, a2, b2, c2;
    \and a(a1, b1, c1);
    and (a2, b2, c2);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("UDP body errors") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1 (q, s, r);
    output q; reg q;
    input s, r;
    initial q = 1'b1;
    table
        // s r q q+
        zx : (10) : 1 ;
        f 0 : 1 : - ;
        (1r) x : ? : 0 ;
        (111) x : 0 : - ;
        1 1 : ? : 01 ;
        1 1 : * : 1;
        1 - : 0 : 1;
        1 1 : - : 1;
        1 1 : 1 : ?;
        rr : 1 : 1;
        1 1 : 1;
    endtable
endprimitive

primitive p2 (q, s, r);
    output q;
    input s, r;
    table
        1 1 : 1 : 1;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 13);
    CHECK(diags[0].code == diag::UdpCoverage);
    CHECK(diags[1].code == diag::UdpInvalidSymbol);
    CHECK(diags[2].code == diag::UdpInvalidTransition);
    CHECK(diags[3].code == diag::UdpInvalidEdgeSymbol);
    CHECK(diags[4].code == diag::UdpTransitionLength);
    CHECK(diags[5].code == diag::UdpSingleChar);
    CHECK(diags[6].code == diag::UdpInvalidInputOnly);
    CHECK(diags[7].code == diag::UdpInvalidMinus);
    CHECK(diags[8].code == diag::UdpInvalidMinus);
    CHECK(diags[9].code == diag::UdpInvalidOutput);
    CHECK(diags[10].code == diag::UdpDupTransition);
    CHECK(diags[11].code == diag::UdpSequentialState);
    CHECK(diags[12].code == diag::UdpCombState);
}

TEST_CASE("UDP row error checking regress") {
    auto tree = SyntaxTree::fromText(R"(
module test;
   wire q, e;
   reg  a, b;
   drec #1 rec(q, a, b);
   edet det (e, q);

   reg	error;
   initial
     begin
	error = 0;
	#2;
	forever @(e)
	  if (e !== 1'bx) begin
	     error = 1;
	     $display("%0d: FAILED: e=%b", $time, e);
	  end
     end

   always @(q)
     $display("%d: q=%b", $time, q);

   initial
     begin
	a = 0;
	b = 1;
	#3;
	a = 1;
	b = 0;
	#2;
	a = 0;
	b = 1;
	#3;
	if (!error)
	  $display("PASSED");
     end
endmodule

primitive drec (q, a, b);
   output        q;
   input  a, b;
   table
          1  0 : 1 ;
          0  1 : 0 ;
   endtable
endprimitive

primitive edet (q, i);
   output           q;
   input  i;
   reg	        q;
   table
         (?x) : ? : 1;
         (x?) : ? : 0;
         (??) : ? : -;
   endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    // The edet table has a conflict: for a (0x) transition with a current state
    // of 0, the (?x) row gives 1 but the (??) row keeps the state at 0.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UdpDupDiffOutput);
}

TEST_CASE("UDP table rows with no input fields") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1(output o, input a);
  table
    : 1 ;
  endtable
endprimitive

primitive p2(output reg o, input a);
  table
    : 0 : 1 ;
  endtable
endprimitive

primitive p3(output o, input a);
  table
    0 : 0 ;:
  endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ExpectedUdpSymbol);
    CHECK(diags[1].code == diag::ExpectedUdpSymbol);
    CHECK(diags[2].code == diag::ExpectedUdpSymbol);
    CHECK(diags[3].code == diag::ExpectedToken);
}

TEST_CASE("Primitive with large number of inputs") {
    auto tree = SyntaxTree::fromText(R"(
 primitive p(output o, input i0, i1, i2, i3, i4, i5, i6, i7,
                             i8, i9, i10, i11, i12, i13, i14,
                             i15, i16, i17, i18, i19, i20);
   table
     bbbbbbbbbbbbbbbbbbbbb:1;
   endtable
 endprimitive

 module top;
   p p1(o, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10,
           i11, i12, i13, i14, i15, i16, i17, i18, i19, i20);
 endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    auto diags = compilation.getAllDiagnostics().filter({diag::ImplicitNet});
    CHECK(diags.empty());
}

TEST_CASE("More UDP overlapping row errors") {
    auto tree = SyntaxTree::fromText(R"(
primitive p(output reg o, input a, b);
  table
    *x:1:1;
    (x1)1:1:0;
    p1:1:x;
    (x0)1:1:1;
    *?:1:0;
    n1:1:0;
    ?*:1:0;
  endtable
endprimitive

primitive pp (q, clock, data);
  output q; reg q;
  input clock, data;
  table
    // clock data q q+
    p ? : ? : 1 ;
    (x1) ? : ? : 0;
    n ? : ? : 1 ;
    (1x) ? : ? : 0;
    ? (??) : ? : - ;
  endtable
endprimitive

primitive ppp (q, clock, data);
  output q; reg q;
  input clock, data;
  table
    // clock data q q+
    (?0) ? : ? : 1 ;
    (0?) ? : ? : 1 ;
    (01) ? : ? : 0 ;
    (??) ? : ? : - ;
    ? (??) : ? : - ;
  endtable
endprimitive

module top;
    wire o, a, b;
  p p1(o, a, b);
  pp pp1(o, a, b);
  ppp ppp1(o, a, b);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    for (auto& diag : diags)
        CHECK(diag.code == diag::UdpDupDiffOutput);
}

TEST_CASE("UDP overlapping inputs with compatible outputs") {
    auto tree = SyntaxTree::fromText(R"(
primitive X1 (q, clk, d, _c, _s);
    output reg q;
    input clk, d, _c, _s;
    table
    // clk in  _c  _s  : Qt  : Qt+1
    r    0    1   1  : ?   :  0;
    *    0    ?   1  : 0   :  -;
    endtable
endprimitive
primitive X2 (q, a, b);
    output reg q;
    input a, b;
    table
    1 0 : ? : - ;
    1 0 : 1 : 1 ;
    0 1 : b : - ;
    0 1 : 0 : 0 ;
    0 0 : 1 : 1 ;
    0 0 : ? : - ;
    endtable
endprimitive
primitive X3 (q, clk, d);
    output reg q;
    input clk, d;
    table
    r    0   : ?   :  0;
    r    1   : ?   :  1;
    n    ?   : ?   :  -;
    ?    *   : ?   :  -;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    for (auto& diag : compilation.getAllDiagnostics())
        CHECK(!diag.isError());
}

TEST_CASE("UDP overlapping inputs with conflicting outputs via '-'") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1(o, a, b);
    output o; reg o;
    input a, b;
    table
    1 0 : ? : - ;
    1 0 : 1 : 0 ;
    endtable
endprimitive
primitive p2(o, a, b);
    output o; reg o;
    input a, b;
    table
    1 0 : 0 : 1 ;
    1 0 : b : - ;
    endtable
endprimitive
primitive p3(o, a, b);
    output o; reg o;
    input a, b;
    table
    0 ? : ? : - ;
    0 1 : 0 : 1 ;
    endtable
endprimitive
primitive p4 (q, clk, d);
    output reg q;
    input clk, d;
    table
    r    0   : ?   :  0;
    *    ?   : b   :  -;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::UdpCoverage});
    REQUIRE(diags.size() == 4);
    for (auto& diag : diags)
        CHECK(diag.code == diag::UdpDupDiffOutput);
}

TEST_CASE("UDP all-x rows that keep an 'x' state") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1(output reg q, input a, b);
    table
        x x : x : - ;
    endtable
endprimitive

primitive p2(output reg q, input a, b);
    table
        x x : ? : - ;
    endtable
endprimitive

primitive p3(output reg q, input a, b);
    table
        x x : 0 : - ;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // The first row keeps state 'x' so it's fine; the next two can keep 0 or 1.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UdpAllX);
    CHECK(diags[1].code == diag::UdpAllX);
}

TEST_CASE("More UDP error cases") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1(output reg o, input a);
  table
    (11):1:1;
  endtable
endprimitive

primitive p2(output o, input a);
  table
    p:1;
    1:-;
  endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::UdpCoverage);
    CHECK(diags[1].code == diag::UdpTransSameChar);
    CHECK(diags[2].code == diag::UdpCoverage);
    CHECK(diags[3].code == diag::UdpEdgeInComb);
    CHECK(diags[4].code == diag::UdpInvalidMinus);
}

TEST_CASE("Most gates can't attach to user-defined nettypes") {
    auto tree = SyntaxTree::fromText(R"(
primitive p(output o, input i);
	table
      1 : 1;
    endtable
endprimitive

module m;
    nettype real ntr;
    nettype shortreal nts;

    ntr r1, r2;
    rtranif1(r1, r2, 1);

    ntr r3;
    and(r3, 1);

    ntr r4;
    p p1(r4, 1);

    // This one is allowed.
    ntr r5, r6;
    tranif1(r5, r6, 1);

    ntr r7;
    wire r8;
    tran(r7, r8);

    ntr r9;
    nts r10;
    tranif0(r9, r10, 0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::GateUDNTConn);
    CHECK(diags[1].code == diag::GateUDNTConn);
    CHECK(diags[2].code == diag::GateUDNTConn);
    CHECK(diags[3].code == diag::GateUDNTConn);
    CHECK(diags[4].code == diag::BiDiSwitchNetTypes);
    CHECK(diags[5].code == diag::BiDiSwitchNetTypes);
}

TEST_CASE("UDP edge-sequence coverage no-error tests") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1 (q, clock, data);
    output q; reg q;
    input clock, data;
    table
        // clock data q q+
        (01) ? : ? : 0 ;
        (??) ? : ? : 0 ;
        ? (??) : ? : 0 ;
    endtable
endprimitive
primitive p2 (q, clock, data, data1);
output q; reg q;
    input clock, data, data1;
    table
        // clock data q q+
        n ? 1    : ? : 0 ;
        p ? 1    : ? : 0 ;
        n ? ?    : ? : 0 ;
        p ? ?    : ? : 0 ;
        ? (??) ? : ? : 0 ;
        ? ? (??) : ? : 0 ;
    endtable
endprimitive
primitive p3 (q, clock, data);
    output q; reg q;
    input clock, data;
    table
        // clock data q q+
        (??) ? : ? : 0 ;
        ? (??) : ? : 0 ;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("UDP edge-sequence coverage error tests") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1 (q, clock, data);
    output q; reg q;
    input clock, data;
    table
        // clock data q q+
        (01) ? : ? : 0 ;
    endtable
endprimitive
primitive p2 (q, clock, data, data1);
    output q; reg q;
    input clock, data, data1;
    table
        // clock data q q+
        n ? 1 : ? : 0 ;
        p ? 1 : ? : 0 ;
    endtable
endprimitive
primitive p3 (q, clock, data);
    output q; reg q;
    input clock, data;
    table
        // clock data q q+
        (??) ? : ? : 0 ;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UdpCoverage);
    CHECK(diags[1].code == diag::UdpCoverage);
    CHECK(diags[2].code == diag::UdpCoverage);
}

TEST_CASE("UDP with many inputs -- coverage checking") {
    auto tree = SyntaxTree::fromText(R"(
primitive p13 (output reg a, input b, c,d,e,f,g,h,i,j,k,l,m,n);
    table
        0(10)00000000000:0:0;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UdpCoverage);
}

TEST_CASE("UDP coverage checking with many inputs fully covered") {
    // This used to take exponential time in the number of inputs.
    auto tree = SyntaxTree::fromText(R"(
primitive p13 (output reg a, input b, c, d, e, f, g, h, i, j, k, l, m, n);
    table
        * ? ? ? ? ? ? ? ? ? ? ? ? : ? : - ;
        ? * ? ? ? ? ? ? ? ? ? ? ? : ? : - ;
        ? ? * ? ? ? ? ? ? ? ? ? ? : ? : - ;
        ? ? ? * ? ? ? ? ? ? ? ? ? : ? : - ;
        ? ? ? ? * ? ? ? ? ? ? ? ? : ? : - ;
        ? ? ? ? ? * ? ? ? ? ? ? ? : ? : - ;
        ? ? ? ? ? ? * ? ? ? ? ? ? : ? : - ;
        ? ? ? ? ? ? ? * ? ? ? ? ? : ? : - ;
        ? ? ? ? ? ? ? ? * ? ? ? ? : ? : - ;
        ? ? ? ? ? ? ? ? ? * ? ? ? : ? : - ;
        ? ? ? ? ? ? ? ? ? ? * ? ? : ? : - ;
        ? ? ? ? ? ? ? ? ? ? ? * ? : ? : - ;
        ? ? ? ? ? ? ? ? ? ? ? ? * : ? : - ;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("UDP coverage notes list every missing row") {
    auto tree = SyntaxTree::fromText(R"(
primitive p(q, clock, j, k, preset, clear);
    output q; reg q;
    input clock, j, k, preset, clear;
    table
        0 0 0 0 1 : 0 : 1;
        f 0 0 0 1 : 0 : 0;
    endtable
endprimitive
)");

    CompilationOptions options;
    options.maxUDPCoverageNotes = 10000;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UdpCoverage);
    REQUIRE(diags[0].notes.size() == 1);

    // 5 inputs, one of which has one of 6 edges and the rest are 0, 1, or x,
    // minus the single row that is covered.
    auto& noteStr = std::get<std::string>(diags[0].notes[0].args[0]);
    CHECK(std::ranges::count(noteStr, '\n') + 1 == 5 * 6 * 81 - 1);
}

TEST_CASE("N-input gate requires at least two connections") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic a;
    and g(a);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidNGateCount);
}

TEST_CASE("Primitive instance wrong number of ports") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic a, b, c, d;
    pmos g(a, b, c, d);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PrimitivePortCountWrong);
}

TEST_CASE("Primitive port connection must be a simple expression") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic a;
    buf g(a, );
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidPrimitivePortConn);
}

TEST_CASE("User-defined primitive with too many delay values") {
    auto tree = SyntaxTree::fromText(R"(
primitive p(o, a);
    output o;
    input a;
    table 0 : 1; 1 : 0; endtable
endprimitive

module m;
    logic x, y;
    p #(1, 2, 3, 4) i1(x, y);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ExpectedNetDelay);
}

TEST_CASE("User-defined primitive with undeclared identifier in delay") {
    auto tree = SyntaxTree::fromText(R"(
primitive p(o, a);
    output o;
    input a;
    table 0 : 1; 1 : 0; endtable
endprimitive

module m;
    wire x, y;
    p #(foo) i1(x, y);
    p #(1, bar) i2(x, y);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Bidirectional switch arrays slice their terminals") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire [3:0] v, u;
    wire [7:0] x;
    wire a, c;

    rtran g1[3:0](v, u);
    rtranif1 g2[1:0](v[1:0], u[3:2], c);
    rtran g3[3:0](a, u);
    tran g4[3:0](x, u);
    rtran g5[3:0](v + 1, u);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::PortConnArrayMismatch);
    CHECK(diags[1].code == diag::PortConnArrayMismatch);
}

TEST_CASE("Resistive switch terminals must be scalar") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire [3:0] v, u;
    wire a, b, c;
    wire w[2];

    rtran g1(v, u);
    rtranif1 g2(v[1:0], u[3:2], c);
    rtranif0 g3(a, {b}, c);

    rtran g4(a, b);
    rtranif1 g5(v[0], u[1], c);
    rtranif0 g6(w[0], a, c);
    rtran g7[3:0](v, u);
    tran g8(v, u);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    size_t count = 0;
    for (auto& diag : compilation.getAllDiagnostics()) {
        if (diag.isError()) {
            CHECK(diag.code == diag::RTranTerminalNotScalar);
            count++;
        }
    }
    CHECK(count == 5);
}

TEST_CASE("UDP uppercase B in output field") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1(o, a, b);
    output o;
    input a, b;
    table
        0 1 : B ;
        0 B : 1 ;
    endtable
endprimitive

primitive p2(o, a, b);
    output o;
    reg o;
    input a, b;
    table
        0 1 : 0 : B ;
    endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UdpInvalidOutput);
    CHECK(diags[1].code == diag::UdpInvalidOutput);
}

TEST_CASE("UDP initial values must use init_val forms") {
    auto tree = SyntaxTree::fromText(R"(
primitive p1(output reg q, input a); initial q = 1'h1; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p2(output reg q, input a); initial q = 1'd1; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p3(output reg q, input a); initial q = 1'o0; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p4(output reg q, input a); initial q = 'b1; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p5(output reg q, input a); initial q = (1); table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p6(output reg q, input a); initial q = 1'b1; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p7(output reg q, input a); initial q = 1'BX; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
primitive p8(output reg q, input a); initial q = 0; table 0 : ? : 1; 1 : ? : 0; endtable endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 5);
    for (auto& diag : diags)
        CHECK(diag.code == diag::PrimitiveInitValForm);
}

TEST_CASE("uwire nets connected to bidirectional switches") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    uwire u;
    modport m(inout u);
endinterface

module m(I.m i);
    uwire w;
    uwire [1:0] v;
    wire x, en;

    tran t1(w, x);
    tranif1 t2(x, v[1], en);
    tran t3[1:0](v, {x, x});
    tran t4(i.u, x);

    // The control input isn't bidirectional.
    tranif0 t5(x, x, w);
endmodule

module top;
    I i();
    m m1(i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    for (auto& diag : diags)
        CHECK(diag.code == diag::BiDiSwitchUWire);
}
