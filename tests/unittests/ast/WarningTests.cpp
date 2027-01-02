// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

TEST_CASE("Implicit conversions with constants") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [9:0] a = 9000;
    shortint b = -32769;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ConstantConversion);
    CHECK(diags[1].code == diag::ConstantConversion);
}

TEST_CASE("Diagnostic disambiguation via differing params") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int p);
    logic [p-1:0] a;
    assign a = 32'hffffffff;
endmodule

module top;
    m #(4) m1();
    m #(5) m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK("\n" + report(diags) == R"(
  in instance: top.m1
source:4:14: warning: implicit conversion from 'logic[31:0]' to 'logic[3:0]' changes value from 32'd4294967295 to 4'b1111 [-Wconstant-conversion]
    assign a = 32'hffffffff;
             ^ ~~~~~~~~~~~~
  in instance: top.m2
source:4:14: warning: implicit conversion from 'logic[31:0]' to 'logic[4:0]' changes value from 32'd4294967295 to 5'b11111 [-Wconstant-conversion]
    assign a = 32'hffffffff;
             ^ ~~~~~~~~~~~~
)");
}

TEST_CASE("Constant conversion to/from reals") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i = 3.14;
    int j = shortreal'(3.14);
    real k = 3;
    shortreal l = 16777217;
    shortreal n = 3.14;
    shortreal o = 16777217.123;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ConstantConversion);
    CHECK(diags[1].code == diag::ConstantConversion);
    CHECK(diags[2].code == diag::ConstantConversion);
}

TEST_CASE("Assigning member to union does not warn") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct packed {
        logic a, b;
    } s_t;
    s_t s;

    union packed {
        s_t s;
        logic [1:0] l;
    } u;

    struct packed { logic d, e; } other;

    initial begin
        u = s;
        u = other;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImplicitConvert);
}

TEST_CASE("Sign conversion warnings in constexprs") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef logic [1:0] l2;
    logic signed [1:0] i = l2'(3);
    logic signed [1:0] j = 2'd3;
    logic signed [1:0] k = '1;
    logic signed [1:0] l = (2'd3:2'd1:-3);
    logic signed m = (2'd1 == 2'd1);
    logic signed [1:0] n = 2'd1 << 1;
    logic signed [1:0] o = +2'd3;
    logic signed [99:0] p = 100'h8000000000000000000000000;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::SignConversion);
    CHECK(diags[1].code == diag::SignConversion);
    CHECK(diags[2].code == diag::SignConversion);
    CHECK(diags[3].code == diag::SignConversion);
    CHECK(diags[4].code == diag::SignConversion);
}

TEST_CASE("Edge of multibit type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    always @(posedge i) begin end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultiBitEdge);
}

TEST_CASE("Implicit boolean conversion warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real r;
    initial if (r) begin end

    int i;
    initial if (i + 2) begin end
    initial if (i || r) begin end

    // These don't warn
    initial if (i >>> 2) begin end
    initial if (i & 2) begin end
    initial if (i ^ 2) begin end
endmodule

class C;
    int a;
    constraint c {
        if (a) {}
    }
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::FloatBoolConv);
    CHECK(diags[1].code == diag::IntBoolConv);
    CHECK(diags[2].code == diag::IntBoolConv);
    CHECK(diags[3].code == diag::FloatBoolConv);
    CHECK(diags[4].code == diag::IntBoolConv);
}

TEST_CASE("Implicit boolean conversion warnings for assertion instance args") {
    auto tree = SyntaxTree::fromText(R"(
property p(seq, clk, rst=1'b0);
    @(posedge clk) disable iff (rst) seq;
endproperty

module top;
    logic clk, rst;
    logic [1:0] a, b;

    // These don't warn
    A: cover property(p(a & b, clk, rst));
    B: cover property(@(posedge clk) disable iff (rst) a & b);

    // These do
    C: cover property(p(a + b, clk, rst));
    D: cover property(@(posedge clk) disable iff (rst) a + b);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::IntBoolConv);
    CHECK(diags[1].code == diag::IntBoolConv);
}

TEST_CASE("Assertion instance arg diagnostics at the same location are not deduplicated") {
    auto tree = SyntaxTree::fromText(R"(
`define COVER(LABEL, SEQ, CLK, RST) \
    LABEL: cover property(p_cover(SEQ, CLK, RST));

property p_cover(seq, clk, rst=1'b0);
    @(posedge clk) disable iff (rst) seq;
endproperty

module m;
    logic clk, rst;
    logic [1:0] a, b;
    logic [1:0] x, y;

    `COVER(A, a | b, clk, rst)
    `COVER(B, x | y, clk, rst)
endmodule

module top;
    m m1();
    m m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::IntBoolConv);
    CHECK(diags[1].code == diag::IntBoolConv);
    CHECK(diags[0].notes[0].location != diags[1].notes[0].location);
}

TEST_CASE("Useless cast warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i, j;
    assign i = int'(j);

    logic [3:0] k, l;
    assign k = 4'(l);

    logic [7:0] n;
    assign n = type(n)'({k, l});

    // This one isn't useless.
    typedef int DA[];
    localparam p1 = DA'({1, 2, 3});

    // This one is.
    localparam DA p2 = DA'({1, 2, 3});

    // Not useless.
    localparam p3 = DA'(1 ? '{1, 2, 3} : p1);

    // Useless.
    localparam p4 = int'(1 ? 2 : 3);

    // Not useless.
    typedef logic [31:0] data_t;
    logic [31:0] a;
    data_t b;
    assign b = data_t'(a);

    // Not useless.
    localparam width = 32;
    logic [1:0][width-1:0] c;
    for (genvar i = 0; i < 2; i++) begin : blk
        always_comb c[i] = $bits(c[i])'(i);
    end
endmodule

module width_adapter #(parameter int SRC_W = 1, parameter int DST_W = 1) (
    input  logic [SRC_W-1:0] in,
    output logic [DST_W-1:0] out
);
    // Not useless, width depends on a parameter.
    assign out = DST_W'(in);
    assign out = $bits(out)'(in);
endmodule

module top;
    logic [0:0] a, b;
    width_adapter #(.SRC_W(1), .DST_W(1)) u_same(.in(a), .out(b));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    for (size_t i = 0; i < 5; i++)
        CHECK(diags[i].code == diag::UselessCast);
}

TEST_CASE("Propagated type conversion warnings point to the right operator") {
    auto tree = SyntaxTree::fromText(R"(
function f1(int i);
    return (i >>> 31) == '1;
endfunction

function automatic int f2(int i);
    int unsigned j;
    j += (i + 31);
    return j;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::SignConversion);
    CHECK(diags[1].code == diag::UnsignedArithShift);
    CHECK(diags[2].code == diag::ArithOpMismatch);
    CHECK(diags[3].code == diag::SignConversion);
    CHECK(diags[4].code == diag::SignConversion);
}

TEST_CASE("Signed logical shift warning") {
    auto tree = SyntaxTree::fromText(R"(
// Should warn: logical shift of signed variable
function automatic int f1(int i);
    return i >> 5;
endfunction

// Should NOT warn: signed but known non-negative constant
function automatic int f2();
    return 42 >> 1;
endfunction

// Should NOT warn: unsigned variable
function automatic int unsigned f3(int unsigned i);
    return i >> 5;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::SignedLogicalShift);
}

TEST_CASE("Shift count overflow warning") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [2:0] v;
    int i;
    logic [3:0] r;

    initial begin
        r = v << 4;     // warn: shift by 4 == width (4 bits)
        r = v << 5;     // warn: shift by 5 > width
        r = v >> 4;     // warn: shift by 4 == width
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ShiftCountOverflow);
    CHECK(diags[1].code == diag::ShiftCountOverflow);
    CHECK(diags[2].code == diag::ShiftCountOverflow);
}

TEST_CASE("Shift count overflow - valid cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [2:0] v;
    int i;
    logic [3:0] r;

    initial begin
        r = v << 3;     // ok: shift by 3 < width
        r = v << i;     // ok: non-constant shift amount
        r = v >> 0;     // ok: shift by 0
    end
    if (0) begin
        assign r = v << 4;  // ok: unevaluated branch
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Shift count overflow warning - arithmetic shifts") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int v;          // signed 32-bit
    int r;

    initial begin
        r = v >>> 32;   // warn: shift by 32 == width
        r = v >>> 31;   // ok: shift by 31 < width
        r = v <<< 32;   // warn: shift by 32 == width
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ShiftCountOverflow);
    CHECK(diags[1].code == diag::ShiftCountOverflow);
}

TEST_CASE("Shift count negative warning") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [7:0] v;
    logic [7:0] r;
    int i;

    initial begin
        r = v << -1;    // warn: negative shift amount
        r = v >> -2;    // warn: negative shift amount
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ShiftCountNegative);
    CHECK(diags[1].code == diag::ShiftCountNegative);
}

TEST_CASE("Shift count negative warning -- valid cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [7:0] v;
    logic [7:0] r;
    int i;

    initial begin
        r = v << i;     // ok: non-constant shift amount
        r = v << 0;     // ok: zero is valid
    end
    if (0) begin
        assign r = v << -1;  // ok: unevaluated branch
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Division by zero warning") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int r;
    real fr;

    initial begin
        r = 10 / 0;         // warn: integer divide by zero
        r = 10 % 0;         // warn: modulo by zero
        fr = 1.0 / 0.0;     // warn: real divide by zero
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::DivisionByZero);
    CHECK(diags[1].code == diag::DivisionByZero);
    CHECK(diags[2].code == diag::DivisionByZero);
}

TEST_CASE("Division by zero warning -- valid cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int r;
    int v;

    initial begin
        r = 10 / 1;         // ok: divisor is not zero
        r = 10 / v;         // ok: divisor is not a compile-time constant
    end
    if (0) begin
        assign r = 10 / 0;  // ok: unevaluated branch
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Indeterminate variable initialization order") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int i = 1;
endpackage

int h = 1;

module m(input int port);
    import p::*;
    int j = port;
    int k = i;
    int l = h;
    wire integer m;
    int n = m;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::StaticInitValue);
    CHECK(diags[1].code == diag::StaticInitOrder);
    CHECK(diags[2].code == diag::StaticInitValue);
}

TEST_CASE("Init-self warning") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i = i;
    int j = j + 1;
    int k = $bits(k);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InitSelf);
    CHECK(diags[1].code == diag::InitSelf);
}

TEST_CASE("Init-self warning -- no false positives") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a = 1;
    int b = a;
    int c = $bits(c);
    int d = $size(d);
    typedef enum { P, Q, R } my_e;
    my_e e0 = e0.first();
    my_e e1 = e1.last();
    my_e e2 = e2.num() > 0 ? P : Q;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Float conversion warnings") {
    auto tree = SyntaxTree::fromText(R"(
function automatic f(real r);
    int i = r;
    shortreal s = r;
    real t = i;
    real u = s;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::FloatIntConv);
    CHECK(diags[1].code == diag::FloatNarrow);
    CHECK(diags[2].code == diag::IntFloatConv);
    CHECK(diags[3].code == diag::FloatWiden);
}

TEST_CASE("Binary operator warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic a; } a;
    int i;
    int unsigned j;
    real r;

    initial begin
        if (0 == a) begin end
        i = i + j;
        if (i == r) begin end
        if (i < j) begin end
        if (a & j) begin end
    end

    localparam int x = 3;
    localparam real y = 4.1;
    localparam real z = x + y * x;

    localparam int unsigned NUM_PORTS = 3;
    genvar g;
    for (g = 0; g < NUM_PORTS; g++) begin : blk end
endmodule

class C;
    typedef enum int {
        A = 0,
        C = 2,
        E = 4
    } e_t;

    rand bit v[$];

    constraint q {
        v.size() == E;
    }
endclass

module top;
    logic valid;
    logic [7:0] a;
    logic [7:0] b;

    // No warning for sign comparison of genvars.
    for (genvar i = 0; i < 8; i++) begin : blk
        always_comb a[i] = valid && i == b;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::SignConversion);
    CHECK(diags[1].code == diag::ArithOpMismatch);
    CHECK(diags[2].code == diag::IntFloatConv);
    CHECK(diags[3].code == diag::ComparisonMismatch);
    CHECK(diags[4].code == diag::SignCompare);
    CHECK(diags[5].code == diag::BitwiseOpMismatch);
}

TEST_CASE("Binary operator with struct type preserves the type") {
    auto tree = SyntaxTree::fromText(R"(
module top;
  typedef struct packed {
      logic [1:0] a;
      logic [1:0] b;
  } s_t;

  s_t a, b, c, d;

  always_comb begin
      d = a |  b | c;
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Parentheses / precedence warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int unsigned flags;
    logic a, b, c;
    int unsigned d, e;
    logic [3:0] f;
    initial begin
        if (flags & 'h1 == 'h1) begin end
        if (a & b | c) begin end
        if (a | b ^ c) begin end
        if (a || b && c) begin end
        if ((f << 1 + 1) == 2) begin end
        if (!d < e) begin end
        if (!d & e) begin end
        if ((a + b ? 1 : 2) == 2) begin end
        if (a < b < c) begin end
        c |= a & b;
        if (!a inside {0, 1, 0}) begin end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 11);
    CHECK(diags[0].code == diag::BitwiseRelPrecedence);
    CHECK(diags[1].code == diag::BitwiseOpParentheses);
    CHECK(diags[2].code == diag::BitwiseOpParentheses);
    CHECK(diags[3].code == diag::LogicalOpParentheses);
    CHECK(diags[4].code == diag::ArithInShift);
    CHECK(diags[5].code == diag::LogicalNotParentheses);
    CHECK(diags[6].code == diag::LogicalNotParentheses);
    CHECK(diags[7].code == diag::BitwiseOpMismatch);
    CHECK(diags[8].code == diag::ConditionalPrecedence);
    CHECK(diags[9].code == diag::ConsecutiveComparison);
    CHECK(diags[10].code == diag::LogicalNotParentheses);
}

TEST_CASE("Case statement type warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum{A,B,C} e;
    enum{D,E,F} f;
    int unsigned g;
    logic [1:0] h;
    parameter [99:0] P = 999999;
    initial begin
        case (e)
            A, f: ;
            F, 1: ;
            3.14: ;
            default;
        endcase
        case (1)
            g, h: ;
            default;
        endcase
        case (g)
            P: ;
            4'd1:;
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::IntFloatConv);
    CHECK(diags[1].code == diag::CaseTypeMismatch);
    CHECK(diags[2].code == diag::IntFloatConv);
    CHECK(diags[3].code == diag::CaseTypeMismatch);
    CHECK(diags[4].code == diag::CaseTypeMismatch);
    CHECK(diags[5].code == diag::CaseTypeMismatch);
    CHECK(diags[6].code == diag::CaseDefault);
}

TEST_CASE("Case statement out of range") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [2:0] a;
    initial begin
        casex (a)
            4'b01: ;
            4'b1000: ;
            -1: ;
            4'bx001: ;
            default;
        endcase
        case (4'b1000)
            a: ;
            default;
        endcase
        casez (a)
            4'b?001: ;
            default;
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::CaseOutsideRange);
    CHECK(diags[1].code == diag::CaseTypeMismatch);
    CHECK(diags[2].code == diag::CaseTypeMismatch);
    CHECK(diags[3].code == diag::CaseTypeMismatch);
    CHECK(diags[4].code == diag::CaseOutsideRange);
    CHECK(diags[5].code == diag::CaseTypeMismatch);
    CHECK(diags[6].code == diag::CaseTypeMismatch);
}

TEST_CASE("Case unique/priority defaults") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [2:0] a;
    initial begin
        unique case (a)
            1:;
            2:;
            // No warning for missing default since we assert unique
        endcase

        unique case (a)
            1:;
            2:;
            default; // Warning for default
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::CaseRedundantDefault);
}

TEST_CASE("Case wildcard 2-state") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit [2:0] a;
    initial casex (a)
        3'd0:;
        3'd1:;
        default;
    endcase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::CaseWildcard2State);
}

TEST_CASE("Conversion warnings in conditional operator") {
    auto tree = SyntaxTree::fromText(R"(
module test;
  initial begin
    static int a = 3;
    static int b = 5;
    static bit cond = 1;
    static longint result = 7;
    result = cond ? a : b;
  end
endmodule

module test2;
  initial begin
    static int a = 3;
    static int b = 5;
    static bit cond = 1;
    static longint result = 7;
    bit c, d;

    result = cond ? a : longint'(b);

    // This should not warn.
    c = cond ? d : 0;
  end
endmodule

module test3;
    localparam int unsigned SIZE = 16;

    logic a;
    logic [7:0] b, c;
    logic [SIZE-1:0] d, e, f, g;

    always_comb begin
        d = SIZE'( a ? b : c);
        e = SIZE'(b);
        f = a ? SIZE'(b) : SIZE'(c);
        g = SIZE'( (a == 0) ? f : c);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::WidthExpand);
    CHECK(diags[1].code == diag::WidthExpand);
    CHECK(diags[2].code == diag::WidthExpand);
}

TEST_CASE("Unnamed generate warnings") {
    auto tree = SyntaxTree::fromText(R"(
module a;
    parameter L = 0;
    if (L) begin    // warning here
    end else begin  // warning here
    end
endmodule

module top;
    for (genvar i = 0; i < 8; i++) begin   // warning here
        a a_inst();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UnnamedGenerate);
    CHECK(diags[1].code == diag::UnnamedGenerate);
    CHECK(diags[2].code == diag::UnnamedGenerate);
}

TEST_CASE("Array concat width warning regress -- GH #1519") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    localparam bit [4:0][7:0] A = {
        6'd2,
        6'd4,
        6'd9,
        6'd24,
        6'd24
    };

    localparam bit [4:0][7:0] B = {
        8'd2,
        8'd4,
        8'd9,
        8'd24,
        8'd24
    };

    logic [4:0][7:0] b;

    always_comb begin
        b = {
            6'd2,
            6'd4,
            6'd9,
            6'd24,
            6'd24
        };

        b = {
            8'd2,
            8'd4,
            8'd9,
            8'd24,
            8'd24
        };
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::PackedArrayConv);
    CHECK(diags[1].code == diag::PackedArrayConv);
}

TEST_CASE("Single dim array conv warning regress -- GH #1601") {
    auto tree = SyntaxTree::fromText(R"(
module testA;
    typedef struct packed {
        logic a;
        logic b;
    } data_t;

    data_t data_in, data_out;

    testB #(
         .data_t(data_t),
         .Width(1)
    ) i_testB (
        .data_i(data_in),
        .data_o(data_out)
    );
endmodule

module testB #(
    parameter type data_t = logic,
    parameter int unsigned Width = 1
) (
    input data_t [Width-1:0] data_i,
    output data_t [Width-1:0] data_o
);
    assign data_o = data_i;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Comparison mismatch with unpacked array selects -- GH #1637") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3:0] current_num [16];
    logic comps [8];
    genvar i;
    generate for (genvar i=0; i < 8; i++) begin : g_COMP_BLOCKS
        assign comps[i] = current_num[0 +: i+1]==current_num[i+1 +: i+1];
    end endgenerate
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Increment/decrement of 1-bit operand") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit b;
    logic l;
    logic [3:0] v;
    int i;

    initial begin
        b++;   // warn
        ++b;   // warn
        l--;   // warn
        --l;   // warn
        v++;   // ok
        i++;   // ok
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::IncDecBit);
    CHECK(diags[1].code == diag::IncDecBit);
    CHECK(diags[2].code == diag::IncDecBit);
    CHECK(diags[3].code == diag::IncDecBit);
}

TEST_CASE("Effective width of masks, shifts, division, and concatenations") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [7:0] x;
    logic [3:0] a;
    logic signed [7:0] sx;
    int i;
    logic [3:0] y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11;
    logic [7:0] z1;

    // None of these truncate.
    assign y1 = x & 8'h0F;
    assign y2 = x >> 4;
    assign y3 = x % 10;
    assign z1 = {8'h00, x};
    assign y4 = sx & 8'sh0F;
    assign y5 = {4'b0, x[3:0]};
    assign y6 = i[7:0] & 4'hF;
    assign y7 = x[7:4] / x;

    // These do.
    assign y8 = x & -1;
    assign y9 = x / 2;
    assign y10 = x >> 3;
    assign y11 = {1'b1, a};
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    Diagnostics diags;
    for (auto& diag : compilation.getAllDiagnostics()) {
        if (diag.code == diag::WidthTruncate)
            diags.push_back(diag);
    }

    CHECK("\n" + report(diags) == R"(
source:21:17: warning: implicit conversion truncates from 32 to 4 bits [-Wwidth-trunc]
    assign y8 = x & -1;
              ~ ^~~~~~
source:22:17: warning: implicit conversion truncates from 32 to 4 bits [-Wwidth-trunc]
    assign y9 = x / 2;
              ~ ^~~~~
source:23:18: warning: implicit conversion truncates from 8 to 4 bits [-Wwidth-trunc]
    assign y10 = x >> 3;
               ~ ^~~~~~
source:24:18: warning: implicit conversion truncates from 5 to 4 bits [-Wwidth-trunc]
    assign y11 = {1'b1, a};
               ~ ^~~~~~~~~
)");
}

TEST_CASE("Conditional with non-constant matches is not constant folded") {
    auto tree = SyntaxTree::fromText(R"(
module top;
  int x = 5;
  logic z1, z2, z3, z4;
  assign z1 = x matches 5 ? 0 : 2;
  initial z2 = x matches 5 ? 0 : 2;
  assign z3 = x matches .* ? 0 : 2;
  assign z4 = x matches 5 &&& x == 5 ? 0 : 2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    for (auto& diag : diags)
        CHECK(diag.code == diag::WidthTruncate);
}

TEST_CASE("Diagnostics from one macro expansion are in source order") {
    auto tree = SyntaxTree::fromText(R"(
`define BIT(n) (a >> n)
`define ALL `BIT(10) ^ `BIT(11) ^ `BIT(12) ^ `BIT(13) ^ `BIT(14) ^ `BIT(15) ^ `BIT(16) ^ `BIT(17)

module m(input logic [3:0] a, output logic [3:0] b);
    assign b = `ALL;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    for (size_t i = 0; i < diags.size(); i++) {
        CHECK(diags[i].code == diag::ShiftCountOverflow);
        CHECK(std::get<ConstantValue>(diags[i].args[0]).integer() == 10 + i);
    }
}
