// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "AnalysisTests.h"

TEST_CASE("Class method driver crash regress GH #552") {
    auto& code = R"(
class B;
    int v[$];
endclass

class C;
    virtual function B get();
        return null;
    endfunction

    function void f();
        get().v.delete();
    endfunction
endclass
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multiple assign to static class members") {
    auto& code = R"(
class C;
    static int foo;
endclass

function C bar;
    return null;
endfunction

module m;
    C c = new;
    assign c.foo = 1;
    assign bar().foo = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Multiple driver errors") {
    auto& code = R"(
module m;
    struct packed { int foo; } [1:0] bar[3];

    assign bar[0][0].foo = 1;
    assign bar[0][0].foo = 2;
    assign bar[1] = '0;

    initial begin
        bar[1][0] = '1;
        bar[2][0].foo = 1;
        bar[2][0].foo = 2;
    end

    assign bar[2][1].foo = 3;

    int i = 1;
    assign i = 2;

    wire [31:0] j = 1;
    assign j = 2;

    uwire [31:0] k = 1;
    assign k = 2;

    nettype real nt;
    nt n = 3.14;
    assign n = 2.3;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MixedVarAssigns);
    CHECK(diags[2].code == diag::MixedVarAssigns);
    CHECK(diags[3].code == diag::MultipleUWireDrivers);
    CHECK(diags[4].code == diag::MultipleUDNTDrivers);
}

TEST_CASE("Multi-driven errors through call expressions from normal always block") {
    auto& code = R"(
module top(input clk, input reset);
    logic c;
    function logic m(logic d);
        c = d;
        return c;
    endfunction

    logic a, b;
    always_ff @(posedge clk) begin
        a <= m(a);
    end

    always @(posedge reset) begin
        b <= m(a);
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Multi-driven subroutine local var option to allow") {
    auto& code = R"(
module top(input clk, input reset);
    function logic m(logic d);
        logic c;
        c = d;
        return c;
    endfunction

    logic a, b;
    always_ff @(posedge clk) begin
        a <= m(a);
    end

    always @(posedge reset) begin
        b <= m(a);
    end
endmodule
)";

    AnalysisOptions options;
    options.flags |= AnalysisFlags::AllowMultiDrivenLocals;

    Compilation compilation;
    AnalysisManager analysisManager(options);

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("v1800-2023 clarification: multi-driven subroutine checking doesn't apply to tasks") {
    auto& code = R"(
module m;
    int i;
    task t;
        i <= 1;
    endtask

    always_comb t();
    always_comb t();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Recursive function in always_comb driver check") {
    auto& code = R"(
module top;
  logic passed;
  logic [7:0] value;
  integer ones;

  function automatic integer count_by_one(input integer start);
    if (start != 0) count_by_one = (value[start] ? 1 : 0) + count_ones(start-1);
    else count_by_one = value[start] ? 1 : 0;
  endfunction

  function automatic integer count_ones(input integer start);
    if (start != 0) count_ones = (value[start] ? 1 : 0) + count_by_one(start-1);
    else count_ones = value[start] ? 1 : 0;
  endfunction

  always_comb ones = count_ones(7);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Proc subroutine multiple driver tracking") {
    auto& code = R"(
module m;
    logic [9:0] a;
    always_comb begin
        for (int i = 0; i < $size(a); i++)
            a[i] = 0;
        baz();
        baz();
    end

    task baz;
        a[0] = 1;
    endtask
endmodule
)";

    // This tests a crash due to invalidating iterators while
    // iterating the variable's driver map.
    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multi-driven unpacked array regress GH #923") {
    auto& code = R"(
// Range select in unpacked array, causing error.
module Test1;
  parameter DIM1 = 2;
  parameter DIM2 = 4;

  logic test [DIM1-1:0][DIM2-1:0];

  // i == 2, elemRange = {1, 1}, start 1, width 1, elemWidth 4, result = {4, 7}
  // i == 1, elemRange = {1, 3}, start 1, width 3, elemWidth 3, result = {7, 9}, should be {5, 7}
  assign test[0][DIM2-2:0] = '{default: '0};

  // i == 2, elemRange = {1, 1}, start 1, width 1, elemWidth 4, result = {4, 7}
  // i == 1, elemRange = {0, 0}, start 0, width 1, elemWidth 1, result = {4, 4}
  assign test[0][DIM2-1]   = '0;

  // i == 2, elemRange = {0, 0}, start 0, width 1, elemWidth 4, result = {0, 3}
  // i == 1, elemRange = {1, 3}, start 1, width 3, elemWidth 3, result = {3, 5}, should be {1, 3}
  assign test[1][DIM2-2:0] = '{default: '0};

  // i == 2, elemRange = {0, 0}, start 0, width 1, elemWidth 4, result = {0, 3}
  // i == 1, elemRange = {0, 0}, start 0, width 1, elemWidth 1, result = {0, 0}
  assign test[1][DIM2-1]   = '0;

endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Invalid selection driver bounds regress -- GH #1141") {
    auto& code = R"(
module test;
  reg [15:0] vect;

  initial begin
    vect[1 -: 4] = 8'b1010_1010;
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Modport multi-driven errors") {
    auto& code = R"(
interface I;
    int i;
    modport m(output i);
endinterface

module m(I.m i);
    assign i.i = 1;
endmodule

interface J;
    logic [3:0] a;
    logic [2:0] b;
    modport m(output .R(b[1:0]));
endinterface

module n(J.m j);
    assign j.R[1:0] = 2;
endmodule

module top;
    I i();
    m m1(i), m2(i);

    J j1(), j2();
    n n1(j1), n2(j2);

    assign j2.b[1] = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
}

TEST_CASE("Iface connection multi-driven through array errors") {
    auto& code = R"(
interface I;
    for (genvar i = 0; i < 5; i++) begin : asdf
        logic a;
    end
endinterface

interface J;
    I i[3] ();
    logic q;
    modport m(input q);
endinterface

module m(I i);
    assign i.asdf[4].a = 1;
endmodule

module n(I i[3]);
    assign i[2].asdf[4].a = 1;
endmodule

module o(J j);
    assign j.i[1].asdf[2].a = 1;
endmodule

module top;
    I i();
    m m1(i), m2(i);

    I arr [3] ();
    n n1(arr), n2(arr);

    J j();
    o o1(j.m), o2(j.m);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
    CHECK(diags[2].code == diag::MultipleContAssigns);
}

TEST_CASE("Interface array multi-driven error regress") {
    auto& code = R"(
interface I;
    int i;
    modport m(output i);
endinterface

module mod(I.m arr[3]);
    for (genvar i = 0; i < 3; i++) begin
        always_comb arr[i].i = i;
    end
endmodule

module top;
    I i [3]();
    mod m1(i);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multiple layers of interface ports and cache interaction") {
    auto& code = R"(
interface I;
    logic l;
endinterface

module m(I i);
    assign i.l = 1;
endmodule

module n(I i[2]);
    m m1(i[1]);
endmodule

module o(I i[3]);
    n n1(i[1:2]);
endmodule

module top;
    I i [3]();
    o o1(i), o2(i);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("always_comb drivers within nested functions") {
    auto& code = R"(
module m;
    int baz;

    function void f1(int bar);
      baz = bar;
    endfunction

    function void f2(int bar);
      f1(bar);
    endfunction

    always_comb f2(2);
    always_comb f2(3);

    int v;
    function void f3(int bar);
      v = bar;
    endfunction

    always_comb f3(4);

    int foo;
    task t;
      foo <= 1;
    endtask

    always_comb begin
      foo <= 2;
      t();
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("always_comb dup driver with initial block with language option") {
    auto& code = R"(
module m;
    int foo[2];

    initial begin
        for (int i = 0; i < 2; i++)
            foo[i] = 0;
    end

    always_comb foo[1] = 1;
endmodule
)";

    AnalysisOptions options;
    options.flags |= AnalysisFlags::AllowDupInitialDrivers;

    Compilation compilation;
    AnalysisManager analysisManager(options);

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multi-driven dynamically sized array option to allow") {
    auto& code = R"(
module m;
    int byName[string];
    int sameKey[string];
    int dyn[];
    int q[$];
    int whole[$];
    int idx;
    struct { int tag; int byName[string]; } bag;
    int fixed[2];

    always_comb begin
        byName["out"] = 1;
        sameKey["out"] = 1;
        dyn[1] = 1;
        q[idx] = 1;
        whole = {};
        bag.byName["out"] = 1;
        bag.tag = 1;
        fixed[1] = 1;
    end

    initial begin
        byName["in"] = 1;
        sameKey["out"] = 1;
        dyn[2] = 1;
        q[0] = 1;
        whole[0] = 1;
        bag.byName["in"] = 1;
        bag.tag = 1;
        fixed[1] = 1;
    end
endmodule
)";

    {
        Compilation compilation;
        AnalysisManager analysisManager;

        auto diags = analyze(code, compilation, analysisManager);
        REQUIRE(diags.size() == 8);
        for (auto& diag : diags)
            CHECK(diag.code == diag::MultipleAlwaysAssigns);
    }

    // Only the elements of dynamically sized arrays are let through;
    // bag.tag and fixed[1] are still driven twice.
    AnalysisOptions options;
    options.flags |= AnalysisFlags::AllowMultiDrivenDynamicallySizedArrays;

    Compilation compilation;
    AnalysisManager analysisManager(options);

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[1].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("hierarchical driver errors") {
    auto& code = R"(
interface I;
    int foo;
endinterface

module m;
    I i();

    n n1(i);
    n n2(i);
endmodule

module n(I i);
    always_comb i.foo = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);

    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:14:17: warning: variable 'foo' driven by always_comb procedure cannot be written to by any other process [-Wmultiple-always-assigns]
    always_comb i.foo = 1;
                ^~~~~
note: from 'm.n2' and 'm.n1'
)");
}

TEST_CASE("lvalue driver assertion regression GH #551") {
    auto& code = R"(
module M #(parameter int W=1) (
    input  logic         clk,
    input  logic         rst,
    input  logic [W-1:0] d,
    output logic [W-1:0] o
);
endmodule

module M2 #(
    parameter int W = 2
) (
    input logic clk,
    input logic rst
);
    localparam int W_MAX = $clog2(W);

    logic [W_MAX:0] d, o;
    logic x_d, x_o;

    M m [W_MAX+1:0] (
        .clk (clk),
        .rst (rst),
        .d   ({x_d, d}),
        .o   ({x_o, o})
    );
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Unrollable for loop drivers") {
    auto& code = R"(
 module m;
    int foo[10];
    initial
        for (int i = 1; i < 10; i += 2) begin : baz
            foo[i] = 2;
        end

    for (genvar i = 0; i < 10; i += 2) begin
        always_comb foo[i] = 1;
    end

    always_comb foo[1] = 1; // error

    struct { int foo; int bar; } baz[3][2];
    initial begin
        while (1) begin
            for (int i = 0; i < 3; i++) begin
                for (int j = 0; j < 2; j++) begin
                    forever begin
                        if (i != 2 || j != 1)
                            #1 baz[i][j].foo = 1;
                        break;
                    end
                end
            end
        end
    end
    for (genvar i = 0; i < 3; i++) begin
        always_comb baz[i][0].bar = 3;
    end

    always_comb baz[1][1].foo = 4; // error
    always_comb baz[1][1].bar = 4;
    always_comb baz[2][1].foo = 3;

    struct { int foo; int bar; } arr[21474836];
    initial begin
        for (int i = 0; i < 2147483647; i++) begin
            arr[i].foo = 1;
        end
    end
    always_comb arr[0].bar = 2;
 endmodule
)";

    AnalysisOptions options;
    options.maxLoopAnalysisSteps = 8192;

    Compilation compilation;
    AnalysisManager analysisManager(options);

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[1].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[2].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Unrollable for loop drivers -- strict checking") {
    auto& code = R"(
module m;
    int foo[10];
    initial
        for (int i = 1; i < 10; i += 2) begin : baz
            foo[i] = 2;
        end

    for (genvar i = 0; i < 10; i += 2) begin
        always_comb foo[i] = 1;
    end
endmodule
)";

    AnalysisOptions options;
    options.maxLoopAnalysisSteps = 0;

    Compilation compilation;
    AnalysisManager analysisManager(options);

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("driver checking applied to subroutine ref args") {
    auto& code = R"(
function automatic void f(ref int a);
endfunction

function automatic void g(const ref int a);
endfunction

module m;
    int i;
    always_comb begin
        f(i);
        g(i);
    end
    always_comb begin
        f(i);
        g(i);
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Variables of single-driver procedures written by tasks of other processes") {
    auto& code = R"(
module m(input clk, input b);
    logic a1, a2, a3, a4, a5, a6, a7;

    task t1; a1 = 0; endtask
    always_comb a1 = b;
    initial t1();

    task t2; a2 <= 0; endtask
    task t2b; t2(); endtask
    always_ff @(posedge clk) a2 <= b;
    always @(posedge clk) t2b();

    function void f3; a3 = 0; endfunction
    task t3; f3(); endtask
    always_latch if (b) a3 = b;
    initial t3();

    class C;
        int p;
        function void f; a4 = 0; p = 1; endfunction
    endclass
    always_comb a4 = b;
    initial begin C c; c = new; c.f(); end

    // Legal: tasks called by the procedure itself are exempt, and
    // a task called from two procedures doesn't make either one own it.
    task t5; a5 = 0; endtask
    always_comb begin a5 = b; t5(); end

    task t6; a6 = 0; endtask
    always_comb t6();
    always_comb t6();

    task t7; a7 = 0; endtask
    always_comb t7();
    initial t7();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 4);
    for (auto& d : diags)
        CHECK(d.code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Function arg defaults with multi-driver checking") {
    auto& code = R"(
int baz, bar, biz;

function automatic void f1(output int a = baz, ref int b = bar);
endfunction

function automatic void f2(inout int c = biz);
endfunction

module m;
    initial f1();
    always_comb begin
        f1();
    end

    assign biz = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[1].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Instance caching with $root scope upward names") {
    auto& code = R"(
module m;
    assign $root.top.n1.l = 1;
endmodule

module n;
    logic l;
endmodule

module top;
    n n1();
    m m1(), m2();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Instance caching with downward names") {
    auto& code = R"(
module m;
    logic i;
    assign i = 0;
endmodule

module top;
    assign m2.i = 1;
    m m1(), m2();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Multiple always assigns") {
    auto& code = R"(
module m;
    logic [2:0] a;
    int b = 1;
    int c;
    always_comb begin : boz
        a[0] = 1;
        a[1:0] = 2;
        b = 3;
        c = 1;
    end

    wire clk;
    always_ff @(posedge clk) begin : baz
        a[1] <= 1;
    end

    always_latch begin : foo
        if (b)
            b = 4;
    end

    always @* c = 3;

    int l = 1;
    always_ff @(posedge clk) begin
        l <= 2;
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[1].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[2].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("UDNT resolution func driven arg") {
    auto& code = R"(
module m;
    nettype real nt11 with func8;

    function real func8(real r[]);
        r[1] = 3.14;
        return r[1];
    endfunction
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NTResolveArgModify);
}

TEST_CASE("Assigning to input ports") {
    auto& code = R"(
module m(input .a(a), input int b, output int c);
    int a;
    assign a = 1;
    assign b = 2;
endmodule

module n(a[1:0]);
    input var [3:0] a;
    assign a[2:1] = 1;
    assign a[3] = 1;
endmodule

module o;
    int a, b, c = 1;
    m m1(.a, .b, .c);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::InputPortAssign);
    CHECK(diags[1].code == diag::InputPortCoercion);
    CHECK(diags[2].code == diag::InputPortAssign);
    CHECK(diags[3].code == diag::MixedVarAssigns);
}

TEST_CASE("Net port coercion") {
    auto& code = R"(
module top;
    wire in1, out1;
    m m(in1, out1);
    assign out1 = 1'b1;
endmodule

module m (in1, out1);
    input in1;
    output out1;        // out1 is driven outside the module and thus used as an input
    assign in1 = 1'b0 ; // in1 is driven within the module and thus used as an output
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::OutputPortCoercion);
    CHECK(diags[1].code == diag::InputPortCoercion);
}

TEST_CASE("Assigning to output clock var") {
    auto& code = R"(
module m(input clk);
    int j;
    assign j = 1;
    clocking cb2 @clk;
        output j;
    endclocking
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ClockVarTargetAssign);
}

TEST_CASE("Assign to invalid mod instance in interface instance") {
    auto& code = R"(
module m;
    int i;
endmodule

interface I;
    m m1();
endinterface

module n(I i);
    assign i.m1.i = 1;
endmodule

module top;
    m m1();

    I i();
    n n1(i);

    I i2();
    n n2(i2);
endmodule
)";

    // The code here is invalid because module instances are not allowed in
    // interfaces, but we want to make sure we don't crash in the analysis
    // manager when analyzing this code.
    Compilation compilation;
    AnalysisManager analysisManager;

    auto tree = SyntaxTree::fromText(code);
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
    compilation.freeze();

    analysisManager.analyze(compilation);
    auto diags = analysisManager.getDiagnostics();

    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Assigning to modport through modport") {
    auto& code = R"(
interface I;
    int i;
    modport m(output i);
endinterface

interface J(I.m m);
    modport n(output .q(m.i));
endinterface

module m(J.n n);
    assign n.q = 1;
endmodule

module top;
    I i1();
    J j1(i1);
    m m1(j1);
    m m2(j1);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Multi assign with procedural assign / force, events") {
    auto& code = R"(
module m;
  logic [1:0] a;
  logic [1:0] b;
  logic [1:0] c;

  initial begin
    deassign a;
    assign b = 2;
    force c = 3;
    release c;
  end

  assign a[0] = 1;
  always_comb a[1] = 1;
  always_comb b = 2;
  always_comb c = 3;

  event e;
  always_comb -> e;
  always_comb ->> e;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Multi assign from various syscalls") {
    auto& code = R"(
module m;
    int a;
    assign a = 1;

    always_comb std::randomize(a);

    int arr[int];
    always_comb arr.first(a);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MixedVarAssigns);
    CHECK(diags[1].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Multi assign from non-procedural contexts") {
    auto& code = R"(
module n(input k);
endmodule

primitive p(output a, input b, input c);
    table
        0 0 : 0;
        1 1 : 1;
    endtable
endprimitive

module m;
    int i, j, k, l;
    function f1;
        i = 1;
        return i;
    endfunction

    function f2;
        j = 1;
        return j;
    endfunction

    function f3;
        k = 1;
        return k;
    endfunction

    always_comb begin
        i = 1;
        j = 2;
        k = 3;
        l = 4;
    end

    logic r;
    assign r = f1();
    wire s = f2();

    checker c(output int o);
    endchecker

    c c1(r);
    initial c c2(r);

    n n1(f3());

    p p1(l, 0, 1);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[1].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[2].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[3].code == diag::MultipleContAssigns);
    CHECK(diags[4].code == diag::MultipleContAssigns);
    CHECK(diags[5].code == diag::MixedVarAssigns);
}

TEST_CASE("Multi assign via mutually referential interfaces") {
    auto& code = R"(
interface I;
    int q;
    J j(m.i);

    modport m(output q);
endinterface

interface J(I.m i);
    assign i.j.i.j.i.q = 1;
endinterface

module m;
    I i();
    J j(i);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Multi assign loop analysis regress -- GH #1454") {
    auto& code = R"(
module top #(
    parameter int unsigned P  = 4
);
    localparam C = 1;

    typedef struct packed {
        logic a;
        logic b;
    } type1;

    type1 [P-1:0][C-1:0] t1;

    typedef struct packed {
        logic a;
    } type2;

    type2 [P-1:0][C-1:0] t2_a, t2_b;

    always_comb begin
        for (int unsigned p=0; p<P; p++) begin
            for (int unsigned c=0; c<C; c++) begin
                t1[p][c].a = '0;
            end
        end
    end

    always_comb begin
        for (int unsigned p=0; p<P; p++) begin
            for (int unsigned c=0; c<C; c++ ) begin
                t1[p][c].b = '0;
            end

            for (int unsigned c=0; c<C; c++ ) begin
                t2_a[p][c].a = 1'b0;
            end

            for (int unsigned c=0; c<C; c++) begin
                if (~t2_b[p][c].a) begin
                end
            end

            for (int unsigned c=0; c<C; c++) begin
                for (int unsigned c=0; c<C; c++) begin
                    t1[p][c].b = '1;
                end
            end
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multi assign through ref ports") {
    auto& code = R"(
module m(ref int r);
endmodule

module n(ref int s);
    assign s = 2;
endmodule

module top1;
    int r, s;
    m m1(r);
    n n1(s);

    assign r = 3;
    assign s = 1;
endmodule

module o(ref int s);
    q q1(s);
endmodule

module p(ref int s);
    o o1(s);
endmodule

module top2;
    int r;
    p p1(r);
    p p2(r);
endmodule

module q(ref int t);
    assign t = 2;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
}

TEST_CASE("Multi assign through ref ports 2") {
    auto& code = R"(
module r({a, b});
    ref logic a;
    output logic b;
    assign a = 1;
endmodule

module v(ref .a(foo.b));
    struct { logic a; logic b; } foo;
    assign foo.b = 1;
endmodule

module w(ref .a(foo[0][1]));
    logic [1:0] foo[2][3];
    assign foo[0][1][0] = 1;
    assign foo[0][1][1] = 1;

    assign foo[1][0] = 1;
    assign foo[1][0][1] = 1;
endmodule

module x(ref .a(foo), .b(foo));
    logic foo;
    assign foo = 1;
endmodule

module y(ref .a(foo[0]));
    logic [5:3] foo[2];
    assign foo[0][5] = 1;
endmodule

module top;
    logic [1:0] q;
    r r1(q);
    assign q[1] = 1;

    logic s [1:0][3:1];
    v v1(s[1][1]);
    assign s[1][1] = 1;

    logic [1:0] t [1:0][3:1];
    w w1(t[1][1]);
    assign t[1][1][0] = 1;

    logic u, v;
    x x1(u, v);
    assign {u, v} = 1;

    logic [2:4] z;
    y y1(z);
    assign z[2:3] = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
    CHECK(diags[2].code == diag::MultipleContAssigns);
    CHECK(diags[3].code == diag::MultipleContAssigns);
    CHECK(diags[4].code == diag::MultipleContAssigns);
    CHECK(diags[5].code == diag::MultipleContAssigns);
}

TEST_CASE("Multi assign through ref ports 3") {
    auto& code = R"(
module y(ref .a(foo));
    logic [5:3] foo;
    assign foo[3] = 1;
endmodule

module b(ref logic[7:0] a [2:6]);
    assign a[3][5:4] = 1;
endmodule

typedef struct { logic a[2:8]; } bar_t;
module c(ref bar_t a);
    assign a.a[4:5] = '{1, 0};
endmodule

module top;
    logic [2:4] z;
    y y1(z);
    assign z[4] = 1;

    struct packed { logic a; logic b; } [1:4] a [5:1];
    b b1(a);
    assign a[4][2].b = 1;

    bar_t d;
    c c1(d);
    assign d.a[4:5] = '{0, 1};
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
    CHECK(diags[2].code == diag::MultipleContAssigns);
}

TEST_CASE("Multi assign through ref ports 4") {
    auto& code = R"(
module m(a);
    ref a;
    logic [3:0] a;

    always_comb a[3] = 1;

    always_comb begin
        for (int i = 0; i < 4; i++)
            a[i] = 1;
    end
endmodule

module top;
    logic [3:0] a;
    m m1(a);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Multi assign through ref port expressions with non-literal selects") {
    auto& code = R"(
typedef struct { logic [1:0] x; logic y; } s_t;

module w1(ref .a(foo[0][1]));
    localparam P = 1;
    logic [1:0] foo[2][3];
    assign foo[0][P][0] = 1;
endmodule

module w2(ref .a(foo[P][1]));
    localparam P = 0;
    logic [1:0] foo[2][3];
    assign foo[0][1][1] = 1;
endmodule

module w3(ref .a(foo[0:1]));
    logic foo[3];
    assign foo[0] = 1;
    assign foo[2] = 1;
endmodule

module w4(ref .a(foo[1:2]));
    logic foo[3];
    assign foo[0:1] = '{1, 1};
endmodule

module w5(ref .a(foo[2:1]));
    localparam P = 2;
    logic [1:0] foo[3:0];
    assign foo[P][1] = 1;
endmodule

module w6(ref .a(foo[1]));
    localparam P = 1;
    s_t foo[2];
    assign foo[P].x[0] = 1;
    assign foo[0].y = 1;
endmodule

module w7(ref logic foo[2]);
    assign foo[0:0] = '{1};
endmodule

module top;
    logic [1:0] t1[1:0][3:1];
    w1 u1(t1[1][1]);
    assign t1[1][1][0] = 1;

    logic [1:0] t2[1:0][3:1];
    w2 u2(t2[1][1]);
    assign t2[1][1][1] = 1;

    logic t3[2];
    w3 u3(t3);
    assign t3[0] = 1;

    logic t4[2];
    w4 u4(t4);
    assign t4[0] = 1;
    assign t4[1] = 1;

    logic [1:0] t5[1:2];
    w5 u5(t5);
    assign t5[1][1] = 1;
    assign t5[2][0] = 1;

    s_t t6;
    w6 u6(t6);
    assign t6.x[0] = 1;
    assign t6.y = 1;

    logic t7[2];
    w7 u7(t7);
    assign t7[0] = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 7);
    for (auto& diag : diags)
        CHECK(diag.code == diag::MultipleContAssigns);
}

TEST_CASE("Multi assign complicated modport expressions") {
    auto& code = R"(
class C;
    int i;
endclass

interface I;
    logic [1:0] b, d;
    logic [2:3] c, e;
    C g;

    typedef struct { logic [1:0] q; logic [1:0] r; } S;

    modport m(output .a({b, c}), .d(S'{d, e}), .f(g), ref .h(g));
endinterface

module n(I.m im);
    C c = new;
    assign im.a[2] = 1;
    assign im.d.r[0] = 1;
    always_comb im.f = c;
    always_comb im.h = c;
endmodule

module top;
    I i();
    n n1(i);

    assign i.b[0] = 1;
    assign i.d = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
    CHECK(diags[2].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("For loop unrolling diagnostic preserves select info") {
    auto& code = R"(
module m;
    logic [3:0] a;
    always_comb a[2] = 1;
    always_comb begin
        for (int i = 0; i < 3; i++)
            a[i] = 1;
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);

    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:7:13: warning: variable 'a[2]' driven by always_comb procedure cannot be written to by any other process [-Wmultiple-always-assigns]
            a[i] = 1;
            ^~~~
source:4:17: note: also assigned here
    always_comb a[2] = 1;
                ^~~~
)");
}

TEST_CASE("Multi-ports with output segments register drivers correctly") {
    auto& code = R"(
module m({a, b});
    input a;
    output b;
endmodule

module top;
    logic [1:0] a;
    m m1(a);

    assign a[0] = 1;
    assign a[1] = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Hierarchical function call interaction with inst caching") {
    auto& code = R"(
module m;
    function foo;
        foo = 1;
    endfunction
endmodule

module top;
    m m1();
    m m2();

    logic a;
    always_comb begin
        a = m2.foo();
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multi-assign through iface modports false positive") {
    auto& code = R"(
interface I;
    logic a;
    modport i(input a);
    modport o(output a);
endinterface

module m(I.i incoming, I.o outgoing);
    assign outgoing.a = incoming.a;
endmodule

module top;
    I a(), b(), c();
    m m1(a, b);
    m m2(b, c);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multi-assign loop unroll in genblk regress") {
    auto& code = R"(
module m #(parameter int p);
    logic [2:0][4*p-1:0] arr;
    for (genvar g = 0; g < p; g++) begin
        localparam int lp = g * 4;
        always_comb begin
            for (int i = 0; i < 3; i++) begin
                arr[i][lp+:2] = '1;
            end
        end
    end
endmodule

module top;
    m #(4) m1();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Multi-assign with pre/post unary operators") {
    auto& code = R"(
module m;
    int i;
    always_comb i[1:0]++;
    always_comb --i[1:0];
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
}

TEST_CASE("Multi-assign for static local variables") {
    auto& code = R"(
module m(input a, int b);
    always_comb begin
        if (a) begin
        end
        else begin
            int i, j;
            i = b;

            if (a) begin
                j = 1;
            end
        end
    end

    always_latch begin
        if (a) begin
        end
        else begin
            int i, j;
            i = b;

            if (a) begin
                j = 1;
            end
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InferredLatch);
    CHECK(diags[1].code == diag::InferredComb);
}

TEST_CASE("Malformed literal checker arg driver crash regress GH #1884") {
    auto& code = R"(
module t;
    bit failure;
    mutex c((0_r), failure);
endmodule
checker mutex(input logic [31:0] sig, output bit failure);
    assert property ($onehot0(sig)) failure = 1'b0; else failure = 1'b1;
endchecker
)";

    // The code here is invalid because of the malformed literal, but we want to
    // make sure we don't crash in the analysis manager when the checker output
    // port connection ends up being a null expression.
    Compilation compilation;
    AnalysisManager analysisManager;

    auto tree = SyntaxTree::fromText(code);
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
    compilation.freeze();

    analysisManager.analyze(compilation);
}

TEST_CASE("Procedural checker with unconnected output port crash regress") {
    auto& code = R"(
module m;
    checker c(output int o); endchecker
    initial c c2();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto tree = SyntaxTree::fromText(code);
    compilation.addSyntaxTree(tree);
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnconnectedArg);
    compilation.freeze();

    analysisManager.analyze(compilation);
}

TEST_CASE("Multi-assign for output port variable with initializer") {
    auto& code = R"(
module m(output var reg r = 1);
   assign r = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MixedVarAssigns);
}

TEST_CASE("Multi-assign overlapping a range select of an unpacked array") {
    // The range select drives every element in it, not only the first one,
    // whatever the direction of the array range.
    auto& code = R"(
module m(input logic [7:0] a [3:0], input logic [7:0] b [0:3], input logic [7:0] c);
    logic [7:0] d [3:0];
    assign d[3:1] = a[3:1];
    assign d[1] = c;

    logic [7:0] e [0:3];
    assign e[1:3] = b[1:3];
    assign e[3] = c;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);
}

TEST_CASE("Multi-assign through the with range of a streaming unpack") {
    // The with range drives only the elements it names, not the whole array.
    auto& code = R"(
module m(input logic clk, input logic [15:0] x, input logic [7:0] y);
    logic [7:0] a [4];
    assign {>>{a with [2:3]}} = x;
    assign a[0] = y;
    assign a[3] = y;

    logic [7:0] b [4];
    always_comb {>>{b with [1 +: 2]}} = x;
    always_comb b[0] = y;

    logic [7:0] c [4];
    always_ff @(posedge clk) {>>{c with [0]}} <= y;
    always_ff @(posedge clk) c[1] <= y;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);
}

TEST_CASE("Methods that modify their object are tracked as drivers") {
    auto& code = R"(
module m(input logic clk);
    int q[$];
    string s;
    always_ff @(posedge clk) q.push_back(1);
    initial void'(q.pop_front());

    assign s = "abc";
    initial s.putc(0, "x");
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);
    CHECK(diags[1].code == diag::MixedVarAssigns);
}

TEST_CASE("Nettype aliases are the same nettype") {
    auto& code = R"(
module m;
    function automatic logic res(input logic d[]); return d.or(); endfunction
    nettype logic nt with res;
    nettype nt nt2;
    nt2 n;
    assign n = 1;
    assign n = 0;
endmodule

package p;
    nettype logic [3:0] nt;
    nettype nt nt2;
endpackage

module c import p::*; (input nt x);
endmodule

module m2 import p::*; ();
    nt2 a;
    c c1(a);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK(diags.empty());
}

TEST_CASE("Multi-driven checks with many drivers of the same bits") {
    // Most of these drivers are covered by earlier equivalent ones and left out
    // of overlap checks. The always_comb driver must still conflict with them.
    auto& code = R"(
module top;
    logic [7:0] v;
    initial begin
        v = 0;
        v[3:0] = 1;
    end

    always @* v[3:0] = 2;
    always @* v[3:0] = 3;
    always @* v[3:0] = 4;
    always @* v[2:1] = 5;

    always_comb v[1] = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);

    auto& top = compilation.getRoot().topInstances[0]->body;
    auto& sym = top.find("v")->as<VariableSymbol>();
    CHECK(analysisManager.getDrivers(sym).size() == 6);
}

TEST_CASE("Interface port drivers applied to cached instances") {
    // Interface port drivers in a cached body are applied to every other
    // instance, but identical ones only once per instance.
    auto& code = R"(
interface I;
    logic [3:0] v;
    wire w;
endinterface

module m(I i, input clk);
    always_ff @(posedge clk) i.v[0] <= 1;
    assign i.w = 1;
    assign i.w = 0;
endmodule

module top(input clk);
    I i();
    m m0(i, clk), m1(i, clk), m2(i, clk), m3(i, clk);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleAlwaysAssigns);

    auto& top = compilation.getRoot().topInstances[0]->body;
    auto& iface = top.find("i")->as<InstanceSymbol>().body;
    auto& w = iface.find("w")->as<ValueSymbol>();
    CHECK(analysisManager.getDrivers(w).size() == 5);
}

TEST_CASE("Output port coercion is reported for every output port driver") {
    // Coercion warnings are reported for each overlapping port driver, so output
    // port drivers covering the same bits all have to be kept.
    auto& code = R"(
module sub(output wire o1, output wire o2);
endmodule

module top;
    wire w;
    sub s1(.o1(w), .o2(w));
    sub s2(.o1(w), .o2(w));
    assign w = 1'b1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 4);
    for (auto& diag : diags)
        CHECK(diag.code == diag::OutputPortCoercion);
}

TEST_CASE("Conflicting continuous interface port drivers in every cached instance") {
    // Identical continuous interface port drivers conflict with each other within
    // one instance, so all of them are applied to the other instances.
    auto& code = R"(
interface I;
    logic v;
endinterface

module leaf(I p);
    assign p.v = 1;
    assign p.v = 0;
endmodule

module top;
    I i1(), i2();
    leaf l1(i1);
    leaf l2(i2);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultipleContAssigns);

    auto& top = compilation.getRoot().topInstances[0]->body;
    for (auto name : {"i1", "i2"}) {
        auto& v = top.find(name)->as<InstanceSymbol>().body.find("v")->as<ValueSymbol>();
        CHECK(analysisManager.getDrivers(v).size() == 2);
    }
}

TEST_CASE("Interface port drivers reach through nested cached instances") {
    // drv's body is canonical in a1, m1.d reuses it, and m2 reuses m1's body
    // without its own d. The drivers must still reach h.arr[1] through m2 and
    // h.arr[2] through o2 one level up.
    auto& code = R"(
interface I; logic x; logic y; endinterface
module holder; I arr[3](); endmodule
module drv(I p, input c); assign p.x = 1; always_ff @(posedge c) p.y <= 1; endmodule
module mid(I q, input c); drv d(q, c); endmodule
module outer(I r, input c); mid m(r, c); endmodule
module top(input c);
    holder h();
    I solo();
    drv a1(solo, c);
    mid m1(h.arr[0], c);
    mid m2(h.arr[1], c);
    outer o2(h.arr[2], c);
    assign h.arr[1].x = 0;
    assign h.arr[2].y = 0;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(std::ranges::count(diags, diag::MultipleContAssigns, &Diagnostic::code) == 1);
    CHECK(std::ranges::count(diags, diag::MixedVarAssigns, &Diagnostic::code) == 1);

    // Each element gets one driver of each of x and y through drv, plus the
    // assignment in top for arr[1].x and arr[2].y.
    auto& h = compilation.getRoot().topInstances[0]->body.find("h")->as<InstanceSymbol>().body;
    auto& arr = h.find("arr")->as<InstanceArraySymbol>();
    const size_t expected[3][2] = {{1, 1}, {2, 1}, {1, 2}};
    for (size_t i = 0; i < 3; i++) {
        auto& body = arr.elements[i]->as<InstanceSymbol>().body;
        CHECK(analysisManager.getDrivers(body.find("x")->as<ValueSymbol>()).size() ==
              expected[i][0]);
        CHECK(analysisManager.getDrivers(body.find("y")->as<ValueSymbol>()).size() ==
              expected[i][1]);
    }
}

TEST_CASE("Drivers of interfaces connected to top-level ports") {
    // The interfaces are created automatically, since nothing connects to the ports.
    // They need to be fully elaborated before analysis starts.
    auto& code = R"(
interface J; logic q = 1; endinterface
interface I;
    J j();
    logic v = 1;
    logic w;
    modport mp(output w);
endinterface

module top(I a, I.mp b[2]);
    assign a.v = 0;
    assign a.j.q = 0;
    assign b[1].w = 0;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MixedVarAssigns);
    CHECK(diags[1].code == diag::MixedVarAssigns);
}

TEST_CASE("Interface port array drivers in cached instances") {
    auto conflicts = [](std::string_view code) {
        Compilation compilation;
        AnalysisManager analysisManager;
        std::vector<std::string> paths;
        for (auto& diag : analyze(std::string(code), compilation, analysisManager)) {
            CHECK(diag.code == diag::MultipleContAssigns);
            REQUIRE(diag.symbol);
            paths.push_back(diag.symbol->getHierarchicalPath());
        }
        std::ranges::sort(paths);
        return paths;
    };

    // Each instance in the array drives one element of the parent's port.
    CHECK(conflicts(R"(
interface I; logic v; endinterface
module leaf(I p); assign p.v = 1; endmodule
module mid(I ip[2]); leaf u[2](.p(ip)); endmodule
module top;
    I a[2](), b[2]();
    mid m1(a), m2(b);
    assign a[0].v = 0;
    assign b[1].v = 0;
endmodule
)") == std::vector<std::string>{"top.a[0]", "top.b[1]"});

    // The arrays are in opposite directions, so p[0] is ip[1].
    const auto defs = R"(
interface I; logic v; endinterface
module leaf(I p[1:0]); assign p[0].v = 1; endmodule
module mid(I ip[0:1]); leaf u(.p(ip)); endmodule
)"s;
    CHECK(conflicts(defs + R"(
module top;
    I a[0:1](), b[0:1]();
    mid m1(a), m2(b);
    assign a[1].v = 0;
    assign b[1].v = 0;
endmodule
)") == std::vector<std::string>{"top.a[1]", "top.b[1]"});
    CHECK(conflicts(defs + R"(
module top;
    I a[0:1](), b[0:1]();
    mid m1(a), m2(b);
    assign a[0].v = 0;
    assign b[0].v = 0;
endmodule
)")
              .empty());

    // Two dimensions, with a range select along the way. p[0] is ip[i][1], and
    // u[i] gets ip[1 - i].
    CHECK(conflicts(R"(
interface I; logic v; endinterface
module leaf(I p[0:1]); assign p[0].v = 1; endmodule
module inner(I q[2:0]); leaf l(.p(q[1:0])); endmodule
module mid(I ip[1:0][0:2]); inner u[0:1](.q(ip)); endmodule
module top;
    I a[1:0][0:2](), b[1:0][0:2]();
    mid m1(a), m2(b);
    assign b[0][0].v = 0;
    assign b[1][1].v = 0;
    assign b[0][2].v = 0;
endmodule
)") == std::vector<std::string>{"top.b[1][1]"});
}

TEST_CASE("Interface port drivers through hierarchical connections into cached instances") {
    // The interfaces are connected by hierarchical name, so the instances get
    // their own bodies and each gets its own drivers.
    auto& code = R"(
interface ifc;
    logic v;
    for (genvar i = 0; i < 2; i++) begin : g
        logic gv;
    end
endinterface

module inner(ifc i);
    assign i.v = 1'b1;
    assign i.g[1].gv = 1'b1;
endmodule

module mid; ifc z(); endmodule

module top;
    mid m0();
    mid mm();
    inner a(m0.z);
    inner b(mm.z);
    inner c(mm.z);
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultipleContAssigns);
    CHECK(diags[1].code == diag::MultipleContAssigns);

    auto& top = compilation.getRoot().topInstances[0]->body;
    auto& mm = top.find("mm")->as<InstanceSymbol>();
    CHECK(mm.getCanonicalBody() == nullptr);

    auto& z = mm.body.find("z")->as<InstanceSymbol>().body;
    CHECK(analysisManager.getDrivers(z.find("v")->as<ValueSymbol>()).size() == 2);
}

TEST_CASE("An analysis manager can analyze more than one compilation") {
    // Drivers through the interface port of a non-canonical
    // instance are applied in both analyses.
    auto& code = R"(
interface I; logic a; endinterface
module m(I i); assign i.a = 1; endmodule
module top;
    I i1(), i2();
    m m1(i1);
    m m2(i2);
    assign i2.a = 0;
endmodule
)";

    // The diagnostics accumulate, one for each compilation.
    AnalysisManager am;
    Compilation compilations[2];
    for (size_t i = 0; i < 2; i++) {
        auto diags = analyze(code, compilations[i], am);
        REQUIRE(diags.size() == i + 1);
        for (auto& diag : diags)
            CHECK(diag.code == diag::MultipleContAssigns);
    }
}

TEST_CASE(
    "Drivers reaching a shared body from several cached bodies are chosen deterministically") {
    // O's instances in top share a body, and each A in it reuses the A
    // instantiated directly in top. The drivers reaching o2's copy from the As
    // are all equivalent, so the first in source order is used.
    auto& code = R"(
interface I; logic x; endinterface
module top(input clk);
    I ic(), i3(), i4();
    assign i4.x = 0;
    A0 c0(ic, clk);
    A1 c1(ic, clk);
    A2 c2(ic, clk);
    O o1(i3, clk);
    O o2(i4, clk);
endmodule
module O(I p, input clk);
    A2 a2(p, clk);
    A1 a1(p, clk);
    A0 a0(p, clk);
endmodule
module A0(I p, input clk); always_ff @(posedge clk) p.x <= 0; endmodule
module A1(I p, input clk); always_ff @(posedge clk) p.x <= 1; endmodule
module A2(I p, input clk); always_ff @(posedge clk) p.x <= 0; endmodule
)";

    for (int i = 0; i < 4; i++) {
        Compilation compilation;
        AnalysisManager analysisManager;

        auto diags = analyze(code, compilation, analysisManager);
        auto it = std::ranges::find(diags, diag::MixedVarAssigns, &Diagnostic::code);
        REQUIRE(it != diags.end());
        CHECK(compilation.getSourceManager()->getLineNumber(it->location) == 17);
    }
}

TEST_CASE("Input port coercion is reported for every assignment to the port net") {
    auto& code = R"(
module top;
    wire w;
    m m(w);
    assign m.a = 1;
    assign m.a = 0;
    assign m.a = 1'bz;
endmodule
module m(input wire a); endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK(diags.size() == 3);
    CHECK(std::ranges::all_of(diags, [](auto& d) { return d.code == diag::InputPortCoercion; }));
}

TEST_CASE("Drivers of global symbols from cached instances") {
    // Each of these drives something declared outside of any instance from two
    // instances that share a body, which should be the same as if they didn't.
    auto check = [](std::string_view globals, std::string_view body, DiagCode expected) {
        CAPTURE(globals, body);
        auto code = fmt::format(R"(
{}
module m(input logic clk);
    {}
endmodule

module top(input logic clk);
    m a(clk);
    m b(clk);
endmodule
)",
                                globals, body);

        Compilation compilation;
        AnalysisManager analysisManager;

        auto diags = analyze(code, compilation, analysisManager);
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == expected);
    };

    auto unitVar = "logic v;";
    check(unitVar, "assign v = 1;", diag::MultipleContAssigns);
    check(unitVar, "if (1) begin : g assign v = 1; end", diag::MultipleContAssigns);
    check(unitVar, "always_comb v = clk;", diag::MultipleAlwaysAssigns);
    check(unitVar, "always_ff @(posedge clk) v <= 1;", diag::MultipleAlwaysAssigns);
    check("package p; logic v; endpackage", "assign p::v = 1;", diag::MultipleContAssigns);
    check("package p; logic v; endpackage", "import p::*; assign v = 1;",
          diag::MultipleContAssigns);
    check("class C; static logic v; endclass", "assign C::v = 1;", diag::MultipleContAssigns);
    check("uwire v;", "assign v = 1;", diag::MultipleUWireDrivers);
    check("nettype logic nt; nt v;", "assign v = 1;", diag::MultipleUDNTDrivers);

    // Through a function or checker.
    check("logic v; function automatic void f; v = 1; endfunction", "always_comb f();",
          diag::MultipleAlwaysAssigns);
    check("package p; function logic f(logic a); f = a; endfunction endpackage",
          "logic r; always_comb r = p::f(clk);", diag::MultipleAlwaysAssigns);
    check("logic v; checker c(logic k); always_ff @(posedge k) v <= 1; endchecker", "c x(clk);",
          diag::MultipleAlwaysAssigns);

    // From a nested instance, including through its ports.
    check("logic v; module l; assign v = 1; endmodule module k; l x(); endmodule", "k x();",
          diag::MultipleContAssigns);
    check("logic v; module l(output logic q); assign q = 1; endmodule", "l x(v);",
          diag::MultipleContAssigns);
    check("logic v; module l(ref logic r); always_comb r = 1; endmodule", "l x(v);",
          diag::MultipleAlwaysAssigns);
    check("logic v; module l(ref logic r); always_comb r = 1; endmodule "
          "module k(ref logic r); l x(r); endmodule",
          "k x(v);", diag::MultipleAlwaysAssigns);
}

TEST_CASE("Allowed drivers of global symbols from cached instances") {
    auto& code = R"(
package p;
    function automatic logic f(logic a);
        logic t;
        t = a;
        return t;
    endfunction
endpackage

wire w;
logic v1, v2, v3, v4;

checker c(logic k);
    logic t;
    always_ff @(posedge k) t <= 1;
endchecker

module drive(ref logic r);
    always_comb r = 1;
endmodule

module m(input logic clk);
    // Nets can have more than one driver, and so can variables that
    // are only assigned in general purpose procedures.
    assign w = clk;
    initial v1 = 0;
    always @(posedge clk) v2 <= 1;

    // Automatic variables and checker variables aren't shared.
    logic r;
    always_comb r = p::f(clk);
    c x(clk);
endmodule

module once;
    // The second instance shares a body but isn't connected to v3.
    logic l;
    drive d1(v3);
    drive d2(l);
    assign v4 = 1;
endmodule

module top(input logic clk);
    m a(clk);
    m b(clk);
    once o();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}
