// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "AnalysisTests.h"

#include "slang/analysis/DataFlowAnalysis.h"

class TestAnalysis : public AbstractFlowAnalysis<TestAnalysis, int> {
public:
    TestAnalysis(const Symbol& symbol) : AbstractFlowAnalysis(symbol, {}) {}

    void handle(const NamedValueExpression& expr) {
        getState() += 1;
        visitExpr(expr);
    }

    void joinState(int& state, const int& other) const { state += other; }
    void meetState(int& state, const int& other) const { state = std::min(state, other); }
    int copyState(const int& state) const { return state; }
    int unreachableState() const { return 0; }
    int topState() const { return 0; }

    int getCurrentState() const { return getState(); }
};

TEST_CASE("Basic flow analysis") {
    auto tree = SyntaxTree::fromText(R"(
module m(input clk, input rst, output logic a, input logic b);
    always @(posedge clk) begin
        if (rst)
            a <= 0;
        else
            a <= b;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().topInstances[0]->body;
    auto& proc = m.membersOfType<ProceduralBlockSymbol>().front();

    TestAnalysis analysis(proc);
    analysis.run(proc.getBody());
    CHECK(!analysis.bad);
    CHECK(analysis.getCurrentState() == 5);
}

TEST_CASE("Inferred latch test") {
    auto& code = R"(
module m(input clk, input rst, input [2:0] in, output logic out);
    struct { logic a; logic b; } s;
    always_comb begin
        if (rst) begin
            s.a = 0;
            s.b = 0;
        end
        else begin
            s.a = 1;
        end
    end

    always_comb begin
        case(in[1:0])
            2'b00:  out = 1'b0;
            2'b01:  out = 1'b1;
            2'b10:  out = 1'b1;
            // inferred latch "out" :: missing condition 2'b11/default
        endcase
    end

    logic flop0, flop1, flop2, flop3;
    logic next0, next1, next2, next3;
    logic b,c;

    always_comb begin
        next0 = flop0;
        next1 = flop1;
        // inferred latch "next2" :: missing initial condition
        next3 = flop3;
        case(in[2:0])
            3'b001:             next0 = in[0];
            3'b010:  if(b)      next1 = in[0];
            3'b100:  if(c)      next2 = in[0];
            default: if(!b&&!c) next3 = in[0];
        endcase
    end

    parameter p = 4;
    logic [p-1:0] slots;
    logic q,r,t;
    always_comb begin
        for (int i = 0; i < p; i++) begin
            if (b) slots[i] = 1;
            else   slots[i] = 0;
        end

        for (;;) begin
            q = 1;
            break;
        end

        forever begin
            r = 1;
            break;
            t = 1;
        end
    end

    logic u, v;
    always_comb begin
        while (0) begin
            u = 1;
        end
        while (1) begin
            v = 1;
            break;
        end
    end

    I iface();
    n n1(iface);

    typedef enum logic [2:0] {
        A, B, C, D,
        E, F, G, H
    } e_t;

    e_t e;
    logic x;

    always_comb begin
        case (e)
            A, B, C, D: x = 1'b1;
            default: x = 1'b0;
        endcase
    end
endmodule

interface I;
    logic a;
    modport m(output a);
endinterface

module n(I.m i);
    always_comb begin
        i.a = 1;
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::InferredLatch);
    CHECK(diags[1].code == diag::InferredLatch);
    CHECK(diags[2].code == diag::InferredLatch);
    CHECK(diags[3].code == diag::CaseEnumExplicit);
}

TEST_CASE("Inferred latch warning correct LSP in message") {
    auto& code = R"(
module m;
    struct packed { int a; int b; } s;
    logic c;

    always_comb begin
        if (c) begin
            s.a = 1;
            s.b[0] = 1;
            s.b[1] = 1;
        end
        else begin
            s[0] = 1;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:8:13: warning: latch inferred for 's.a' because it is not assigned on all control paths [-Winferred-latch]
            s.a = 1;
            ^~~
source:10:13: warning: latch inferred for 's.b[1]' because it is not assigned on all control paths [-Winferred-latch]
            s.b[1] = 1;
            ^~~~~~
)");
}

TEST_CASE("Data flow with class members") {
    auto& code = R"(
class C;
    int i;
endclass

function C foo;
    return null;
endfunction

module m(input a);
    C c;
    always_comb begin
        if (a) begin
            foo().i = 1;
            foo().i = 2;
            c.i = 3;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Data flow with constants in repeat, randcase, foreach") {
    auto& code = R"(
module m;
    int i, j, k, l, n, o, p;
    int d[3][][2];
    logic [1:0] e[2][1];
    always_comb begin
        repeat (1) begin
            i = 1;
        end

        randcase
            0: ;
            1: j = 1;
        endcase

        randcase
            2: k = 1;
            1: k = 1;
        endcase

        randcase
            0: l = 1;
            0: l = 2;
        endcase

        foreach (d[a, b, c]) begin
            n = 1;
        end

        foreach (d[a, , c]) begin
            o = 1;
        end

        foreach (e[a, b, c]) begin
            p = 1;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InferredLatch);
}

TEST_CASE("Functions with missing returns") {
    auto& code = R"(
function int foo;
endfunction

function int bar(input a);
    if (a) begin
        return 1;
    end
endfunction

function int baz;
    while (1) begin
        return 1;
    end
endfunction

function int boz(input a);
    if (a) begin
        return 1;
    end
    boz = 2;
endfunction

function int fiz(input a);
    if (a) begin
        fiz = 1;
    end
endfunction
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MissingReturn);
    CHECK(diags[1].code == diag::IncompleteReturn);
    CHECK(diags[2].code == diag::IncompleteReturn);
}

TEST_CASE("Unevaluated syscall args don't contribute to data flow") {
    auto& code = R"(
module m;
    int i, j;
    always_comb begin
        if (i) begin
            i = 1;
            j = 2;
        end
        else begin
            j = $bits((i = 2));
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InferredLatch);
}

TEST_CASE("Analysis with syscalls that never return") {
    auto& code = R"(
function int foo(int i);
    if (i == 0)
        return 1;
    else if (i == 1)
        return 2;
    else
        $fatal();
endfunction
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("For loop analysis crash regress -- GH #1292") {
    auto& code = R"(
module Test (
  input  logic clk,
  input  logic in,
  output logic out
);

  logic internal[4];

  assign internal[0] = in;
  assign out = internal[3];

  always_ff @(posedge clk) begin
    internal[1] <= internal[0];
    for (int stage = 2; stage <= 3; stage++) begin
      internal[stage] <= internal[stage-1];
    end
  end

endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("For loop unrolling with automatic var declared outside loop header") {
    // An automatic loop variable initialized in the for header (but declared
    // before it) should be successfully unrolled, just like one declared inside.
    auto& code = R"(
module Test;
  logic [3:0] a;
  always_comb begin
    automatic int i;
    for (i = 0; i < 4; i++) begin
      a[i] = 1'b1;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("For loop unrolling with multiple automatic vars declared outside loop header") {
    // Multiple automatic loop variables initialized in the for header (but
    // declared before it) should all be successfully unrolled.
    auto& code = R"(
module Test;
  logic [3:0] a;
  logic [3:0] b;
  always_comb begin
    automatic int i;
    automatic int j;
    for (i = 0, j = 3; i < 4; i++, j--) begin
      a[i] = 1'b1;
      b[j] = 1'b0;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("For loop with missing steps: body executes at least once (automatic var)") {
    auto& code = R"(
module Test;
  logic [3:0] a;
  always_comb begin
    automatic int i;
    for (i = 0; i < 4; ) begin
      a[i] = 1'b1;
      i++;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("For loop with a non-constant stop condition may execute its body") {
    // The stop condition can't be evaluated, so the body may or may not run;
    // it must not be treated as unreachable, which would drop its drivers
    // (and hide the latch inferred for when it doesn't run).
    auto& code = R"(
module Test(input int n);
  int x;
  always_comb begin
    for (int i = 0; i < n; i++)
      x = i;
  end
  assign x = 1;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InferredLatch);
    CHECK(diags[1].code == diag::MixedVarAssigns);
}

TEST_CASE("For loop with missing steps: body never executes when condition initially false") {
    auto& code = R"(
module Test;
  logic [3:0] a;
  always_comb begin
    automatic int i;
    // condition is false from the start: loop body never runs
    for (i = 10; i < 4; ) begin
      a[i] = 1'b1;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LoopCondNotModified);
}

TEST_CASE("For loop with no stop expression: body always executes") {
    // A loop with no stop expression is infinite. The body is guaranteed to
    // execute at least once and the normal exit path is unreachable.
    auto& code = R"(
module Test;
  logic [3:0] a;
  always_comb begin
    automatic int i = 0;
    for (; ; i++) begin
      a[i] = 1'b1;
      if (i == 3) break;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("For loop unrolling with static var declared outside loop header") {
    // Static loop variables are only unrolled when the user opts in.
    auto& code = R"(
module m(input logic [7:0] g, output logic [7:0] b);
  integer i;
  always_comb
    for (i = 0; i < 8; i = i + 1) b[i] = g[i];
endmodule
)";

    SECTION("Default") {
        Compilation compilation;
        AnalysisManager analysisManager;

        auto diags = analyze(code, compilation, analysisManager);
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::InferredLatch);
    }

    SECTION("UnrollStaticLoopVars") {
        AnalysisOptions options;
        options.flags = AnalysisFlags::UnrollStaticLoopVars;

        Compilation compilation;
        AnalysisManager analysisManager(options);

        auto diags = analyze(code, compilation, analysisManager);
        CHECK_DIAGS_EMPTY;
    }
}

TEST_CASE("Continue statements in loops don't hide latches -- GH #2228") {
    auto& code = R"(
module m(input logic [3:0] c, input int n, output logic [3:0] x, output logic [3:0] a,
         output logic [3:0] b, output logic [3:0] d, output logic e);
  always_comb
    for (int i = 0; i < 4; i++) begin
      if (c[i]) continue;
      x[i] = 1'b1;
    end

  // Assigned before the continue, so no latch.
  always_comb
    for (int i = 0; i < 4; i++) begin
      a[i] = 1'b0;
      if (c[i]) continue;
      a[i] = 1'b1;
    end

  // The continue only skips iterations of the inner loop.
  always_comb
    for (int i = 0; i < 4; i++) begin
      for (int j = 0; j < 2; j++) begin
        if (c[j]) continue;
      end
      b[i] = 1'b1;
    end

  always_comb begin
    automatic int k = 0;
    do begin
      k++;
      if (c[0]) continue;
      e = 1'b1;
    end while (k < n);
  end

  always_comb
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 1; j++) begin
        if (c[i]) continue;
        d[i] = 1'b1;
      end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::InferredLatch);
    CHECK(diags[1].code == diag::InferredLatch);
    CHECK(diags[2].code == diag::InferredLatch);

    std::string result = "\n" + report(diags);
    CHECK(result.find("'x[0]'") != std::string::npos);
    CHECK(result.find("'e'") != std::string::npos);
    CHECK(result.find("'d[0]'") != std::string::npos);
}

TEST_CASE("Latch with conditions inside loop regress -- GH #1364") {
    auto& code = R"(
module Test;
  logic [3:0][31:0] a;

  always_comb begin
    for (int i = 0; i < 4; i++) begin
      if (i == 0) begin
        a[i] = 0;
      end
      else if (i == 1) begin
        a[i] = 1;
      end
      else if (i == 2) begin
        a[i] = 2;
      end
      else if (i == 3) begin
        a[i] = 3;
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

TEST_CASE("For loop body modifying iter var stops unrolling -- GH #1817") {
    // The loop body assigns to the iteration variable, so the iteration values
    // computed from the loop header don't match what the body actually sees.
    auto& code = R"(
module top;
  logic a;
  always_latch begin
    for (int i = 0; i < 2; ++i) begin
      i = 100;
      if (i == 1)
        a = 1;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LoopVarModify);
}

TEST_CASE("For loop body modifying iter var infers latch -- GH #1817") {
    // Because the body assigns i = 2, the test i == 2 can no longer be proven
    // false during unrolling. With unrolling disabled, 'a' is correctly seen as
    // only conditionally assigned, which infers a latch.
    auto& code = R"(
module top;
  logic a;
  always_comb begin
    for (int i = 0; i < 2; ++i) begin
      i = 2;
      if (i == 2)
        a = 1;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::LoopVarModify);
    CHECK(diags[1].code == diag::InferredLatch);
}

TEST_CASE("For loop reading but not writing iter var still unrolls -- GH #1817") {
    // Reading the iteration variable in the body (without writing it) must not
    // disable unrolling. Here the branch guard depends on the iteration variable
    // being a known constant; if the loop weren't unrolled, 'a' would be only
    // conditionally assigned and infer a latch. Correct unrolling proves every
    // bit of 'a' is assigned, so there are no diagnostics.
    auto& code = R"(
module top;
  logic [3:0] a;
  always_comb begin
    for (int i = 0; i < 4; i++) begin
      if (i < 4)
        a[i] = 1'b1;
    end
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("No latch inferred when first loop iteration is proven -- GH #1870") {
    // Same loop shape as above inside always_comb. Since at least one iteration
    // is guaranteed, the assignment to c must not be discarded.
    auto& code = R"(
module m(input in);
    reg c;
    always_comb begin
        automatic int j = 4;
        for (int i = 0; i < (i == 0 ? 4 : j); i++) begin
            c = in;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("No latch inferred for always_latch") {
    auto& code = R"(
module m(input clk, input rst, input [2:0] in, output logic out, output logic out1);
    struct { logic a; logic b; } s, s1;
    always_latch begin
        if (rst) begin
            s.a = 0;
            s.b = 0;
        end
        else begin
            s.a = 1;
            s.b = 0;
        end
    end
    always_latch begin
        if (rst) begin
            s1.a = 0;
            s1.b = 0;
        end
        // inferred latches on "s1.a" and "s1.b" :: missing else branch
    end
    always_latch begin
        case(in[1:0])
            2'b00:  out1 = 1'b0;
            2'b01:  out1 = 1'b1;
            2'b10:  out1 = 1'b1;
            // inferred latch "out" :: missing condition 2'b11/default
        endcase
    end
    always_latch begin
        case(in[1:0])
            2'b00:  out = 1'b0;
            2'b01:  out = 1'b1;
            2'b10:  out = 1'b1;
            // inferred latch "out" :: missing condition 2'b11/default
        endcase
    end
    logic flop0, flop1, flop2, flop3;
    logic next0, next1, next2, next3;
    logic b,c;
    always_latch begin
        next0 = flop0;
        next1 = flop1;
        // inferred latch "next2" :: missing initial condition
        next3 = flop3;
        case(in[2:0])
            3'b001:             next0 = in[0];
            3'b010:  if(b)      next1 = in[0];
            3'b100:  if(c)      next2 = in[0];
            default: if(!b&&!c) next3 = in[0];
        endcase
    end
    parameter p = 4;
    logic [p-1:0] slots;
    logic q,r,t;
    always_latch begin
        for (int i = 0; i < p; i++) begin
            if (b) slots[i] = 1;
            else   slots[i] = 0;
        end
        for (;;) begin
            q = 1;
            break;
        end
        forever begin
            r = 1;
            break;
            t = 1;
        end
    end
    logic u, v;
    always_latch begin
        while (0) begin
            u = 1;
        end
        while (1) begin
            v = 1;
            break;
        end
    end
    I iface();
    n n1(iface);
    typedef enum logic [2:0] {
        A, B, C, D,
        E, F, G, H
    } e_t;
    e_t e;
    logic x;
    always_latch begin
        case (e)
            A, B, C, D: x = 1'b1;
            default: x = 1'b0;
        endcase
    end
endmodule
interface I;
    logic a;
    modport m(output a);
endinterface
module n(I.m i);
    always_latch begin
        i.a = 1;
    end
endmodule
module test10(out);
  output reg [2:0] out;
  reg en;
  always_latch begin
    out[1] <= 1;
    case (en)
      2'b00 : out[1] <= 1'b1;
      2'b10 : out[2] <= 1'b1;
      default : ;
    endcase
  end
endmodule // test
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 13);
    CHECK(diags[0].code == diag::InferredComb);
    CHECK(diags[1].code == diag::InferredComb);
    CHECK(diags[2].code == diag::InferredComb);
    CHECK(diags[3].code == diag::InferredComb);
    CHECK(diags[4].code == diag::InferredComb);
    CHECK(diags[5].code == diag::InferredComb);
    CHECK(diags[6].code == diag::InferredComb);
    CHECK(diags[7].code == diag::InferredComb);
    CHECK(diags[8].code == diag::InferredComb);
    CHECK(diags[9].code == diag::CaseEnumExplicit);
    CHECK(diags[10].code == diag::InferredComb);
    CHECK(diags[11].code == diag::InferredComb);
    CHECK(diags[12].code == diag::InferredComb);
}

TEST_CASE("DFA with missing function call error -- GH #1426") {
    auto& code = R"(
function reg foo0(reg q);
    return bar(q);
endfunction
)";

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

TEST_CASE("Always without timing control analysis") {
    auto& code = R"(
module timing_test;
    logic clk, a, b, c;
    // This should trigger AlwaysWithoutTimingControl
    always begin
        a = b;
    end
    // This should be fine (has timing control)
    always @(posedge clk) begin
        b = a;
    end
    // This should trigger it (assertion doesn't count as timing control)
    always begin
        assert property (@(posedge clk) a |=> b);
    end
    // Test subroutine calls
    function void my_func();
        // No timing control in function
    endfunction
    task my_task();
        @(posedge clk);  // Has timing control
    endtask
    task my_task_2();
        my_task();
    endtask
    // This should be fine (calls task which calls task with timing)
    always begin
        my_task_2();
    end
    // This should trigger diagnostic (calls function without timing)
    always begin
        my_func();
    end
    // This should be fine (calls task with timing)
    always begin
        my_task();
    end
    // Test with wait statements (should be valid)
    always begin
        wait(clk);
        c = a;
    end
    // Test with delay control (should be valid)
    always begin
        #10 c = b;
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::AlwaysWithoutTimingControl);
    CHECK(diags[1].code == diag::AlwaysWithoutTimingControl);
    CHECK(diags[2].code == diag::AlwaysWithoutTimingControl);
}

TEST_CASE("Always with intra-assignment timing controls") {
    {
        // with timing control
        auto& code = R"(
module m;
    logic clk;
    always clk = #1 ~clk;
endmodule
)";

        Compilation compilation;
        AnalysisManager analysisManager;

        auto diags = analyze(code, compilation, analysisManager);
        CHECK_DIAGS_EMPTY;
    }

    {

        // without timing control
        auto& code = R"(
    module m;
        logic clk;
        always clk = ~clk;
        endmodule
    )";
        Compilation compilation;
        AnalysisManager analysisManager;

        auto diags = analyze(code, compilation, analysisManager);
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::AlwaysWithoutTimingControl);
    }
}

struct CustomState : public DataFlowState {};

class CustomDFA : public DataFlowAnalysis<CustomDFA, CustomState> {
public:
    std::string& callName;

    CustomDFA(AnalysisContext& context, const Symbol& symbol, std::string& callName) :
        DataFlowAnalysis(context, symbol, false), callName(callName) {}

    void handle(const CallExpression& call) {
        DataFlowAnalysis::handle(call);
        callName = std::string(call.getSubroutineName());
    }
};

TEST_CASE("Custom DFA API test") {
    auto& code = R"(
function void foo;
endfunction

module m;
    always_comb foo();
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    std::string callName;

    analysisManager.setCustomDFAProvider([&](AnalysisContext& context, const Symbol& symbol,
                                             const AnalyzedProcedure* parentProcedure) {
        CustomDFA dfa(context, symbol, callName);
        dfa.run();

        if (dfa.bad)
            return AnalyzedProcedure(symbol, parentProcedure);
        else
            return AnalyzedProcedure(context, symbol, parentProcedure, dfa);
    });

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;

    CHECK(callName == "foo");
}

namespace {

// A simple "may" analysis: tracks, for each variable, the set of variables
// read by the assignments to it that may reach the current point.
struct ReachingDefsState {
    bool reachable = true;
    std::map<std::string_view, std::set<std::string_view>> defs;
};

class ReachingDefsAnalysis : public AbstractFlowAnalysis<ReachingDefsAnalysis, ReachingDefsState> {
public:
    using Base = AbstractFlowAnalysis<ReachingDefsAnalysis, ReachingDefsState>;

    bool overrideLoopExit;

    ReachingDefsAnalysis(const Symbol& symbol, bool overrideLoopExit) :
        Base(symbol, {}), overrideLoopExit(overrideLoopExit) {}

    void handle(const AssignmentExpression& expr) {
        visitExpr(expr);

        auto lhs = expr.left().as_if<NamedValueExpression>();
        auto& state = getState();
        if (!lhs || !state.reachable)
            return;

        std::set<std::string_view> reads;
        expr.right().visit(makeVisitor(
            [&](auto&, const NamedValueExpression& nve) { reads.insert(nve.symbol.name); }));
        state.defs[lhs->symbol.name] = std::move(reads);
    }

    void loopExit(ReachingDefsState& exitState, ReachingDefsState& bodyState,
                  WillExecute bodyWillExecute) {
        if (!overrideLoopExit) {
            Base::loopExit(exitState, bodyState, bodyWillExecute);
            return;
        }

        if (bodyWillExecute == WillExecute::Yes)
            exitState = std::move(bodyState);
        else if (bodyWillExecute == WillExecute::Maybe)
            joinState(exitState, bodyState);
    }

    void joinState(ReachingDefsState& result, const ReachingDefsState& other) const {
        if (!other.reachable)
            return;

        if (!result.reachable) {
            result = other;
            return;
        }

        for (auto& [name, reads] : other.defs)
            result.defs[name].insert(reads.begin(), reads.end());
    }

    void meetState(ReachingDefsState& result, const ReachingDefsState& other) const {
        if (!other.reachable) {
            result.reachable = false;
            return;
        }

        for (auto& [name, reads] : other.defs)
            result.defs[name].insert(reads.begin(), reads.end());
    }

    ReachingDefsState copyState(const ReachingDefsState& state) const { return state; }
    ReachingDefsState unreachableState() const { return {false, {}}; }
    ReachingDefsState topState() const { return {}; }

    std::set<std::string_view> getDefs(std::string_view name) { return getState().defs[name]; }
};

} // namespace

TEST_CASE("Flow analysis loopExit hook") {
    auto tree = SyntaxTree::fromText(R"(
module m(input int n, input logic a, input logic g, input logic h);
    logic arr[];
    logic b;
    always_comb begin
        b = a;
        for (int i = 0; i < n; i++) b = g;
    end
    always_comb begin
        b = a;
        for (int i = 0; i < 2; i++) b = g;
    end
    always_comb begin
        b = a;
        for (int i = 0; i < n; i++) begin
            b = g;
            if (h) break;
            b = h;
        end
    end
    always_comb begin
        b = a;
        while (n > 0) b = g;
    end
    always_comb begin
        b = a;
        repeat (n) b = g;
    end
    always_comb begin
        b = a;
        foreach (arr[i]) b = g;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().topInstances[0]->body;
    auto procs = m.membersOfType<ProceduralBlockSymbol>();

    using Set = std::set<std::string_view>;
    auto check = [](const ProceduralBlockSymbol& proc, bool overrideLoopExit) {
        ReachingDefsAnalysis analysis(proc, overrideLoopExit);
        analysis.run(proc.getBody());
        CHECK(!analysis.bad);
        return analysis.getDefs("b");
    };

    auto it = procs.begin();
    auto& maybeFor = *it++;
    auto& yesFor = *it++;
    auto& breakFor = *it++;
    auto& maybeWhile = *it++;
    auto& maybeRepeat = *it++;
    auto& maybeForeach = *it++;

    // With the default (must analysis) behavior the body state is dropped
    // when the body might not run and met into the exit state when it will.
    CHECK(check(maybeFor, false) == Set{"a"});
    CHECK(check(yesFor, false) == Set{"a", "g"});
    CHECK(check(breakFor, false) == Set{"a", "g"});
    CHECK(check(maybeWhile, false) == Set{"a"});
    CHECK(check(maybeRepeat, false) == Set{"a"});
    CHECK(check(maybeForeach, false) == Set{"a"});

    // A may analysis can include the body state.
    CHECK(check(maybeFor, true) == Set{"a", "g"});
    CHECK(check(yesFor, true) == Set{"g"});
    CHECK(check(breakFor, true) == Set{"a", "g", "h"});
    CHECK(check(maybeWhile, true) == Set{"a", "g"});
    CHECK(check(maybeRepeat, true) == Set{"a", "g"});
    CHECK(check(maybeForeach, true) == Set{"a", "g"});
}

TEST_CASE("always_comb task call with delay") {
    auto& code = R"(
module m;
    task t;
        #5;
    endtask

    always_comb begin
        t();
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BlockingDelayInTask);
}

TEST_CASE("DFA handles ambiguous conditional expression") {
    auto& code = R"(
module m(input l);
    int a;
    always_comb begin
        if (l) begin
            automatic int i = 'x ? (a = 1) : 3;
        end
        else begin
            a = 1;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("DFA general randsequence") {
    auto& code = R"(
module m;
    int a;
    int cnt;

    always_comb begin
        randsequence (main)
            main : first second done ;
            first : add("foo") | dec ;
            second : pop | push ;
            done : { $display("done"); return; } ;
            add(string s) : { $display(s); } ;
            dec : { begin : foo $display("dec"); break; end } ;
            pop : repeat($urandom_range( 2, 6 )) push;
            push : if (1) done else pop | rand join (0.5) first second done;
            baz : case (a & 7) 1, 2: push; 3: pop; default done; endcase;
        endsequence

        randsequence( bin_op )
            void bin_op : value operator value // void type is optional
            { $display("%s %b %b", operator, value[1], value[2]); }
            ;
            bit [7:0] value : { return 8'($urandom); } ;
            string operator : add := 5 { return "+" ; }
                            | dec := 2 { return "-" ; }
                            | mult := 1 { return "*" ; }
            ;
            add : { $display("add"); };
            dec : { $display("dec"); };
            mult : { $display("mult"); };
        endsequence

        cnt = 0;
        randsequence( A )
            void A : A1 A2;
            void A1 : { cnt = 1; } B repeat(5) C B
            { $display("c=%d, b1=%d, b2=%d", C, B[1], B[2]); }
            ;
            void A2 : if (a != 0) D(5) else D(20)
            { $display("d1=%d, d2=%d", D[1], D[2]); }
            ;
            int B : C { return C;}
                  | C C { return C[2]; }
                  | C C C { return C[3]; }
            ;
            int C : { cnt = cnt + 1; return cnt; };
            int D (int prm) : { return prm; };
        endsequence
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Randsequence in unrolled for loop with side-effecting index -- GH #1941") {
    // The production body modifies the loop variable via ++i, so unrolling can
    // produce an out-of-bounds constant select, which gives an lvalue path with
    // no static prefix.
    auto& code = R"(
module t;
  int counts[8];
  initial begin
    for (int i = 0; i < 10; ++i) begin
      randsequence(main)
        main: count_1;
        count_1: { ++counts[++i]; };
      endsequence
    end
    $finish;
  end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("DFA unsequenced expression warnings") {
    auto& code = R"(
function void f1(input int a, output int b);
endfunction

function void f2(input int a, b);
endfunction

class C;
    function void foo(output C c); endfunction
    function void bar(C c); endfunction
endclass

module m;
    int i, j;
    C c;
    initial begin
        j = i++ + (i = i - 1);
        j = i++ + (i = 1);
        j[j++] = i; // ok
        j[j++] = j;
        j[(i = 1)] = i;
        j = (j = 1); // ok
        j += (j = 1);

        f1(i, i); // ok
        f1(i++, i);
        f2(i++, (i = 1));

        if ((++i || i == 1) + i) begin end

        c.foo(c);
        c.bar((c = null));
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 10);
    CHECK(diags[0].code == diag::MultiWriteExpr);
    CHECK(diags[1].code == diag::ReadWriteExpr);
    CHECK(diags[2].code == diag::MultiWriteExpr);
    CHECK(diags[3].code == diag::ReadWriteExpr);
    CHECK(diags[4].code == diag::ReadWriteExpr);
    CHECK(diags[5].code == diag::ReadWriteExpr);
    CHECK(diags[6].code == diag::ReadWriteExpr);
    CHECK(diags[7].code == diag::MultiWriteExpr);
    CHECK(diags[8].code == diag::ReadWriteExpr);
    CHECK(diags[9].code == diag::ReadWriteExpr);
}

TEST_CASE("DFA unsequenced expression with class members") {
    auto& code = R"(
class A;
    rand int x;
    A other;
    A next[4];

    function void f();
        int i;
        i = x++ + x;
        i = x++ + this.x;
        i = this.x++ + x;
        i = x++ + other.x; // ok

        // The handle expression is evaluated only once.
        i = other.next[i++].randomize() with { x < 1; this.x > 0; };
    endfunction
endclass
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ReadWriteExpr);
    CHECK(diags[1].code == diag::ReadWriteExpr);
    CHECK(diags[2].code == diag::ReadWriteExpr);
}

TEST_CASE("DFA unsequenced expression corner cases") {
    auto& code = R"(
module m;
    int i, j;
    initial begin
        // ok due to intra-assignment delay
        j[(i = 1)] = #3 i;

        if (++i || i == 1) begin end
        if (++i && i == 1) begin end
        if ((i = 1) ? i : i) begin end
    end

    function automatic void foo;
        logic [4:0] data[2];
        logic [4:0] a;
        logic b,c,d,e,f;
        '{ a, '{ b,c,d,e,f } } = data;
    endfunction
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("DFA unsequenced expression dynamic selects") {
    auto& code = R"(
module m;
    struct { logic a, b; } s[2];
    logic d[];
    int i;

    initial begin
        {d[0], d[1]} = 2;
        i = s[i].a++ + s[i].b++;

        // These should still error.
        {d[0], d[0]} = 2;
        i = s[i].a++ + s[i].a++;
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MultiWriteExpr);
    CHECK(diags[1].code == diag::MultiWriteExpr);
}

TEST_CASE("DFA unsequenced expression streaming with ranges") {
    auto& code = R"(
module m;
    logic [7:0] a[4];
    initial begin
        {>>{a with [2:3]}} = 16'hABCD;
        {>>{a with [0:1], a with [2:3]}} = 32'h0;

        // This should still error.
        {>>{a with [0:1], a with [1:2]}} = 32'h0;
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MultiWriteExpr);
}

TEST_CASE("Fork loop var: basic for loop with join_none") {
    auto& code = R"(
module m;
    task automatic do_something(int x); endtask
    initial begin
        for (int i = 0; i < 4; i++) begin
            fork
                do_something(i);
            join_none
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ForkLoopVar);
}

TEST_CASE("Fork loop var: no warning for fork-join (join_all)") {
    auto& code = R"(
module m;
    task automatic do_something(int x); endtask
    initial begin
        for (int i = 0; i < 4; i++) begin
            fork
                do_something(i);
            join
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Fork loop var using automatic local") {
    auto& code = R"(
module m;
    task automatic do_something(int x); endtask
    initial begin
        for (int i = 0; i < 4; i++) begin
            fork
                automatic int inst = i;
                do_something(inst);
            join_none
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Fork loop var: foreach loop variable") {
    auto& code = R"(
module m;
    task automatic do_something(int x); endtask
    initial begin
        int arr[4];
        foreach (arr[i]) begin
            fork
                do_something(i);
            join_none
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ForkLoopVar);
}

TEST_CASE("Fork loop var: nested loops, only outer loop var referenced") {
    auto& code = R"(
module m;
    task automatic do_something(int x, int y); endtask
    initial begin
        for (int i = 0; i < 4; i++) begin
            for (int j = 0; j < 4; j++) begin
                fork
                    do_something(i, j);
                join_none
            end
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ForkLoopVar);
    CHECK(diags[1].code == diag::ForkLoopVar);
}

TEST_CASE("Loop var double step: prefix increment in step and body") {
    auto& code = R"(
module m;
    initial begin
        for (int i = 0; i < 10; i++) begin
            i++;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LoopVarModify);
}

TEST_CASE("Loop var double step: compound add assignment in body") {
    auto& code = R"(
module m;
    initial begin
        for (int i = 0; i < 10; i++) begin
            i += 2;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LoopVarModify);
}

TEST_CASE("Loop var double step: no warning when only body modifies") {
    auto& code = R"(
module m;
    initial begin
        // No step expression that increments i; only body does it.
        for (int i = 0; i < 10; ) begin
            i++;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Loop cond not modified: variable updated in body") {
    auto& code = R"(
module m;
    int limit;
    initial begin
        limit = 10;
        for (int i = 0; i < limit; ) begin
            i++;
            limit--;
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Loop cond not modified: all condition variables unmodified") {
    auto& code = R"(
module m;
    int lo, hi;
    initial begin
        lo = 0;
        hi = 10;
        for (int i = lo; i < hi; ) begin
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LoopCondNotModified);
}

TEST_CASE("Loop cond not modified: nested loop regress") {
    auto& code = R"(
class C;
    function void f();
        logic [7:0][3:0] a;

        for (int i = 0; i < 8; i++) begin
            for (int unsigned j = 0; j < a[i]; j++) begin
            end
        end
    endfunction
endclass

module m;
    initial begin
        for (int i = 0; i < 10; i = i + 1) begin
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Nested loop: double-step detected in nested loop body") {
    auto& code = R"(
module m;
    initial begin
        for (int i = 0; i < 4; i++) begin
            for (int j = 0; j < 4; j++) begin
                i++;
            end
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LoopVarModify);
}

TEST_CASE("Fork loop var: loop nested inside fork body does not warn") {
    auto& code = R"(
module m;
    task automatic do_something(int x); endtask
    initial begin
        for (int i = 0; i < 4; i++) begin
            fork
                for (int j = 0; j < 4; j++) begin
                    do_something(j);
                end
            join_none
        end
    end
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Const eval step limit in loop condition doesn't crash -- GH #1889") {
    auto& code = R"(
module t;
  function int unsigned foo(input int unsigned n);
    foo = 1;
    while (n != 0) begin
      n = n + 1;
    end
  endfunction

  initial begin
    while (foo(1) != 1) begin end
  end
endmodule
)";

    CompilationOptions options;
    options.maxConstexprSteps = 10;

    Compilation compilation(options);
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Lvalue assignment pattern with multiple element conversions") {
    auto& code = R"(
module m;
    typedef enum { A, B } e_t;
    function automatic void foo;
        logic [4:0] data[2];
        e_t [4:0] a;
        logic b, c, d, e, f;
        '{ a, '{ b, c, d, e, f } } = data;
    endfunction
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Analysis of nested class that extends a specialization of its enclosing class") {
    // All class specializations need to be created during elaboration;
    // analysis runs with a frozen compilation and can't create more.
    auto& code = R"(
package p;
    class Base #(type T = int);
        T t;
        class Config extends Base #(real);
            class Inner extends Base #(byte); endclass
        endclass
    endclass
endpackage

class Base2 #(type T = int);
    class Config extends Base2 #(real); endclass
endclass

module m;
endmodule
)";

    Compilation compilation;
    AnalysisManager analysisManager;

    auto diags = analyze(code, compilation, analysisManager);
    CHECK_DIAGS_EMPTY;
}
