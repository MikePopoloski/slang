// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/statements/ConditionalStatements.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/Type.h"

TEST_CASE("For loop statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int j, k;
    initial begin
        for (var logic f = 1, g = 0, int i = 3; i != 4; i++) begin
        end

        for (j = 2, k = 3; j != 4; j++) begin
        end
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Foreach loop statements") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    bit [3:0][2:1] asdf [5:1][4][1];
endclass

module m;
    C c;
    initial begin
        foreach (c.asdf[i,j,,k]) begin
            if (c.asdf[i][j][0] != 0) begin
                string s;
                s = string'(c.asdf[i][j][0][k]);
                foreach (c.asdf[a]) begin
                    automatic string t = {s, string'(c.asdf[a][i][j][0])};
                    t = {t, "asdf"};
                end
            end
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Foreach loop iterator regression #410") {
    auto tree = SyntaxTree::fromText(R"(
module m #(
    int  N,
    int	 VEC[N]
)();
    always_comb begin
        foreach(VEC[i]) begin
            automatic int v = VEC[i];

            $display(i);
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Foreach loop errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real foo;
    bit [3:0][2:1] asdf;
    int bar [3][][4];

    initial begin
        foreach (foo[i]) begin end
        foreach (asdf[i,j,]) begin end
        foreach (asdf[i,asdf]) begin end
        foreach (blah[]) begin end
        foreach (bar[, b, c]) begin end
    end

    localparam int asdfasdf[3] = '{1};
    function automatic func;
        foreach (asdfasdf[a]) begin end
    endfunction

    localparam logic f = func();

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::NotAnArray);
    CHECK(diags[1].code == diag::TooManyForeachVars);
    CHECK(diags[2].code == diag::LoopVarShadowsArray);
    CHECK(diags[3].code == diag::UndeclaredIdentifier);
    CHECK(diags[4].code == diag::ForeachDynamicDimAfterSkipped);
    CHECK(diags[5].code == diag::WrongNumberAssignmentPatterns);
}

TEST_CASE("Disable statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin : foo
    end

    task t; endtask

    initial begin : bar
        baz: for (int i = 0; i < 10; i++) begin
            if (i == 4)
                disable m.bar.baz;
            else if (i == 5)
                disable foo;
            else if (i == 6)
                disable bar;
            else if (i == 7)
                disable t;
        end
    end

    int asdf;
    function f; endfunction

    initial begin
        disable asdf;
        disable f;
    end

    function int func;
        disable m.bar.baz;
        return 1;
    endfunction

    localparam int ip = func();

    function int func2;
        automatic int i = 0;
        begin : baz
            for (int j = 0; j < 10; j++) begin : boz
                if (j == 3)
                    disable bar; // illegal in constexpr, target not executing
            end
        end
    endfunction

    localparam int ip2 = func2();

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::InvalidDisableTarget);
    CHECK(diags[1].code == diag::InvalidDisableTarget);
    CHECK(diags[2].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[3].code == diag::ConstEvalDisableTarget);
}

TEST_CASE("Delay statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int i;
    logic foo [3];

    initial begin
        #3 i++;
        #(2.1 + real'(i)) i++;

        // Invalid
        #foo i++;
    end

    wire #1step j = 1;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DelayNotNumeric);
}

TEST_CASE("Event control statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int i;
    real r;
    struct packed { logic l; } blah;
    logic foo [3];

    always @i;
    always @(i);
    always @((i / 2) or blah, r, (posedge blah or negedge i[0]), edge i[0]);

    always @*;
    always @ *;
    always @(*);
    always @ ( * );

    // warning about constant expr
    localparam int param = 4;
    always @(3);
    always @(posedge 1'(param + 2 / 3));

    // following are invalid
    always @;
    always @(foo or posedge r);
    always @(i iff foo);

    function bar(output o); endfunction
    logic o;
    always @(bar(o));

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::EventExpressionConstant);
    CHECK(diags[1].code == diag::EventExpressionConstant);
    CHECK(diags[2].code == diag::ExpectedIdentifier);
    CHECK(diags[3].code == diag::InvalidEventExpression);
    CHECK(diags[4].code == diag::ExprMustBeIntegral);
    CHECK(diags[5].code == diag::NotBooleanConvertible);
    CHECK(diags[6].code == diag::EventExpressionFuncArg);
}

TEST_CASE("Conditional event control") {
    auto tree = SyntaxTree::fromText(R"(
module latch (output logic [31:0] y, input [31:0] a, input enable);
    always @(a iff enable == 1)
        y <= a;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Case statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    logic foo;
    int bar;
    string blah;
    struct { logic l; } sp;
    int unpacked [3];

    always begin : block
        case (9'(foo))
            3'd7 + 3'd7: ;
            default;
            9'd9, 9'd8: ;
        endcase
    end

    always begin
        case (sp)
            default:;
        endcase // aggregates not allowed

        case (1)
            sp: ;   // aggregates not allowed
        endcase

        case (null)
            null: ;
            1'd1: ; // not comparable
        endcase

        case (null)
            null: ;
            default;
        endcase

        case ("asdf")
            "asdf": ;
            {"a", "sd"}: ;
            blah: ;
            8'd0: ; // not comparable
        endcase

        casex (foo)
            1'b0: ;
            1'd1: ;
            default;
        endcase

        casez (3.2)
            default;
        endcase // not integral

        casez (3'b1x1)
            3.2:; // not integral
        endcase

        casex (foo) inside  // inside not allowed with casex
            1'b1, 1'bx: ;
            default;
        endcase

        case (bar) inside
            1, 2, 3: ;
            unpacked: ;
            default;
        endcase
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& cs = compilation.getRoot()
                   .topInstances[0]
                   ->body.membersOfType<ProceduralBlockSymbol>()
                   .begin()
                   ->getBody()
                   .as<BlockStatement>()
                   .body.as<CaseStatement>();

    CHECK(cs.expr.type->toString() == "logic[8:0]");

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::BadSetMembershipType);
    CHECK(diags[1].code == diag::BadSetMembershipType);
    CHECK(diags[2].code == diag::NoCommonComparisonType);
    CHECK(diags[3].code == diag::NoCommonComparisonType);
    CHECK(diags[4].code == diag::BadSetMembershipType);
    CHECK(diags[5].code == diag::BadSetMembershipType);
    CHECK(diags[6].code == diag::CaseInsideKeyword);
}

TEST_CASE("Assertion statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    logic foo [3];

    initial begin
        assert (i > 0) i++; else i--;
        assume #0 (i < 0) else bar();
        assume #0 (i < 0);
        cover final (i != 0) bar();

        assert (foo);                           // not boolean
        cover (i != 0) else $fatal(1, "SDF");   // fail stmt not allowed
    end

    function void bar(); endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NotBooleanConvertible);
    CHECK(diags[1].code == diag::CoverStmtNoFail);
}

TEST_CASE("Assertion at compile time") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    function int foo(int x);
        assert (x > 0) else x = 42;
        assert (x < 99);
        return x;
    endfunction

    localparam int i = foo(0);
    localparam int j = foo(100);

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& i = compilation.getRoot().lookupName<ParameterSymbol>("m.i");
    CHECK(i.getValue().integer() == 42);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalAssertionFailed);
}

TEST_CASE("Deferred assertion error cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function void f1; endfunction
    function void f2(int i, output int o); endfunction
    function automatic void f3(int i, ref r); endfunction
    function int error_code(); return (0); endfunction

    int i;
    string s;
    initial begin
        automatic logic r;
        assume #0 (i < 0) i++; else f1();
        assert #0 (i < 0) void'($bits(i));
        assert #0 (i < 0) f2(i, i);
        assert #0 (i < 0) f3(i, r);
        assert #0 (i < 0) $swrite(s, "%d", i);
        assert #0 (i < 0) error_code();
        assert #0 (i < 0) void'(error_code());
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::InvalidDeferredAssertAction);
    CHECK(diags[1].code == diag::DeferredAssertNonVoid);
    CHECK(diags[2].code == diag::DeferredAssertOutArg);
    CHECK(diags[3].code == diag::DeferredAssertAutoRefArg);
    CHECK(diags[4].code == diag::DeferredAssertOutArg);
    CHECK(diags[5].code == diag::UnusedResult);
}

TEST_CASE("Deferred assertion ref arg to static unpacked struct member") {
    auto tree = SyntaxTree::fromText(R"(
module Test;
    typedef struct {
        int a;
        int b;
    } pair_t;

    pair_t p;

    function automatic void report_ref(ref int val);
        $display("REF: %0d", val);
    endfunction

    initial begin
        p.b = 20;
        assert #0 (0) else report_ref(p.b);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Break statement check -- regression") {
    auto tree = SyntaxTree::fromText(R"(
module foo;
    always_comb
        for(int p = 0; p < 4; p++) begin
            automatic int bar;
            break;
        end

    always_comb
        for(int p = 0; p < 4; p++) begin
            begin
                automatic int bar;
                break;
            end
        end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Loop statement errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo[3];
    initial begin
        repeat (foo) begin end
        repeat (-1) begin end
        while (foo) begin end
        do begin end while (foo);
        forever begin return; end
        continue;
        break;

        while (1) begin
            while (1) begin
                break;
            end
            break;
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::RepeatNotNumeric);
    CHECK(diags[1].code == diag::NotBooleanConvertible);
    CHECK(diags[2].code == diag::NotBooleanConvertible);
    CHECK(diags[3].code == diag::ReturnNotInSubroutine);
    CHECK(diags[4].code == diag::StatementNotInLoop);
    CHECK(diags[5].code == diag::StatementNotInLoop);
}

TEST_CASE("Loop statement constexpr errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int foo;
    function int func1();
        repeat (-1) begin
        end
        return 1;
    endfunction

    function int func2();
        repeat (foo) begin
        end
        return 1;
    endfunction

    function int func3();
        while (foo > 0) begin
        end
        return 1;
    endfunction

    function int func4();
        do begin end while (foo > 0);
        return 1;
    endfunction

    localparam int p1 = func1();
    localparam int p2 = func2();
    localparam int p3 = func3();
    localparam int p4 = func4();

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[1].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[2].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
}

TEST_CASE("Local statement parameter") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    always begin: asdf
        localparam i = 1;
        parameter j = 2;
        static logic [i+3:j] foo = '1;
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& foo = compilation.getRoot().lookupName<VariableSymbol>("m.asdf.foo");
    CHECK(foo.getType().getFixedRange() == ConstantRange{4, 2});
}

TEST_CASE("If statement -- unevaluated branches -- valid") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    localparam int n = -1;
    localparam logic[1:0] foo = '0;

    int j;
    initial begin
        if (n >= 0) begin
            j = foo[n];
        end else begin
            j = 1;
        end
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("If statement -- unevaluated branches -- invalid") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int n = -1;
    localparam logic[1:0] foo = '0;

    int j;
    int baz[];
    initial begin
        if (n >= 0) begin
            j = foo[n];
        end else begin
            j = foo[n];
        end

        if (baz) begin end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::IndexOOB);
    CHECK(diags[1].code == diag::NotBooleanConvertible);
}

TEST_CASE("Case statement -- unevaluated items -- valid") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int n = 4, parameter type T = logic[3:0]);
    logic [n:1] v;
    T t;
    logic r;

    function automatic logic f(logic [n:1] q);
        case (n)
            4: return q[4] ^ q[3];
            5: return q[5] ^ q[3];
            default: return q[8] ^ q[6];
        endcase
    endfunction

    always_comb begin
        r = f(v);

        case (n)
            1, 2, 3: r = v[7];
            4, 5: r = v[n];
            default: r = v[8];
        endcase

        casez (n)
            32'b???1: r = v[5];
            default: r = v[4];
        endcase

        case (n) inside
            [5:6]: r = v[5];
            default: r = v[4];
        endcase

        case (n > 4)
            1'b1: begin
                automatic logic [3:0] u;
                u = v[5:2];
                r = u[0];
            end
            default: ;
        endcase

        case (type(T))
            type(logic[7:0]): r = t[7];
            type(logic[3:0]): r = t[3];
            default: ;
        endcase
    end
endmodule

module top;
    m m4();
    m #(5, logic[7:0]) m5();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Case statement -- unevaluated items -- invalid") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int n = 4;

    logic [3:0] v;
    logic r;
    int k;
    initial begin
        // The selected item is checked as usual.
        case (n)
            4: r = v[4];
            default: r = v[5];
        endcase

        // A non-constant item in front of the matching one
        // means that we don't know which item is selected.
        case (n)
            k: r = v[6];
            4: r = |v[5:4];
            default: ;
        endcase

        // A non-constant item after the matching one doesn't matter.
        case (n)
            4: r = v[3];
            k: r = v[7];
            default: ;
        endcase

        case (k)
            4: r = v[8];
            default: r = v[0];
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::IndexOOB);
    CHECK(diags[1].code == diag::IndexOOB);
    CHECK(diags[2].code == diag::RangeOOB);
    CHECK(diags[3].code == diag::IndexOOB);
}

TEST_CASE("Case statement -- unevaluated items -- no match, unique / priority") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int n = 4;

    logic [3:0] v;
    logic r;
    initial begin
        // Nothing matches and there's no default, so every item is unevaluated.
        case (n)
            5: r = v[5];
            6: r = v[6];
        endcase

        // unique / priority don't change which item is selected.
        unique case (n)
            4: r = v[3];
            5: r = v[5];
        endcase

        priority case (n)
            4, 5: r = v[3];
            default: r = v[7];
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Only lint warnings about the defaults; no out-of-bounds selects.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::CaseDefault);
    CHECK(diags[1].code == diag::CaseRedundantDefault);
}

TEST_CASE("Nonblocking assignment statement") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int j;
    bit g;
    initial begin
        j <= 2;
        g = j <= 2;
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Intra-assignment timing controls") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int j;
    int g;
    initial begin
        j <= #2 2;
        g = @(posedge j[0]) 3;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Intra-assignment timing control with assignment pattern") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct packed {
        logic one;
        logic two;
        logic three;
        logic four;
    } protocol_t;

    parameter TP = 1;
    logic clk_i;
    logic reset_ni;
    protocol_t proto_i, proto_o;

    always_ff @(posedge clk_i or negedge reset_ni) begin
        if (!reset_ni)
            proto_o <= #TP '{ default: '0, one: 1'b1 };
        else
            proto_o <= #TP proto_i;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Intra-assignment timing control errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int j;
    int g;
    initial begin
        j <= (#2 2);
        g = 1 + #2 2;
    end

    localparam int i = foo();
    function int foo;
        int j;
        j = #2 2;
        return j;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::TimingControlNotAllowed);
    CHECK(diags[1].code == diag::TimingControlNotAllowed);
    CHECK(diags[2].code == diag::ConstEvalTimedStmtNotConst);
    CHECK(diags[3].code == diag::TimingInFuncNotAllowed);
}

TEST_CASE("Intra-assignment timing controls not allowed on compound assignments") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    event e;
    initial begin
        i += #1 1;
        i -= @(e) 1;
        i <<= repeat (2) @(e) 1;
        i = #1 1;
        i <= @(e) 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::TimingControlNotAllowed);
    CHECK(diags[1].code == diag::TimingControlNotAllowed);
    CHECK(diags[2].code == diag::TimingControlNotAllowed);
}

TEST_CASE("Statement labels") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int j;
    initial begin
        label1: j <= 2;
    end

    always label2: begin
    end

    initial begin
        label3: for (int i = 0; i < 3; i++) begin end
    end

    initial begin : name label5: begin end end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    CHECK(m.lookupName("label1"));
    CHECK(m.lookupName("label2"));
    CHECK(m.lookupName("label3"));
    CHECK(m.lookupName("name"));
    CHECK(m.lookupName<StatementBlockSymbol>("name").lookupName("label5"));
}

TEST_CASE("Statement block with label and name") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial label1: begin : label2
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LabelAndName);
}

TEST_CASE("Parallel blocks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial fork
        static int i = 4;
        i += 2;
    join

    int j = 0;
    initial begin
        begin end
        fork : bar
            j = 1;
            j = 2;
        join_any
        fork : foo
        join_none
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnnecessaryBlock);
}

TEST_CASE("Parallel blocks -- invalid in constexpr") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function int foo;
        automatic int i = 0;
        fork : asdf
            i += 2;
        join_none
        return i;
    endfunction

    localparam int bar = foo();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalParallelBlockNotConst);
}

TEST_CASE("Statement blocks -- decl after statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        i++;
        int i;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DeclarationsAtStart);
}

TEST_CASE("Void-casted function call statement") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function foo;
    endfunction

    initial begin
        void'(foo());
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Void-casted function call statement -- diags") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function int foo;
    endfunction

    function void bar;
    endfunction

    int i = 4;
    initial begin
        void'(1 + 2);
        i = void'(3);
        void'(bar());
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::VoidCastFuncCall);
    CHECK(diags[1].code == diag::VoidNotAllowed);
    CHECK(diags[2].code == diag::BadCastType);
    CHECK(diags[3].code == diag::PointlessVoidCast);
}

TEST_CASE("Function call -- ignored return") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function int foo;
        return 0;
    endfunction

    initial begin
        foo();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedResult);
}

TEST_CASE("Else statement with implicit for loop block") {
    auto tree = SyntaxTree::fromText(R"(
interface Iface;
    logic foo;
endinterface

module m(Iface i);
    always begin
        if (i.foo) begin
        end
        else begin
            for (int i = 0; i < 10; i++) begin
            end
        end

        for (int i = 0; i < 5; i++) begin
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Disable / wait fork statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        disable fork;
        wait fork;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Wait statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a, b;
    int foo[3];
    initial begin
        wait (1) begin : asdf
            automatic int i = 1;
            i++;
        end
        wait (foo) a += b;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NotBooleanConvertible);
}

TEST_CASE("Lifetimes of nested statement blocks") {
    auto tree = SyntaxTree::fromText(R"(
module automatic m;
    function automatic int func1;
        int i = 4;
        for (int j = 0; j < 10; j++) begin
            int k = j + i;
            i = j + k;
        end
        return i;
    endfunction

    function int func2;
        int i = 4;
        for (int j = 0; j < 10; j++) begin
            int k = j + i;
            i = j + k;
        end
        return i;
    endfunction

    localparam int p1 = func1();
    localparam int p2 = func2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("System functions that can also be tasks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        automatic int i = $system("sdf");
        $system("blah");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Event triggering statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    event e;
    event arr[3];
    initial begin
        -> e;
        ->> #3 e;
        -> arr[1];
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("wait_order statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    event a, b, c;
    initial begin
        wait_order(a, b, c);
        wait_order(a, b, c) else $display("foo!");
        wait_order(a, b, c) $display("bar!");
        wait_order(a, b, c) $display("bar!"); else $display("foo!");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Repeat event controls") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk;
    int a;
    int foo[3];
    initial begin
        a = repeat (3) @(clk) a + 1;
        a = repeat (3) ;
        a = repeat (foo) @(clk) a + 1;
        a = repeat (3) #4 a + 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::RepeatControlNotEvent);
    CHECK(diags[1].code == diag::ExpectedExpression);
    CHECK(diags[2].code == diag::RepeatNotNumeric);
    CHECK(diags[3].code == diag::RepeatControlNotEvent);
}

TEST_CASE("Procedural assign / deassign statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a;
    wire b;
    int c;
    initial begin
        assign a = 5;
        deassign a;
        force b = 1;
        release b;
        force c = 4;
        release c;
    end

    assign c = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Procedural assign / deassign errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    logic l[3];
    wire [2:0] w;

    wire struct packed { logic a; logic b; } st;

    nettype int nt;
    nt x;

    initial begin
        automatic int q;
        assign l[0] = 1;
        deassign {i, l[0]};
        force {w[1], i[1]} = 1;
        release i[1];
        force {w[1], x[0]} = 1;
        force x = 1;
        release x;
        assign q = 1;
        force st.a = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::BadProceduralAssign);
    CHECK(diags[1].code == diag::BadProceduralAssign);
    CHECK(diags[2].code == diag::BadProceduralForce);
    CHECK(diags[3].code == diag::BadProceduralForce);
    CHECK(diags[4].code == diag::UserDefPartialDriver);
    CHECK(diags[5].code == diag::AutoFromNonProcedural);
}

TEST_CASE("Force of a variable select keeps its statement") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [7:0] v;
    initial begin
        force v[3] = 1'b1;
        release v[3];
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& block = compilation.getRoot()
                      .topInstances[0]
                      ->body.membersOfType<ProceduralBlockSymbol>()
                      .begin()
                      ->getBody()
                      .as<BlockStatement>();
    auto& list = block.body.as<StatementList>();
    REQUIRE(list.list.size() == 2);
    CHECK(list.list[0]->kind == StatementKind::ProceduralAssign);
    CHECK(list.list[1]->kind == StatementKind::ProceduralDeassign);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::BadProceduralForce);
    CHECK(diags[1].code == diag::BadProceduralForce);
}

TEST_CASE("Unexpected port decls") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        input i;
    end

    function void bar;
        begin
            input k;
        end
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UnexpectedPortDecl);
    CHECK(diags[1].code == diag::UnexpectedPortDecl);
}

TEST_CASE("fork-join return") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    task wait_20;
        fork
            # 20;
            return; // Illegal: cannot return; task lives in another process
        join_none
    endtask
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ReturnInParallel);
}

TEST_CASE("Statement restrictions inside functions") {
    auto tree = SyntaxTree::fromText(R"(
event a, b, c;
task t; endtask
function f;
    int i;
    i = #1 3;
    @(posedge i) i = 1;
    fork
        static int j = i;
        i++;
    join_any
    wait (i != 0) i = 1;
    wait_order(a, b, c);
    t();
endfunction

function g;
    int i;
    begin
        static int j = i;
        t();
    end
    fork
        begin
            int q;
    	    t();    // this is ok inside a fork-join_none
        end
        fork
            static int z = i;
            z++;
            t();
        join_any
        t();
    join_none
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[1].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[2].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[3].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[4].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[5].code == diag::TaskFromFunction);
    CHECK(diags[6].code == diag::TaskFromFunction);
}

TEST_CASE("Statement restrictions inside final blocks") {
    auto tree = SyntaxTree::fromText(R"(
task t; endtask
module m;
    final begin
        int i;
        i = #1 3;
        @(posedge i) i = 1;
        fork join_any
        t();
        wait fork;
        expect(i == 0);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[1].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[2].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[3].code == diag::TaskFromFinal);
    CHECK(diags[4].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[5].code == diag::TimingInFuncNotAllowed);
}

TEST_CASE("Non-blocking event control reference to auto") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        automatic int i;
        int j;
        j <= #i 1;
        j <= @(i) 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AutoFromNonBlockingTiming);
}

TEST_CASE("Expression-scoped iterators in contexts that disallow automatic variables") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int arr[3] = '{1, 2, 3};
    int j, k;
    wire integer w1 = arr.sum() with (item * 2);
    wire integer w2;
    assign w2 = arr.sum(x) with (x * 2);
    int s = arr.sum() with (item);

    initial begin
        j <= #(arr.sum() with (item)) 1;
        foreach (arr[i]) k <= @(i) 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Only the foreach loop variable reference should be an error.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AutoFromNonBlockingTiming);
}

TEST_CASE("Clocking block as event control") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire clk;
    clocking cb @clk;
        input clk;
    endclocking

    int i;
    initial begin
        @cb i++;
        @(cb) i++;
        @(cb or posedge cb) i++;
        @(cb iff i > 0) i++;
        @(cb.clk) i++;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ClockingBlockEventEdge);
}

TEST_CASE("Cycle delay errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    real r;
    initial begin
        ##r i = 1;
        ##1 i = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ExprMustBeIntegral);
    CHECK(diags[1].code == diag::NoDefaultClocking);
}

TEST_CASE("Cycle delay in interface") {
    auto tree = SyntaxTree::fromText(R"(
interface intf(
    input clk
);

    default clocking cb @(posedge clk);
    endclocking

    task zeroDelay();
        ##0;
    endtask

endinterface
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Synchronous drives") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    wire clk;
    default clocking cb @clk;
        output i;
        input a = i;
    endclocking

    initial begin
        cb.i <= 1;
        cb.a <= 2;
        cb.i = 3;

        cb.i <= #3 1;   // bad
        cb.i[1] <= ##3 1'b1;  // ok

        i <= ##3 1; // bad
        {cb.i, cb.i[1]} <= 3; // bad
    end

    int j;
    assign j = 1;

    clocking cb2 @clk;
        output j;
    endclocking

    assign cb2.j = 3;

    int k = cb.i;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::WriteToInputClockVar);
    CHECK(diags[1].code == diag::ClockVarSyncDrive);
    CHECK(diags[2].code == diag::ClockVarBadTiming);
    CHECK(diags[3].code == diag::CycleDelayNonClock);
    CHECK(diags[4].code == diag::ClockVarAssignConcat);
    CHECK(diags[5].code == diag::ClockVarSyncDrive);
    CHECK(diags[6].code == diag::ClockVarOutputRead);
}

TEST_CASE("Invalid case statement regress GH #422") {
    auto tree = SyntaxTree::fromText(R"(
initial casez       matches
       a
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check no assertion.
    compilation.getAllDiagnostics();
}

TEST_CASE("randcase statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo[];
    initial begin
        byte a, b, x;
        randcase
            a + b : x = 1;
            a - b : x = 2;
            a ^ ~b : x = 3;
            12'h800 : x = 4;
            foo : x = 5;
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ExprMustBeIntegral);
}

TEST_CASE("randsequence statements") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a;
    int cnt;

    initial begin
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
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("randsequence case items with multiple expressions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    initial begin
        randsequence (main)
            main : case (x) 1, 2: a; 3, 4: b; 5: c; default: a; endcase;
            a : { };
            b : { };
            c : { };
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    const RandSequenceStatement::Production* mainProd = nullptr;
    compilation.getRoot().visit(makeVisitor([&](auto&, const RandSequenceStatement& stmt) {
        for (auto& prod : stmt.productions) {
            if (prod.symbol->name == "main")
                mainProd = &prod;
        }
    }));
    REQUIRE(mainProd);

    auto rules = mainProd->rules;
    REQUIRE(rules.size() == 1);
    REQUIRE(rules[0].prods.size() == 1);

    auto& caseProd = rules[0].prods[0]->as<RandSequenceStatement::CaseProd>();
    REQUIRE(caseProd.items.size() == 3);
    CHECK(caseProd.items[0].expressions.size() == 2);
    CHECK(caseProd.items[0].item.target->name == "a");
    CHECK(caseProd.items[1].expressions.size() == 2);
    CHECK(caseProd.items[1].item.target->name == "b");
    CHECK(caseProd.items[2].expressions.size() == 1);
    CHECK(caseProd.items[2].item.target->name == "c");
}

TEST_CASE("randsequence errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int baz[];
    initial begin
        randsequence (main)
            main : first foo | rand join (baz) first first;
            first : if (baz) main := baz { $display("SDF"); } | repeat (baz) main;
            int bar(string first) : first;
            boz : bar bar("asdf") { $display(bar[0]); };
        endsequence

        randsequence()
            foo (string s) : { $display(s); };
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::RandJoinNotNumeric);
    CHECK(diags[2].code == diag::NotBooleanConvertible);
    CHECK(diags[3].code == diag::ExprMustBeIntegral);
    CHECK(diags[4].code == diag::ExprMustBeIntegral);
    CHECK(diags[5].code == diag::NotAProduction);
    CHECK(diags[6].code == diag::TooFewArguments);
    CHECK(diags[7].code == diag::IndexOOB);
    CHECK(diags[8].code == diag::TooFewArguments);
}

TEST_CASE("randsequence production value variables can be assigned") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int res;
    initial begin
        randsequence()
            A : B C C { B = 3; C[2] += 1; res = B + C[1] + C[2]; };
            int B : { return 1; };
            int C : { return 2; };
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("randsequence production value variables are in source order") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin : blk
        randsequence()
            A : H B G C F D E B I { };
            int B : { return 1; };
            int C : { return 1; };
            int D : { return 1; };
            int E : { return 1; };
            int F : { return 1; };
            int G : { return 1; };
            int H : { return 1; };
            int I : { return 1; };
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    std::string names;
    compilation.getRoot().visit(makeVisitor([&](auto&, const VariableSymbol& var) {
        if (var.flags.has(VariableFlags::CompilerGenerated))
            names += var.name;
    }));
    CHECK(names == "HBGCFDEI");
}

TEST_CASE("randsequence weight code blocks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    initial begin
        randsequence (A)
            A : B C := 1 { x++; };
            B : { x += 10; };
            C : { x += 100; };
        endsequence

        randsequence (A)
            A : rand join := 1 {};
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RandJoinNotEnough);
}

TEST_CASE("randsequence sized and based integer weights") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    initial begin
        randsequence ()
            A : B := 3'd2 | C := 'h3 { x = 1; } | D := 4'b0101 | E := 5;
            B : { };
            C : { };
            D : { };
            E : { };
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("foreach loop non-standard syntax") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    int array[8][8];
    initial begin
        foreach (array[i]) begin
            foreach (array[i][j]) begin
                array[i][j] = i * j;
            end
        end
    end
endmodule

class A;
    int subhash[string];
endclass
class C;
    A hash[string];
    task t(string index);
        foreach (hash[index].subhash[i]) begin
        end
    endtask
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NonstandardForeach);
}

TEST_CASE("foreach loop with function call as array name") {
    auto tree = SyntaxTree::fromText(R"(
module top;
  typedef struct packed {
    bit [5:0] c;
    bit [0:0] b;
    bit [1:0] p;
  } ps;

  class c1;
    ps da1[$];
  endclass

  class c2;
    static local c2 m_self;
    c1 da2[$];
    static function c2 self();
      return m_self;
    endfunction: self
  endclass

  task t;
    ps da3[$];
    foreach(c2::self().da2[t_id]) begin
      da3 = {da3, c2::self().da2[t_id].da1};
    end
  endtask

  typedef int Arr[4];
  function automatic Arr get_arr(); endfunction
  initial begin
    foreach (get_arr()[i]) begin end
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ForeachCallExpr);
    CHECK(diags[1].code == diag::ForeachCallExpr);
}

TEST_CASE("foreach loop intermediate bracket followed by invocation") {
    // Covers the OpenParenthesis branch in parseForeachArrayExpression's OpenBracket
    // handler. Non-name foreach expressions emit ForeachCallExpr at parse time.
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        foreach(f()[0]()[i]) begin
        end
    end
endmodule
)");

    auto& diags = tree->diagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ForeachCallExpr);
}

TEST_CASE("for loop expression error checking") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    initial begin
        for (i; ; i) begin end
        for (int j; j < 10; j++) begin end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::InvalidForInitializer);
    CHECK(diags[1].code == diag::InvalidForStepExpression);
    CHECK(diags[2].code == diag::InitializerRequired);
}

TEST_CASE("for loop initializers mixing declarations and assignments") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x, z;
    initial for (x = 0, int y = 0, z = 1; x < 3; x++) begin end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MixedForInitializer);
}

TEST_CASE("Additional statement block items") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    initial begin
        let a(x) = 1 + x;
        nettype int nt;
        i = a(3);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("foreach shadowed variable regression") {
    auto tree = SyntaxTree::fromText(R"(
class C #(parameter type foo_t);
    foo_t arr[];

    function void baz;
        foreach (arr[i]) begin
            for (int i = 0; i < 10; i++) begin
                if (i == 4)
                    break;
            end
        end
    endfunction
endclass

module m;
    C #(int) c;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Empty body warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit done = 0;
    int arr[];
    initial begin
        if (1);
        if (1); else;

        for (int i = 0; i < 10; i++); begin end

        repeat (1);
        forever;

        while (done == 0);
        begin
            done = 1;
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::UnnecessaryBlock});
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::EmptyBody);
    CHECK(diags[1].code == diag::EmptyBody);
    CHECK(diags[2].code == diag::EmptyBody);
    CHECK(diags[3].code == diag::EmptyBody);
    CHECK(diags[4].code == diag::EmptyBody);
    CHECK(diags[5].code == diag::EmptyBody);
}

TEST_CASE("Misleading indentation warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit x;
    int y;
    initial begin
        // if: warn when next stmt is at same column as body
        if (x)
            y = 1;
            y = 2;

        // if+else: warn when next stmt is at same column as else body
        if (x)
            y = 1;
        else
            y = 2;
            y = 3;

        // while: warn
        while (x)
            y = 1;
            y = 2;

        // for: warn
        for (int i = 0; i < 10; i++)
            y = i;
            y = 0;

        // No warning: next statement at different column
        if (x)
            y = 1;
         y = 2;

        // No warning: body uses begin/end
        if (x) begin
            y = 1;
        end
        y = 2;

        // Warn: body and next stmt on same line (but body is on a new line from keyword)
        if (x)
            y = 1; y = 2;

        // No warning: body and next stmt are on the same line as keyword
        if (x) y = 1; y = 2;

        // Warn with block comment + whitespace
        if (x)
            y = 1; /* foo
        */  y = 2;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::MisleadingIndentation);
    CHECK(diags[1].code == diag::MisleadingIndentation);
    CHECK(diags[2].code == diag::MisleadingIndentation);
    CHECK(diags[3].code == diag::MisleadingIndentation);
    CHECK(diags[4].code == diag::MisleadingIndentation);
    CHECK(diags[5].code == diag::MisleadingIndentation);
}

TEST_CASE("Misleading indentation -- foreach and forever") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    int arr[] = {};
    initial begin
        foreach (arr[i])
            x = 1;
            x = 2;

        forever
            x = 1; x = 2;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MisleadingIndentation);
    CHECK(diags[1].code == diag::MisleadingIndentation);
}

TEST_CASE("Conditional statement / expression pattern matching") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int foo = 2;
    int unsigned e, j;
    initial begin
        if (e matches foo &&& j > 0 &&& e matches .* &&& e matches .baz &&& baz > 2) begin
            j = baz;
        end
        else begin
            // Can't reference pattern var here.
            j = baz;
        end
    end

    typedef union tagged {
        struct {
            bit [4:0] reg1, reg2, regd;
        } Add;
        union tagged {
            bit [9:0] JmpU;
            struct {
                bit [1:0] cc;
                bit [9:0] addr;
            } JmpC;
        } Jmp;
    } Instr;

    Instr instr;
    initial begin
        if (instr matches (tagged Jmp (tagged JmpC '{cc:.c,addr:.a}))) begin
            j = 10'(c) + a;
        end

        if (instr matches (tagged Jmp .j) &&&
            j matches (tagged JmpC '{cc:.c,addr:.a})) begin
            e = 10'(c) + a;
        end
    end

    initial begin
        e = instr matches tagged Jmp tagged JmpC '{cc:.c,addr:.a} &&& foo > 1 ? 32'(a + 10'(c)) : 0;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Case statement pattern matching") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef union tagged {
        void Invalid;
        int Valid;
    } VInt;

    VInt v;
    initial begin
        case (v) matches
            tagged Invalid : $display ("v is Invalid");
            tagged Valid .n : $display ("v is Valid with value %d", n);
        endcase
    end

    typedef union tagged {
        struct {
            bit [4:0] reg1, reg2, regd;
        } Add;
        union tagged {
            bit [9:0] JmpU;
            struct {
                bit [1:0] cc;
                bit [9:0] addr;
            } JmpC;
        } Jmp;
    } Instr;

    int rf[];
    bit [9:0] pc;

    Instr instr;
    initial begin
        case (instr) matches
            tagged Add '{.r1, .r2, .rd} &&& (rd != 0) : rf[rd] = rf[r1] + rf[r2];
            tagged Jmp .j : case (j) matches
                                tagged JmpU .a : pc = pc + a;
                                tagged JmpC '{.c, .a}: if (rf[c] != 0) pc = a;
                            endcase
        endcase

        case (instr) matches
            tagged Add '{.*, .*, 0} : ; // no op
            tagged Add '{.r1, .r2, .rd} : rf[rd] = rf[r1] + rf[r2];
            tagged Jmp .j : case (j) matches
                                tagged JmpU .a : pc = pc + a;
                                tagged JmpC '{.c, .a} : if (rf[c] != 0) pc = a;
                            endcase
        endcase

        case (instr) matches
            tagged Add .s: case (s) matches
                                '{.*, .*, 0} : ; // no op
                                '{.r1, .r2, .rd} : rf[rd] = rf[r1] + rf[r2];
                          endcase
            tagged Jmp .j: case (j) matches
                                tagged JmpU .a : pc = pc + a;
                                tagged JmpC '{.c, .a} : if (rf[c] != 0) pc = a;
                                default: begin end
                           endcase
        endcase

        case (instr) matches
            tagged Add '{.r1, .r2, .rd} &&& (rd != 0) : rf[rd] = rf[r1] + rf[r2];
            tagged Jmp (tagged JmpU .a) : pc = pc + a;
            tagged Jmp (tagged JmpC '{.c, .a}) : if (rf[c] != 0) pc = a;
        endcase

        case (instr) matches
            tagged Add '{reg2:.r2,regd:.rd,reg1:.r1} &&& (rd != 0):
                                                        rf[rd] = rf[r1] + rf[r2];
            tagged Jmp (tagged JmpU .a) : pc = pc + a;
            tagged Jmp (tagged JmpC '{addr:.a,cc:.c}) : if (rf[c] != 0) pc = a;
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Pattern variables can be assigned") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int a, b; } T;
    function automatic int f(T s);
        case (s) matches
            '{.x, .*}: begin
                x += 5;
                return x;
            end
        endcase
        return 0;
    endfunction

    localparam int p = f('{1, 2});
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("m.p");
    CHECK(p.getValue().integer() == 6);
}

TEST_CASE("Non-integral constant expression patterns") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int a; real r; } S;
    S s;
    real r;
    string q;
    int i;
    initial begin
        case (r) matches 1.5 : ; default : ; endcase
        if (q matches "abc") begin end
        case (s) matches '{.*, 1.5} : ; default : ; endcase
        case (i) matches 5 : ; default : ; endcase
        case (s) matches '{5, .*} : ; default : ; endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::NonstandardPatternType);
}

TEST_CASE("Nested patterns on void tagged union members") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef union tagged { void Invalid; int Valid; } VInt;
    VInt v;
    int y;
    initial begin
        case (v) matches tagged Invalid .x : ; default : ; endcase
        case (v) matches tagged Invalid .* : ; default : ; endcase
        if (v matches tagged Invalid 0) y = 1;
        case (v) matches tagged Invalid : ; tagged Valid .z : y = z; endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::PatternTaggedVoid);
}

TEST_CASE("For loop conditions must be boolean convertible") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function void vf(); endfunction
    int ua[2];
    initial begin
        for (int i = 0; vf(); i++) begin end
        for (int i = 0; ua; i++) begin end
        for (int i = 0; ua[0] != 0; i++) begin end
        for (int i = 0; ; i++) break;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NotBooleanConvertible);
    CHECK(diags[1].code == diag::NotBooleanConvertible);
}

TEST_CASE("Pattern case statement invalid filter") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo;
    int bar[];
    initial begin
        case (foo) matches
            .* &&& bar: begin end
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NotBooleanConvertible);
}

TEST_CASE("Pattern matching -- fallback variable creation") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int bar;
    initial begin
        if (foo matches '{.a, tagged Jmp .b}) begin
            bar = a + b;
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Pattern matching error cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct { int a, b; } asdf;
    union tagged { int a; real b; } baz;
    initial begin
        if (asdf matches '{.c, .c}) begin end
        if (asdf matches tagged Foo) begin end
        if (baz matches tagged c) begin end
        if (baz matches tagged a tagged Foo) begin end
        if (baz matches '{.a, .b}) begin end
        if (asdf matches '{.a, .b, .c}) begin end
        if (asdf matches '{.a}) begin end
        if (asdf matches '{c: .*}) begin end
        if (asdf matches '{a: tagged Foo}) begin end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::Redefinition);
    CHECK(diags[1].code == diag::PatternTaggedType);
    CHECK(diags[2].code == diag::UnknownMember);
    CHECK(diags[3].code == diag::PatternTaggedType);
    CHECK(diags[4].code == diag::PatternStructType);
    CHECK(diags[5].code == diag::PatternStructTooMany);
    CHECK(diags[6].code == diag::PatternStructTooFew);
    CHECK(diags[7].code == diag::UnknownMember);
    CHECK(diags[8].code == diag::PatternTaggedType);
}

TEST_CASE("Break / continue in fork join") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int bar;
    initial begin
        for (int i = 0; i < 10; i++) begin
            fork
                if (i == 0)
                    break;
                continue;
            join
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::StatementNotInLoop);
    CHECK(diags[1].code == diag::StatementNotInLoop);
}

TEST_CASE("Implicit call in recursive function") {
    auto tree = SyntaxTree::fromText(R"(
class Packet;
	bit [3:0] command;
	integer status;

	function integer current_status();
		current_status = status;
	endfunction

	int incr = 0;

	function integer set_status(output integer s);
		s = status;
		return s;
	endfunction

	function integer update_status();
		update_status = status;
		if (incr < 2) begin
			incr = incr + 1;
			update_status;
			void'(update_status);
			void'(set_status(update_status));
		end

		if (update_status == 0)
			if (this.update_status != 0)
				command[update_status] = 1'b0;
		return update_status;
	endfunction
endclass
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowRecursiveImplicitCall;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedResult);
}

TEST_CASE("Ref args in fork-join blocks") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
function automatic foo(ref int a, ref static int b);
    fork
        automatic int k = a;
        begin : foo
            $display(a);
            $display(b);
        end
    join_none
endfunction
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RefArgForkJoin);
}

TEST_CASE("Ref args in initializers of blocks nested in fork-join") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
task automatic t1(ref int r, ref static int rs);
    fork
        automatic int k = r;
        begin
            automatic int m = r;
            automatic int n = rs;
            #1 $display(k, m, n);
        end
    join_none
    fork
        begin
            automatic int m = r;
            $display(m);
        end
    join_any
    fork
        begin
            automatic int m = r;
            $display(m);
        end
    join
endtask
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::RefArgForkJoin);
    CHECK(diags[1].code == diag::RefArgForkJoin);
}

TEST_CASE("Automatic variables as sequence arguments in event controls") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk, s;
    int arr[4];
    sequence sqa(x); @(posedge clk) x; endsequence
    sequence sqb(x, y); @(posedge clk) x ##1 y; endsequence

    initial begin automatic logic x; @(sqa(x)); end
    task automatic t1(logic y); @(sqa(y) or posedge clk); endtask
    initial for (int j = 0; j < 1; j++) @(sqb(s, j[0]));

    task automatic t2(logic y);
        static logic z;
        @(sqa(z));
        @(sqa(arr.or() with (item > 0)));
    endtask
    initial @(sqa(s));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::SeqEventAutoVarArg);
    CHECK(diags[1].code == diag::SeqEventAutoVarArg);
    CHECK(diags[2].code == diag::SeqEventAutoVarArg);
}

TEST_CASE("Virtual method calls in event and wait controls") {
    auto tree = SyntaxTree::fromText(R"(
class A;
    virtual function int vf(); return 1; endfunction
endclass
class B extends A;
    function int vf(); return 2; endfunction
    function bit nf(); return 1; endfunction
endclass
module m;
    A a;
    B b;
    int x;
    function bit of(output int o); o = 1; return 1; endfunction
    initial @(a.vf());
    initial @(b.vf() or posedge b.nf());
    initial @(b.nf());
    initial wait (b.nf());
    initial wait (a.vf() > 0);
    initial wait (of(x));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::EventExpressionVirtualCall);
    CHECK(diags[1].code == diag::EventExpressionVirtualCall);
    CHECK(diags[2].code == diag::EventExpressionVirtualCall);
    CHECK(diags[3].code == diag::EventExpressionFuncArg);
}

TEST_CASE("Pattern variable lookup from nested initializers") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    initial begin
        if (i matches .a) begin
            begin
                automatic int b = a;
            end
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Procedural checker statement restrictions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    checker c;
    endchecker

    function foo;
        c c1();
    endfunction

    initial begin
        fork
            c c1();
        join
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::CheckerNotInProc);
    CHECK(diags[1].code == diag::CheckerInForkJoin);
}

TEST_CASE("Conditional statement with pattern and explicit block crash regress") {
    auto tree = SyntaxTree::fromText(R"(
always begin union instr:if(instr matches begin c T i:
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
}

TEST_CASE("Concurrent assertions not allowed in tasks") {
    auto tree = SyntaxTree::fromText(R"(
module m(input clk, a);
    task t;
        assert property (@(posedge clk) a == 1);
    endtask
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConcurrentAssertNotInProc);
}

TEST_CASE("Immediate assertions in concurrent assertion action blocks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk, a;
    assert property (@(posedge clk) a) assert (a); else assert (!a);
    always @(posedge clk) assert property (a) assert (a);
    cover property (@(posedge clk) a) begin assert (a); end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Immediate assertions not allowed at module level -- GH #1789") {
    auto tree = SyntaxTree::fromText(R"(
module foo;
    wire b;
    assert(b);
    assume(b);
    cover(b);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ImmediateAssertNotInProc);
    CHECK(diags[1].code == diag::ImmediateAssertNotInProc);
    CHECK(diags[2].code == diag::ImmediateAssertNotInProc);
}

TEST_CASE("Deferred assertions allowed at module level") {
    auto tree = SyntaxTree::fromText(R"(
module foo;
    wire b;
    assert #0 (b);
    assume #0 (b);
    cover #0 (b);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Non-blocking intra-assignment delays are allowed in always_comb") {
    auto tree = SyntaxTree::fromText(R"(
module M;
    logic a,b;
    always_comb
        a <= #1ns b;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Statement context error handling regress -- GH #1480") {
    auto tree = SyntaxTree::fromText(R"(
module mm;
    struct {
        bit [4:0] reg1, reg2, regd;
    } Add;
    union tagged {
        bit [9:0] JmpU;
        struct packed {
            bit [0:1] cc;
            bit [1667:1539] addr;
        } JmpC;
    } Jmp;
    void Baz;
} Instr;

function automatic int f1;
    if (e matches (tagged Jmp (tagged JmpC '{cc:.c,addr:.a}))
        &&& (rf[c] % 0))
        return int'(c + a);
    else
 CH_STX: :[[INE-1]]:72: unction automatic int f2;
    Instr e = tagged Jmp tagged JmpC '{2, 137};
    int rf[3] = '{0, 0, 1};
    int i = 1;
    struct { int a; real b; } asdf = '{1, 3.14};
    case (e) matches
        tagged Jmp tagged JmpC '{.a, .b} &&& rf[2] == 1: return int'(a + b & unsigned'(i));
endfunction

)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check that the build fails but doesn't crash.
    CHECK(!compilation.getAllDiagnostics().empty());
}

TEST_CASE("Tagged pattern error handling regress -- GH #1483") {
    auto tree = SyntaxTree::fromText(R"(
typedef union tagged {
    struct {
        bit [4:0] reg1, reg2, regd;
    } Add;
    union tagged {
        bit [9:0] JmpU;
        struct packed {
            bit [0:1] cc;
            bit [753:191] addr;
        } JmpC;
    } Jmp;
    void Baz;
} Instr;
function automatic int f1;
    Instr e = tagged Jmp tagged JmpC '{2, 137};
    int rf[3] = '{0, 0, 1};
    if (e matches (tagged Jmp (tagged JmpC '{cc:.c,addr:.a}))
        &&& (rf[c matches (tagged Jmp (tant'(c + a);
    else
        return 1;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check that the build fails but doesn't crash.
    CHECK(!compilation.getAllDiagnostics().empty());
}

TEST_CASE("More pattern error handling regress") {
    auto tree = SyntaxTree::fromText(R"(
always case(matches A j:case)matches
a
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check that the build fails but doesn't crash.
    CHECK(!compilation.getAllDiagnostics().empty());
}

TEST_CASE("More pattern error handling regress 2") {
    auto tree = SyntaxTree::fromText(R"(
always@for case matches(
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check that the build fails but doesn't crash.
    CHECK(!compilation.getAllDiagnostics().empty());
}

TEST_CASE("Tagged pattern eval regress -- GH #1482") {
    auto tree = SyntaxTree::fromText(R"(
typedef union tagged {
    struct {
        bit [4:0] reg1, reg2, regd;
    } Add;
    union tagged {
        bit [9:0] JmpU;
        struct packed {
            bit [0:1] cc;
            bit [0:1] addr;
        } JmpC;
    } Jmp;
    void Baz;
} Instr;

function automatic int f2;
    parameter Instr e = tagged Jmp tagged JmpC '{2, 2'(137)};
    int rf[3] = '{0, 0, 1};
    return e matches (tagged Jmp (tagged JmpC '{cc:.c,addr:.a})) &&& rf[c] != 0 ? int'(c + a) : 1;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Recursive function default arg crash regress -- GH #1485") {
    auto tree = SyntaxTree::fromText(R"(
function foo(int a, b = foo(1,));
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RecursiveDefinition);
}

TEST_CASE("Dangling else warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic a;
    initial begin
        // Dangling else: then-branch is bare if-else.
        if (a)
            if (a)
                $display("A");
            else
                $display("B");

        // No warning: inner if wrapped in begin/end.
        if (a) begin
            if (a)
                $display("A");
            else
                $display("B");
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DanglingElse);
}

TEST_CASE("Missing else clause warning") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic a;
    logic b;
    initial begin
        // Warn: likely meant "end else if".
        if (a) begin
        end if (b) begin
        end

        // No warning: next if starts on its own line.
        if (a) begin
        end
        if (b) begin
        end

        // No warning: previous if has an else clause.
        if (a) begin
        end else begin
        end if (b) begin
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MissingElseClause);
}

TEST_CASE("Unnecessary block warning") {
    auto tree = SyntaxTree::fromText(R"(
`define M(x) begin x = 1; end
module m;
    logic a;
    logic b;
    initial begin
        // Warn: likely meant "end else begin".
        if (a) begin
            b = 0;
        end begin
            b = 1;
        end

        // Warn: bare block inside a block.
        begin
            b = 1;
        end

        // No warning: named and labeled blocks.
        begin : named
            b = 1;
        end
        lbl: begin
            b = 1;
        end

        // No warning: block with declarations.
        begin
            int c;
            c = 1;
        end

        // No warning: blocks inside fork/join.
        fork
            begin
                b = 1;
            end
        join

        // No warning: attributes.
        (* foo *) begin
            b = 1;
        end

        // No warning: macro expansion.
        `M(b)
    end

    // No warning: single statement contexts.
    initial begin
        b = 1;
    end
    always_comb if (a) begin b = 1; end else begin b = 0; end

    task t;
        // Warn: bare block in a task body alongside another statement.
        b = 0;
        begin
            b = 1;
        end
    endtask

    // No warning: Verilog-1995 style function and task bodies.
    function f;
        input x;
        begin
            f = x;
        end
    endfunction
    task t2;
        input x;
        begin
            b = x;
        end
    endtask
    function f2;
        input x;
        begin
            f2 = x;
        end;
    endfunction

    // Warn: lone nested block in a begin/end block.
    initial begin
        begin
            b = 1;
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // The 'end;' above also produces an empty statement warning, which isn't relevant here.
    auto diags = compilation.getAllDiagnostics().filter({diag::EmptyStatement});
    REQUIRE(diags.size() == 4);
    for (auto& d : diags)
        CHECK(d.code == diag::UnnecessaryBlock);
}

TEST_CASE("Timing statement not allowed in function") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function void f;
        #5;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::TimingInFuncNotAllowed);
}

TEST_CASE("foreach over wildcard associative array") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int aa[*];
    initial foreach (aa[i]) begin end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ForeachWildcardIndex);
}

TEST_CASE("Nonblocking event triggers with timing don't block") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic a, b, clk;
    event e;

    always_ff @(posedge clk) begin
        a <= b;
        ->> #1 e;
        ->> @(b) e;
    end

    always_comb begin
        a = b;
        ->> #1 e;
    end

    final ->> #1 e;

    function void f();
        ->> #1 e;
    endfunction

    task automatic t;
        automatic int d = 1;
        ->> #d e;
        ->> @(d) e;
    endtask
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AutoFromNonBlockingTiming);
}

TEST_CASE("Event trigger target is not an event") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    initial -> x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NotAnEvent);
}

TEST_CASE("Cover statement cannot have a fail action") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk, a;
    cover property (@(posedge clk) a) $display("ok"); else $display("x");
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::CoverStmtNoFail);
}

TEST_CASE("Const eval of timed statements is not constant") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    event ev;
    function int f_assert; assert #0 (1); return 0; endfunction
    function int f_disable; disable fork; return 0; endfunction
    function int f_trigger; -> ev; return 0; endfunction
    localparam int a = f_assert();
    localparam int b = f_disable();
    localparam int c = f_trigger();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ConstEvalTimedStmtNotConst);
    CHECK(diags[1].code == diag::ConstEvalTimedStmtNotConst);
    CHECK(diags[2].code == diag::ConstEvalTimedStmtNotConst);
}

TEST_CASE("Nonblocking assignment in a constant function call") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function int f(int a);
        int l;
        l = 0;
        l <= a;
        return l;
    endfunction

    localparam int P = f(7);

    // Not a constant call, so this is fine.
    int x;
    initial x = f(3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalTimedStmtNotConst);
}

TEST_CASE("wait_order target must be an event") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x, y;
    initial wait_order(x, y) else;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NotAnEvent);
}

TEST_CASE("Procedural assign and deassign not constant") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int f1; static int x; assign x = 1; return x; endfunction
    function automatic int f2; static int x; deassign x; return 0; endfunction
    localparam int a = f1();
    localparam int b = f2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ConstEvalProceduralAssign);
    CHECK(diags[1].code == diag::ConstEvalProceduralAssign);
}

TEST_CASE("Random value statements not constant") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int f1; int x; randcase 1: x = 1; endcase return x; endfunction
    function automatic int f2; randsequence(main) main : a; a : { }; endsequence return 0; endfunction
    localparam int a = f1();
    localparam int b = f2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ConstEvalRandValue);
    CHECK(diags[1].code == diag::ConstEvalRandValue);
}

TEST_CASE("For loop binds body even when header is bad -- regression GH #1890") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic void test();
        $display("hi");
        for ( ; i < 0; )
            for (int j = 0; j < 0; )
                ;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Disallowed fork-join with nested blocks in multi-statement function") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    function void f1;
        x = 1;
        fork
            begin
                int l;
            end
        join
    endfunction

    function void f2;
        fork
            for (int i = 0; i < 2; i++) x = i;
        join_any
        x = 1;
    endfunction

    function void f3;
        x = 1;
        fork
            begin
                int l;
                foo = 1;
                #1 l = 2;
            end
        join
    endfunction

    always_comb begin
        x = 1;
        fork
            begin
                int l;
                bar = 1;
            end
        join
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[1].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
    CHECK(diags[3].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[4].code == diag::TimingInFuncNotAllowed);
    CHECK(diags[5].code == diag::ForkJoinAlwaysComb);
    CHECK(diags[6].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Bad statements leaving nested blocks unbound") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    event e;
    logic clk;

    task t1;
        x = 1;
        wait_order(e, foo) begin int l; end
    endtask

    task t2;
        x = 1;
        assert property (@(posedge clk) x) begin int l; end
    endtask

    task t3;
        wait_order(e) wait_order(e, bar) begin int l; end
    endtask

    task t4;
        wait_order(e) x = 1; else wait_order(e, baz) begin int l; end
    endtask
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::ConcurrentAssertNotInProc);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
    CHECK(diags[3].code == diag::UndeclaredIdentifier);
}

TEST_CASE("randsequence code blocks follow the rules of the enclosing procedure") {
    // Code blocks are nested in the enclosing procedure, so timing controls and
    // task calls are checked against a function, final block or always_comb [18.17.7].
    auto text = R"(
module top;
    task t; endtask
    logic x, y;

    function void f1(); randsequence() A : { #1; }; endsequence endfunction
    function void f2(); randsequence() A : { t(); }; endsequence endfunction
    final randsequence() A : { #1; }; endsequence
    always_comb randsequence() A : { @(x); }; endsequence

    function void ok1(); fork randsequence() A : { #1; t(); }; endsequence join_none endfunction
    task ok2(); randsequence() A : { #1; t(); }; endsequence endtask
    initial randsequence() A : { #1; t(); }; endsequence
    always_comb randsequence() A : { y = x; }; endsequence
endmodule
)";

    // Walking the whole AST before asking for diagnostics must not change
    // how the rules are bound.
    struct VisitAll : public ASTVisitor<VisitAll, VisitFlags::AllGood> {};
    for (bool walkFirst : {false, true}) {
        Compilation compilation;
        compilation.addSyntaxTree(SyntaxTree::fromText(text));
        if (walkFirst)
            compilation.getRoot().visit(VisitAll{});

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 4);
        CHECK(diags[0].code == diag::TimingInFuncNotAllowed);
        CHECK(diags[1].code == diag::TaskFromFunction);
        CHECK(diags[2].code == diag::TimingInFuncNotAllowed);
        CHECK(diags[3].code == diag::TimingInFuncNotAllowed);
    }
}

TEST_CASE("randsequence constant negative weights and rand join bias out of range") {
    // Weights must be non-negative [18.17.1] and a rand join bias must be between
    // 0.0 and 1.0 [18.17.5]. Constant values are checked at compile time.
    auto tree = SyntaxTree::fromText(R"(
module top;
    localparam int NEG = -2;
    localparam real BIAS = 0.25;
    int w = -5;
    initial randsequence()
        A : B := (-1) | B := NEG | B := w | B := 4'hF | B := 0 | C | E;
        B : {};
        C : rand join (2.0) D D | rand join (-0.5) D D | rand join (1) D D;
        E : rand join (0) D D | rand join (BIAS) D D | rand join (w) D D;
        D : {};
    endsequence
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::RandSeqNegativeWeight);
    CHECK(diags[1].code == diag::RandSeqNegativeWeight);
    CHECK(diags[2].code == diag::RandJoinOutOfRange);
    CHECK(diags[3].code == diag::RandJoinOutOfRange);
}

TEST_CASE("foreach loop variables can't exceed the array dimensions for non-integral elements") {
    // The number of loop variables shall not exceed the number of dimensions of the
    // array [12.7.3, 18.5.7.1]. A real, class handle or struct element adds none.
    auto tree = SyntaxTree::fromText(R"(
class Obj; endclass
typedef struct { int a; } S;

class C;
    real A[2];
    rand Obj O[2];
    rand int x;
    constraint c1 { foreach (A[i,j]) x > j; }
    constraint c2 { foreach (O[i,j]) x > j; }
endclass

module top;
    real r[2];
    S s[2];
    int I[2];
    bit [3:0] V[2][3];
    int Q[$];
    initial begin
        foreach (r[i,j]) begin end
        foreach (s[i,j]) begin end
        foreach (r[i]) begin end
        foreach (I[i,j]) begin end
        foreach (V[i,j,k]) begin end
        foreach (Q[i,j]) begin end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    for (auto& d : diags)
        CHECK(d.code == diag::TooManyForeachVars);
}

TEST_CASE("chandle in an event expression") {
    // Chandles shall not be used in event expressions [6.14].
    auto tree = SyntaxTree::fromText(R"(
module top;
    chandle c1;
    int i;
    bit b;
    always @(c1) b = 1;
    always @(c1 or i) b = 1;
    initial @(c1 == null) b = 1;
    always @(i) b = (c1 == null);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InvalidEventExpression);
    CHECK(diags[1].code == diag::InvalidEventExpression);
}

TEST_CASE("Null edge event expression") {
    auto tree = SyntaxTree::fromText(R"(
module m(input a);
    property p;
        @(posedge null) a;
    endproperty
    assert property (p);

    always @(negedge null iff a) begin end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NonstandardNullEdge);
    CHECK(diags[1].code == diag::NonstandardNullEdge);
}
