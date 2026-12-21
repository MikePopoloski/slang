// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <fmt/format.h>

#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/Type.h"

SVInt testParameter(const std::string& text, uint32_t index = 0) {
    const auto& fullText = "module Top; " + text + " endmodule";
    auto tree = SyntaxTree::fromText(fullText);

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    const auto& module = *compilation.getRoot().topInstances[0];
    if (!tree->diagnostics().empty())
        WARN(report(tree->diagnostics()));

    const ParameterSymbol& param = module.body.memberAt<ParameterSymbol>(index);
    return param.getValue().integer();
}

TEST_CASE("Bind parameter") {
    CHECK(testParameter("parameter foo = 4;") == 4);
    CHECK(testParameter("parameter foo = 4 + 5;") == 9);
    CHECK(testParameter("parameter bar = 9, foo = bar + 1;", 1) == 10);
    CHECK(testParameter("parameter logic [3:0] foo = 4;") == 4);
    CHECK(testParameter("parameter logic [3:0] foo = 4'b100;") == 4);
}

TEST_CASE("Invalid param assign regress GH #420") {
    auto tree = SyntaxTree::fromText(R"(
typedef ctrl_reg_t;
parameter CTRL_RESET = $;
endpackage
module shadow # (
  RESVAL
endmodule;
shadow # (CTRL_RESET) (
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check no assertion.
    compilation.getAllDiagnostics();
}

TEST_CASE("Unbounded parameters example") {
    auto tree = SyntaxTree::fromText(R"(
interface quiet_time_checker #(parameter int min_quiet = 0,
                               parameter int max_quiet = 0)
                              (input logic clk, reset_n, logic [1:0] en);
    generate
        if (!$isunbounded(max_quiet) && (max_quiet == 0)) begin
            property quiet_time;
                @(posedge clk) reset_n |-> ($countones(en) == 1);
            endproperty
            a1: assert property (quiet_time);
        end
        else begin
            property quiet_time;
                @(posedge clk)
                    (reset_n && ($past(en) != 0) && en == 0)
                    |->(en == 0)[*min_quiet:max_quiet]
                ##1 ($countones(en) == 1);
            endproperty
            a1: assert property (quiet_time);
        end
        if ((min_quiet == 0) && $isunbounded(max_quiet))
            $warning("Some warning");
    endgenerate
endinterface

interface width_checker #(parameter min_cks = 1, parameter max_cks = 1)
                         (input logic clk, reset_n, logic [1:0] expr);
    generate
        if ($isunbounded(max_cks)) begin
            property width;
                @(posedge clk)
                    (reset_n && $rose(expr)) |-> (expr[0] [*min_cks]);
            endproperty
            a2: assert property (width);
        end
        else begin
            property width;
                @(posedge clk)
                    (reset_n && $rose(expr)) |-> (expr[0][*min_cks:max_cks])
                        ##1 (!expr);
            endproperty
            a2: assert property (width);
        end
    endgenerate
endinterface

module m;
    logic [1:0] enables;
    quiet_time_checker #(0, 0) quiet_never (clk,1,enables);
    quiet_time_checker #(2, 4) quiet_in_window (clk,1,enables);
    quiet_time_checker #(0, $) quiet_any (clk,1,enables);

    width_checker #(3, $) max_width_unspecified (clk,1,enables);
    width_checker #(2, 4) width_specified (clk,1,enables);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags =
        compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings).filter({diag::ImplicitNet});
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::WarningTask);
}

TEST_CASE("Type parameters") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type foo_t = int, foo_t foo = 1) ();
    if (foo) begin
        localparam type asdf = shortint, basdf = logic;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Type parameters 2") {
    auto tree = SyntaxTree::fromText(R"(
package p;
localparam type x_t = logic[3:0];
localparam type y_t = logic[3:0];
endpackage
module m #(parameter type foo_t, foo_t foo = 1) ();
    if (foo) begin
        localparam type asdf = shortint, basdf = logic;
    end
endmodule

module top;
    m #(longint) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto sym = compilation.getRoot().lookupName("top.m1.foo_t");
    auto& typeAlias = sym->as<ast::TypeAliasType>();
    CHECK(typeAlias.targetType.getType().getSyntax() == nullptr);
    CHECK(typeAlias.targetType.getTypeSyntax() == nullptr);
    CHECK(typeAlias.targetType.getInitializerSyntax() == nullptr);
    CHECK(typeAlias.getFirstForwardDecl() == nullptr);

    sym = compilation.getRoot().lookupName("p::x_t");
    REQUIRE(sym);
    CHECK(sym->kind == SymbolKind::TypeAlias);
    CHECK(sym->getSyntax());

    sym = compilation.getRoot().lookupName("p::y_t");
    REQUIRE(sym);
    CHECK(sym->kind == SymbolKind::TypeAlias);
    CHECK(sym->getSyntax());

    REQUIRE(typeAlias.getSyntax() != nullptr);
    CHECK(typeAlias.getSyntax()->kind == SyntaxKind::TypeAssignment);
}

TEST_CASE("Type parameters 3") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type foo_t, foo_t foo = 1) ();
    if (foo) begin
        localparam type asdf = shortint, basdf = logic;
    end
endmodule

module top;
    typedef struct packed { logic l; } asdf;
    m #(.foo_t(asdf)) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Type parameters 4") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter int i = 0;
    localparam j = i;
    parameter type t = int;

    t t1 = 2;
endmodule

module top;
    m #(1, shortint) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Type parameters -- bad replacement") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type foo_t, foo_t foo = 1) ();
    if (foo) begin : blk
        parameter type asdf = shortint, basdf = logic;
    end
endmodule

module top;
    typedef struct { logic l; } asdf;
    m #(asdf) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("Type parameters unset -- ok") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type foo_t = int, foo_t foo = 1) ();
    if (foo) begin
        localparam type asdf = shortint, basdf = logic;
    end
endmodule

module top;
    m #(.foo_t()) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Type parameters unset -- bad") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type foo_t, foo_t foo = 1) ();
    if (foo) begin : blk
        parameter type asdf = shortint, basdf = logic;
    end
endmodule

module top;
    m #(.foo_t()) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ParamHasNoValue);
}

TEST_CASE("Type parameters default -- no error") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type foo_t = bit) ();
    foo_t f;
    initial f[0] = 1;
endmodule

module top;
    m #(.foo_t(logic[3:0])) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Implicit param with unpacked dimensions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter foo[3] = '{1,2,3};
    parameter signed bar[2] = '{-1,2};
    parameter [31:0] baz[2] = '{1,2};
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UnpackedArrayParamType);
    CHECK(diags[1].code == diag::ConstantConversion);
}

TEST_CASE("Implicit param types") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter [9:1] a = 9'b0;
    parameter b = '1;
    parameter c = 3.4;
    parameter signed d = 2'b01;
    parameter signed e = 3.4;
    parameter unsigned f = 3.4;
    parameter signed [3:5] g = 3.4;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ConstantConversion);
    CHECK(diags[1].code == diag::ConstantConversion);
    CHECK(diags[2].code == diag::ConstantConversion);

    auto typeof = [&](auto name) {
        return compilation.getRoot().lookupName<ParameterSymbol>("m."s + name).getType().toString();
    };

    CHECK(typeof("a") == "logic[9:1]");
    CHECK(typeof("b") == "logic[0:0]");
    CHECK(typeof("c") == "real");
    CHECK(typeof("d") == "logic signed[1:0]");
    CHECK(typeof("e") == "logic signed[31:0]");
    CHECK(typeof("f") == "logic[31:0]");
    CHECK(typeof("g") == "logic signed[3:5]");
}

TEST_CASE("Param initialize self-reference") {
    auto tree = SyntaxTree::fromText(R"(
localparam int foo = foo;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);
}

TEST_CASE("Param reference in implicit dimension specification") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter foo = 1, parameter [foo-1:0] bar = '0)();
    localparam p = bar;
endmodule

module n;
    m #(.bar(1)) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Param sum with regression GH #432") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter logic [7:0] m1 [2] = '{ 5, 10 };
    parameter int y1 = m1.sum with(item);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto cv = compilation.getRoot().lookupName<ParameterSymbol>("m.y1").getValue();
    CHECK(cv.integer() == 15);
}

TEST_CASE("Parameter port wrong / implicit type regression GH #797") {
    auto tree = SyntaxTree::fromText(R"(
module dut #(
    parameter bit P1,
    parameter bit P2
);
endmodule

module top #(
   parameter bit [3:1]
       P1 = {3{1'b1}},
       P2 = {3{1'b1}}
);
    for (genvar p=1; p<4; p++) begin: gen_loop
        dut #(.P1 (P1[p]), .P2 (P2[p])) dut_i();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Parameter port with package scoped type regress") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef int i;
endpackage

module m #(parameter int a, p::i b);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Parameter assignment missing paren compat") {
    auto tree = SyntaxTree::fromText(R"(
module a (i0, i1, o1);
    parameter B_SIZE = 8;
    input [B_SIZE-1:0] i0;
    input [B_SIZE-1:0] i1;
    output [B_SIZE-1:0] o1;

    assign o1[B_SIZE-1:0] = i0[B_SIZE-1:0] + i1[B_SIZE-1:0];
endmodule

module b(i0, i1, o1);
    input [65:0] i0;
    input [65:0] i1;
    output [65:0] o1;

    a #66 new_adder(.i0 (i0 ), .i1(i1 ), .o1(o1 ));
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::AllowBareValParamAssignment;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& bsize = compilation.getRoot().lookupName<ParameterSymbol>("b.new_adder.B_SIZE");
    CHECK(bsize.getValue().integer() == 66);
}

TEST_CASE("v1800-2023: type parameter with type restriction errors") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type enum foo, type class c)();
endmodule

class C;
endclass

module top;
    typedef struct { logic l; } asdf_t;
    m #(.foo(enum { A, B }), .c(C)) m1();
    m #(.foo(int), .c(asdf_t)) m2();
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::TypeRestrictionMismatch);
    CHECK(diags[1].code == diag::TypeRestrictionMismatch);
}

TEST_CASE("Unused param defaults are still checked for correctness") {
    auto tree = SyntaxTree::fromText(R"(
class C #(parameter int i = bar);
endclass

class D #(parameter int i = bar);
endclass

module top;
   m #(.T(int), .i(1), .j('{1, 2, 3}), .k(tagged A)) m1();
endmodule

module m;
    parameter type T = struct{int i = foo;};
    parameter T i = foo;
    parameter int j[] = {};
    parameter union tagged {void A; int B;} k = tagged B foo;
    C #(3) c = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
    CHECK(diags[3].code == diag::UndeclaredIdentifier);
    CHECK(diags[4].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Param defaults overridden from the command line or by defparam are still checked") {
    auto tree = SyntaxTree::fromText(R"(
module top #(parameter int P = foo);
    initial begin : nb
        parameter Q = bar;
    end
    defparam nb.Q = 1;
endmodule
)");

    CompilationOptions options;
    options.paramOverrides.push_back("P=1");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Inferred parameter type with range specification -- assignment-like context") {
    auto tree = SyntaxTree::fromText(R"(
localparam [1:0][7:0] VALUES_0 = '{1, 2};
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Top level params") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int foo = 3) ();
endmodule

module NotTop #(parameter int foo) ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    const RootSymbol& root = compilation.getRoot();
    REQUIRE(root.topInstances.size() == 1);
    CHECK(root.topInstances[0]->name == "Top");
}

TEST_CASE("Module parameterization errors") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    Leaf l1();
    Leaf #(1, 2, 3, 4) l2();
    Leaf #(1, 2, 3, 4, 5) l3();
    Leaf #(.foo(3), .baz(9)) l4();
    Leaf #(.unset(10), .bla(7)) l5();
    Leaf #(.unset(10), .localp(7)) l6();
    Leaf #(.unset(10), .unset(7)) l7();
    Leaf #(.unset(10), 5) l8();
    Leaf #(.unset(10)) l9(); // no errors on this one
endmodule

module Leaf #(
    int foo = 4,
    int bar = 9,
    localparam int baz,
    parameter bizz = baz,
    parameter int unset
    )();

    parameter int localp;

endmodule
)");

    Compilation compilation;
    auto it = evalModule(tree, compilation).body.membersOfType<InstanceSymbol>().begin();
    CHECK(it->name == "l1");
    it++;
    CHECK(it->name == "l2");
    it++;
    CHECK(it->name == "l3");
    it++;
    CHECK(it->name == "l4");
    it++;
    CHECK(it->name == "l5");
    it++;
    CHECK(it->name == "l6");
    it++;
    CHECK(it->name == "l7");
    it++;
    CHECK(it->name == "l8");
    it++;
    CHECK(it->name == "l9");
    it++;

    auto& diags = compilation.getSemanticDiagnostics();
    REQUIRE(diags.size() == 10);
    CHECK(diags[0].code == diag::ParamHasNoValue);
    CHECK(diags[1].code == diag::TooManyParamAssignments);
    CHECK(diags[2].code == diag::AssignedToLocalPortParam);
    CHECK(diags[3].code == diag::ParamHasNoValue);
    CHECK(diags[4].code == diag::ParameterDoesNotExist);
    CHECK(diags[5].code == diag::AssignedToLocalBodyParam);
    CHECK(diags[6].code == diag::DuplicateParamAssignment);
    CHECK(diags[7].code == diag::MixingOrderedAndNamedParams);
    CHECK(diags[8].code == diag::LocalParamNoInitializer);
    CHECK(diags[9].code == diag::BodyParamNoInitializer);

    REQUIRE(diags[2].notes.size() == 1);
    REQUIRE(diags[5].notes.size() == 1);
    REQUIRE(diags[6].notes.size() == 1);
    CHECK(diags[2].notes[0].code == diag::NoteDeclarationHere);
    CHECK(diags[5].notes[0].code == diag::NoteDeclarationHere);
    CHECK(diags[6].notes[0].code == diag::NotePreviousUsage);
}

TEST_CASE("Recursive parameter / function") {
    auto tree = SyntaxTree::fromText(R"(
module M;
    localparam logic [bar()-1:0] foo = 1;

    function logic[$bits(foo)-1:0] bar;
        return 1;
    endfunction

    localparam int baz = fun();
    localparam int bax = baz;

    function logic[bax-1:0] fun;
        return 1;
    endfunction

    localparam int a = stuff();
    localparam int b = a;

    function int stuff;
        return b;
    endfunction

    localparam int z = stuff2();
    logic [3:0] y;

    function int stuff2;
        return int'(y);
    endfunction

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::RecursiveDefinition);
    CHECK(diags[1].code == diag::ConstEvalParamCycle);
    CHECK(diags[2].code == diag::ConstEvalParamCycle);
    CHECK(diags[3].code == diag::ConstEvalIdUsedInCEBeforeDecl);
    CHECK(diags[4].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
}

TEST_CASE("Recursive parameter found while binding its initializer") {
    auto tree = SyntaxTree::fromText(R"(
localparam int cu = fcu();
function logic [cu-1:0] fcu; return 1; endfunction

package p;
    localparam int a = f1();
    function logic [a-1:0] f1; return 1; endfunction

    localparam int b = f2(0);
    function int f2(logic [b-1:0] x); return 1; endfunction

    localparam int c = f3();
    function int f3(int x = c); return x; endfunction

    localparam int d = $bits(f4());
    function logic [d-1:0] f4; return 1; endfunction

    localparam int h = f5();
    localparam int i = h;
    function logic [i-1:0] f5; return 1; endfunction

    typedef enum int { E = f6() } en;
    function logic [E:0] f6; return 1; endfunction

    typedef class C1;
    localparam int e = C1::K;
    class C1;
        localparam int K = e;
    endclass

    typedef class C2;
    localparam int g = $bits(C2::x);
    class C2;
        static logic [g-1:0] x;
    endclass
endpackage

class C;
    localparam int a = f();
    static function logic [a-1:0] f; return 1; endfunction

    typedef enum int { E = g() } e;
    static function logic [E:0] g; return 1; endfunction
endclass

interface I;
    localparam int a = f();
    function logic [a-1:0] f; return 1; endfunction
endinterface

module m;
    typedef enum int { E = f() } e;
    function logic [E:0] f; return 1; endfunction

    if (1) begin : gen
        localparam int a = g();
        function logic [a-1:0] g; return 1; endfunction
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 14);
    for (auto& d : diags)
        CHECK(d.code == diag::ConstEvalParamCycle);
}

TEST_CASE("Parameter ordering from const func") {
    auto tree = SyntaxTree::fromText(R"(
module M;
    localparam int a = 1;

    function int stuff;
        return a;
    endfunction

    localparam int b = stuff();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Parameter with type imported from package") {
    auto tree1 = SyntaxTree::fromText(R"(
module m #(parameter p::foo f = "SDF") ();
    if (f == "BAR") begin: block1
        l #(.f(f)) l1();
    end
    else begin: block2
        l #(.f(f)) l1();
    end
endmodule
)");
    auto tree2 = SyntaxTree::fromText(R"(
package p;
    typedef string foo;
endpackage
)");
    auto tree3 = SyntaxTree::fromText(R"(
module l #(p::foo f) ();
endmodule
)");
    auto tree4 = SyntaxTree::fromText(R"(
module top;
    m m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree4);
    compilation.addSyntaxTree(tree2);
    compilation.addSyntaxTree(tree3);
    compilation.addSyntaxTree(tree1);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Empty parameter assignments") {
    auto tree = SyntaxTree::fromText(R"(
module n;
endmodule

module m;
    n #(,) n1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ExpectedExpression);
    CHECK(diags[1].code == diag::MisplacedTrailingSeparator);
    CHECK(diags[2].code == diag::TooManyParamAssignments);
}

TEST_CASE("Options to override top-level params") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef enum { A = 8, B = 9 } et;
endpackage

module m #(parameter int foo, string bar, real baz, p::et e);
    localparam int j = foo + int'(bar == "asdf" ? baz : 0) + int'(e);
endmodule
)");

    CompilationOptions options;
    options.paramOverrides.push_back("foo=3");
    options.paramOverrides.push_back("bar=\"asdf\"");
    options.paramOverrides.push_back("baz=1.6");
    options.paramOverrides.push_back("e=p::B");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& j = compilation.getRoot().lookupName<ParameterSymbol>("m.j");
    CHECK(j.getValue().integer() == 14);
}

TEST_CASE("Options to override hierarchical params") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef enum { A = 8, B = 9 } et;
endpackage

module n;
    m m1();
    m #(3, "asdf", 1.6, p::A) m2();
endmodule

module m #(parameter int foo, string bar, real baz, p::et e);
    localparam int j = foo + int'(bar == "asdf" ? baz : 0) + int'(e);
endmodule
)");

    CompilationOptions options;
    options.paramOverrides.push_back("n.m1.foo=3");
    options.paramOverrides.push_back("n.m1.bar=\"asdf\"");
    options.paramOverrides.push_back("n.m1.baz=1.6");
    options.paramOverrides.push_back("n.m1.e=p::B");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& j = compilation.getRoot().lookupName<ParameterSymbol>("n.m1.j");
    CHECK(j.getValue().integer() == 14);
}

TEST_CASE("Invalid param override option handling") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int foo, string bar, real baz);
    localparam int j = foo + int'(bar == "asdf" ? baz : 0);
endmodule
)");

    CompilationOptions coptions;
    // No '=' at all -- should reject immediately.
    coptions.paramOverrides.push_back("foo");
    // Empty value -- should reject immediately.
    coptions.paramOverrides.push_back("bar=");
    // Hierarchical path to a non-existent parameter.
    coptions.paramOverrides.push_back("m.baz=\"asdf\"");

    Bag options;
    options.set(coptions);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::CouldNotResolveHierarchicalPath);
    CHECK(diags[1].code == diag::InvalidParamOverrideOpt);
    CHECK(diags[2].code == diag::InvalidParamOverrideOpt);
}

TEST_CASE("Param override with assignment pattern") {
    auto tree = SyntaxTree::fromText(R"(
typedef struct packed { int x; int y; } point_t;

module m #(parameter point_t pt = '{0, 0});
    localparam int sum = pt.x + pt.y;
endmodule
)");

    CompilationOptions options;
    options.paramOverrides.push_back("pt='{3, 4}");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& sum = compilation.getRoot().lookupName<ParameterSymbol>("m.sum");
    CHECK(sum.getValue().integer() == 7);
}

TEST_CASE("Param override with unpacked array concat") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int arr[3] = '{0, 0, 0});
    localparam int total = arr[0] + arr[1] + arr[2];
endmodule
)");

    CompilationOptions options;
    options.paramOverrides.push_back("arr={1, 2, 3}");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& total = compilation.getRoot().lookupName<ParameterSymbol>("m.total");
    CHECK(total.getValue().integer() == 6);
}

TEST_CASE("Empty params for uninstantiated modules") {
    auto tree = SyntaxTree::fromText(R"(
module top;
endmodule

module other #(parameter int bar);
    logic [3:0] asdf;
    initial asdf[bar] = 1;
endmodule

module unused #(parameter int foo = -1);
    other #(-2) inst();

    logic [3:0] baz;
    initial baz[foo] = 1;
endmodule
)");

    CompilationOptions coptions;
    coptions.topModules.emplace("top"sv);

    Bag options;
    options.set(coptions);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("defparams") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    m m1();
endmodule

module m;
    parameter a = 1;
    parameter b = 2;

    logic [b-1:0] foo;

    defparam m1.a = $bits(foo) + 2;
    defparam m1.b = 4;

    if (a == 6) begin : q
        n #(5) n1();
        defparam n1.foo = 12;
    end
    defparam q.n1.bar.n2.foo = 99;
endmodule

module n #(parameter int foo = 0);
    if (foo > 10) begin : bar
        localparam baz = 6;
        n #(baz) n2();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto param = [&](auto name) {
        return compilation.getRoot().lookupName<ParameterSymbol>(name).getValue().integer();
    };

    CHECK(param("top.m1.a") == 6);
    CHECK(param("top.m1.b") == 4);
    CHECK(param("top.m1.q.n1.foo") == 12);
    CHECK(param("top.m1.q.n1.bar.n2.foo") == 99);
    CHECK(param("top.m1.q.n1.bar.n2.bar.n2.foo") == 6);
}

TEST_CASE("defparam error cases") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    m m1();
endmodule

module m;
    parameter a = 6;
    defparam q.foo = 1;

    if (a == 6) begin : q
        localparam foo = 0;
    end

    parameter b = 3;
    parameter c = 4;
    defparam b = c;
    defparam c = b;
endmodule
)");

    CompilationOptions options;
    options.maxDefParamSteps = 32;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DefParamLocal);
    CHECK(diags[1].code == diag::DefParamCycle);
}

TEST_CASE("defparam conflicting resolution") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    m1 n();
endmodule

module m1;
    parameter p = 2;
    defparam m.n.p = 1;
    initial $display(m.n.p);
    generate
        if (p == 1) begin : m
            m2 n();
        end
    endgenerate
endmodule

module m2;
    parameter p = 3;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DefParamTargetChange);
}

TEST_CASE("defparam target outside allowed hierarchy") {
    auto tree = SyntaxTree::fromText(R"(
module flop(input a, b, output c);
    parameter xyz = 0;
endmodule

module m(input [7:0] in, in1, output [7:0] out1);
    genvar i;
    generate
        for (i = 0; i < 8; i = i + 1) begin : somename
            flop my_flop(in[i], in1[i], out1[i]);
            if (i != 7)
                defparam somename[i+1].my_flop.xyz = i;
        end
    endgenerate
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DefparamBadHierarchy);
}

TEST_CASE("defparam target outside bind hierarchy") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    defparam n1.p = 2;
endmodule

module n;
    parameter p = 1;
endmodule

module top;
    bind top m m1();
    n n1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DefparamBadHierarchy);
}

TEST_CASE("defparam with instance array ports") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module n(I i);
  defparam top.p = 1;
endmodule

module m;
  I i[4]();
  n n1(i[1]);
endmodule

module top;
  if (1) begin: foo
    I i();
  end
  m m1();
  parameter p = 2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DefparamBadHierarchy);
}

TEST_CASE("defparam targeting another element of the same instance array") {
    auto tree = SyntaxTree::fromText(R"(
module leaf; parameter Q = 0; endmodule

module elem1;
    leaf l();
    defparam top.arr1[1].l.Q = 6;
endmodule

module elem2;
    leaf l();
    defparam l.Q = 7;
endmodule

module elem3;
    leaf l();
    defparam top.arr3[0][1].l.Q = 8;
endmodule

module top;
    elem1 arr1[1:0] ();
    elem2 arr2[1:0] ();
    elem3 arr3[1:0][1:0] ();
    defparam arr1[0].l.Q = 5;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DefparamBadHierarchy);
    CHECK(diags[1].code == diag::DefparamBadHierarchy);

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("top.arr1[0].l.Q").getValue().integer() == 5);
    CHECK(root.lookupName<ParameterSymbol>("top.arr1[1].l.Q").getValue().integer() == 6);
    CHECK(root.lookupName<ParameterSymbol>("top.arr2[0].l.Q").getValue().integer() == 7);
    CHECK(root.lookupName<ParameterSymbol>("top.arr3[0][1].l.Q").getValue().integer() == 8);
}

TEST_CASE("defparam with cached target") {
    auto tree = SyntaxTree::fromText(R"(
module dut;
   parameter int foo = 1234;
endmodule

module main;
   dut dut0 ();
   dut #(.foo(12345)) dut1 ();

   defparam dut2.foo = 5678;
   dut dut2 ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot().topInstances[0]->body;
    REQUIRE(std::ranges::distance(root.members()) == 4);

    auto checkChild = [&](int index, const std::string& name, int val) {
        auto& inst = root.memberAt<InstanceSymbol>(index);
        CHECK(inst.name == name);

        auto& param = inst.body.memberAt<ParameterSymbol>(0);
        CHECK(param.getValue().integer() == val);
    };

    checkChild(0, "dut0", 1234);
    checkChild(1, "dut1", 12345);
    checkChild(3, "dut2", 5678);
}

TEST_CASE("defparam in infinite recursion") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    m1 n();
endmodule

module m1;
    parameter p = 2;
    defparam p = 1;
    if (p == 1) begin : f
        m1 n();
    end
endmodule
)");

    CompilationOptions options;
    options.maxInstanceDepth = 8;
    options.maxDefParamSteps = 32;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MaxInstanceDepthExceeded);
}

TEST_CASE("Multiple defparams for one target") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter p = 1;
endmodule

module n;
    defparam m1.p = 3;
endmodule

module top;
    m m1();
    n n1();
    defparam m1.p = 2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateDefparam);

    // The last defparam in source text wins.
    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("top.m1.p");
    CHECK(p.getValue().integer() == 2);
}

TEST_CASE("Multiple defparams for one target in the same module") {
    auto& text = R"(
module sub;
    parameter P = 0;
endmodule

module top;
    sub s();
    defparam s.P = 1;
    defparam s.P = 2;
endmodule
)";
    auto tree = SyntaxTree::fromText(text);

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateDefparam);
    // The warning is on the first (ignored) defparam.
    auto firstOffset = std::string_view(text).find("s.P = 1");
    CHECK(diags[0].location.offset() == firstOffset);

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("top.s.P");
    CHECK(p.getValue().integer() == 2);
}

TEST_CASE("Parameter override regression GH #459") {
    auto tree = SyntaxTree::fromText(R"(
module tb();
    dut #(.P1(1), .P2(1), .P3(1)) inst();
endmodule

module dut();
    reg data;
    function int getv();
        return 1;
    endfunction

    parameter P0 = $bits(data);
    parameter [P0:0] P1 = 0;
    parameter [getv():0] P2 = 0;
    parameter reg [$bits(data)-1:0] P3 = 0;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Implicit parameter typing in instances regress GH #635") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam WIDE=32'h12345678;

    n #(.P(WIDE[31:16])) n1 ();
    n #(.P(WIDE[15:0]))  n2 ();
endmodule

module n #(parameter P=0) ();
    int i = P[15:0];
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m");
    auto p = &m.body.lookupName<ParameterSymbol>("n1.P");
    CHECK(p->getValue().integer() == 0x1234);

    p = &m.body.lookupName<ParameterSymbol>("n2.P");
    CHECK(p->getValue().integer() == 0x5678);
}

TEST_CASE("Param overrides within generates, arrays") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter int foo = 0;
    if (foo == 12) begin : blk
        $info("Hello");
    end
endmodule

module top;
    m m1[8:1][2:5]();
    defparam m1[2][3].foo = 12;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("Hierarchical parameter lookup location regress") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    parameter int P = 6;
    function automatic int getP; return P; endfunction
endinterface

module m;
    I i();
    localparam int a = i.getP();
endmodule
)");

    // Calling i.getP() in a constant expression is hierarchical and needs the flag.
    CompilationOptions options;
    options.flags |= CompilationFlags::AllowHierarchicalConst;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Constant function calls by hierarchical or upward name") {
    auto tree = SyntaxTree::fromText(R"(
package pkg;
    function automatic int pf(int a); return a + 30; endfunction
endpackage

interface I;
    function automatic int ifn(int a); return a + 40; endfunction
endinterface

module top;
    function automatic int f(int a); return a + 10; endfunction
    child c();
    localparam int P1 = c.cf(1);

    I i();
    viaport v(i);
endmodule

module child;
    function automatic int cf(int a); return a + 20; endfunction
    localparam int P2 = top.f(1);
    localparam int P3 = f(2);
    localparam int P4 = pkg::pf(1);
    localparam int P5 = cf(1);
endmodule

module viaport(I i);
    localparam int P6 = i.ifn(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // The upward references also get -Wupward-name warnings.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[1].code == diag::UpwardHierarchicalName);
    CHECK(diags[2].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[3].code == diag::UpwardHierarchicalName);
    CHECK(diags[4].code == diag::ConstEvalHierarchicalName);
}

TEST_CASE("Parameter type evaluation loop regress") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter I=3, W=I+1)
          (output [W-1:0] w);
    assign w = {W{1'b0}};
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    for (auto param : compilation.getRoot().topInstances[0]->body.getParameters())
        param->symbol.as<ParameterSymbol>().getValue();

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Parameter default checking spurious error regress") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter foo = '{a: 1, b: 2}, p = 1, type t = logic, bar = t[p]);
endmodule

module top;
    m #(1, 1, int, int) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Parameter default checking error regress -- GH #1009") {
    auto tree = SyntaxTree::fromText(R"(
package my_pkg;

typedef enum logic {
	CaseA
} unit_t;

typedef struct {
	unit_t val;
} struct_t;

endpackage

module param_top #(
	parameter my_pkg::struct_t Param = '{default: my_pkg::CaseA}
);
endmodule

module top;
param_top f(); // elaborates fine
param_top #(.Param('{my_pkg::CaseA})) g();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Hierarchical recursive parameter initialization") {
    auto tree = SyntaxTree::fromText(R"(
module M ();
	parameter P0  = M.P1 + 1;
	parameter P1  = M.P1 + 1;
	parameter P2  = M.P1 + 1;
	parameter P3  = M.P1 + 1;
	initial $display(P0, P1, P2, P3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RecursiveDefinition);
}

TEST_CASE("Defparam in loop regress -- GH #1081") {
    auto tree = SyntaxTree::fromText(R"(
module m1();
  parameter p = 0;
endmodule

module m2();
  genvar i;
  for (i = 0; i < 2; i = i + 1) begin : Loop1
    m1 m();
    defparam m.p = 1 + i;
  end
  for (i = 2; i < 4; i = i + 1) begin : Loop2
    m1 m();
    defparam Loop2[i].m.p = 1 + i;
  end
  for (i = 4; i < 6; i = i + 1) begin : Loop3
    m1 m();
    defparam m2.Loop3[i].m.p = 1 + i;
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    for (int i = 0; i < 6; i++) {
        auto name = i < 2 ? "Loop1"sv : i < 4 ? "Loop2"sv : "Loop3"sv;
        auto& p = compilation.getRoot().lookupName<ParameterSymbol>(
            fmt::format("m2.{}[{}].m.p", name, i));
        CHECK(p.getValue().integer() == i + 1);
    }
}

TEST_CASE("Struct and union types as type parameter values") {
    // A data_type, including a struct or union with its body, is a legal
    // param_expression [6.20.1]. The semicolons in the body shouldn't stop the
    // lookahead that decides whether this is an instantiation or declaration.
    auto tree = SyntaxTree::fromText(R"(
module m #(type TE = int) (); TE x; endmodule
class C #(type T = int); T v; endclass

module top;
    m #(struct {int a;}) u1();
    m #(.TE(union {int a; bit [31:0] b;})) u2();
    m #(struct packed {logic [3:0] a; logic b;}) u3();
    C #(struct {int a;}) c1;
    initial begin
        C #(struct {int a; real r;}) c2;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto typeOf = [&](std::string_view path) -> const Type& {
        return root.lookupName<VariableSymbol>(path).getType().getCanonicalType();
    };
    CHECK(typeOf("top.u1.x").kind == SymbolKind::UnpackedStructType);
    CHECK(typeOf("top.u2.x").kind == SymbolKind::UnpackedUnionType);
    CHECK(typeOf("top.u3.x").kind == SymbolKind::PackedStructType);
    CHECK(typeOf("top.u3.x").getBitWidth() == 5);

    auto& c1 = root.lookupName<VariableSymbol>("top.c1").getType().getCanonicalType();
    REQUIRE(c1.isClass());
    auto& v = c1.as<ClassType>().find("v")->as<ClassPropertySymbol>();
    CHECK(v.getType().getCanonicalType().kind == SymbolKind::UnpackedStructType);
}

TEST_CASE("Defparams targeting parameters in blocks and subroutines") {
    auto tree = SyntaxTree::fromText(R"(
module sub;
    initial begin : nb
        parameter BP = 1;
        logic [BP-1:0] x;
        localparam XW = $bits(x);
        begin : inner
            parameter IP = 1;
        end
    end
    task t;
        parameter TP = 1;
    endtask
    function int f;
        parameter logic [3:0] FP = 1;
        return FP;
    endfunction
    for (genvar i = 0; i < 2; i++) begin : ga
        task t2; parameter AP = 1; endtask
    end
    initial begin : nb2
        localparam LP = 1;
    end
endmodule

module top;
    sub s1(), s2();
    defparam s2.nb.BP = 5;
    defparam s2.nb.inner.IP = 6;
    defparam s2.t.TP = 7;
    defparam s2.f.FP = 8;
    defparam s2.ga[1].t2.AP = 9;
    defparam s2.nb2.LP = 10;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DefParamLocal);

    auto& root = compilation.getRoot();
    auto val = [&](std::string_view path) {
        return root.lookupName<ParameterSymbol>(path).getValue().integer().as<int>();
    };
    CHECK(val("top.s1.nb.BP") == 1);
    CHECK(val("top.s2.nb.BP") == 5);
    CHECK(val("top.s1.nb.XW") == 1);
    CHECK(val("top.s2.nb.XW") == 5);
    CHECK(val("top.s2.nb.inner.IP") == 6);
    CHECK(val("top.s2.t.TP") == 7);
    CHECK(val("top.s2.f.FP") == 8);
    CHECK(val("top.s2.ga[0].t2.AP") == 1);
    CHECK(val("top.s2.ga[1].t2.AP") == 9);
}

TEST_CASE("Defparams with instance caching") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    n n1();
    n n2();

    defparam n2.o1.p = 2;
endmodule

module n;
    o o1();
endmodule

module o;
    parameter int p = 1;
    if (p == 2) begin : blk
        $info("Hello");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("Defparams targeting interface used in port with instance caching") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    J j();
endinterface

interface J;
    parameter int p = 1;
endinterface

module m;
    I i1();
    I i2();

    n n1(i1);
    n n2(i2);

    defparam i2.j.p = 2;
endmodule

module n(I i);
    if (i.j.p == 2) begin : blk
        $info("Hello");
    end
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowHierarchicalConst;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("Real parameters differing in sign of zero with instance caching") {
    // 0.0 and -0.0 compare equal but $atan2 tells them apart,
    // so each instance needs its own body.
    auto tree = SyntaxTree::fromText(R"(
typedef struct { int i; real r; } s_t;
typedef union { real r; longint i; } u_t;

function automatic u_t make_union(real r);
    u_t u;
    u.r = r;
    return u;
endfunction

module m;
    r #(0.0) r1();
    r #(-0.0) r2();

    sr #(0.0) sr1();
    sr #(-0.0) sr2();

    arr #('{1.0, 0.0}) arr1();
    arr #('{1.0, -0.0}) arr2();

    st #('{0, 0.0}) st1();
    st #('{0, -0.0}) st2();

    q #('{0.0}) q1();
    q #('{-0.0}) q2();

    aa #('{"k": 0.0}) aa1();
    aa #('{"k": -0.0}) aa2();

    aadef #('{default: 0.0}) aadef1();
    aadef #('{default: -0.0}) aadef2();

    un #(make_union(0.0)) un1();
    un #(make_union(-0.0)) un2();
endmodule

module r #(parameter real p = 1.0);
    if ($atan2(p, -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module sr #(parameter shortreal p = 1.0);
    if ($atan2(p, -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module arr #(parameter real p[2] = '{1.0, 1.0});
    if ($atan2(p[1], -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module st #(parameter s_t p = '{0, 1.0});
    if ($atan2(p.r, -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module q #(parameter real p[$] = '{1.0});
    if ($atan2(p[0], -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module aa #(parameter real p[string] = '{"k": 1.0});
    if ($atan2(p["k"], -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module aadef #(parameter real p[string] = '{default: 1.0});
    if ($atan2(p["missing"], -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule

module un #(parameter u_t p = make_union(1.0));
    if ($atan2(p.r, -1.0) < 0.0) begin : blk
        $info("Hello");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    for (auto& d : diags)
        CHECK(d.code == diag::InfoTask);
}

TEST_CASE("Implicitly typed parameters of different sizes with instance caching") {
    // A parameter with no declared type takes the type of its value (6.20.2),
    // so the same number at two sizes makes two different parameters.
    auto tree = SyntaxTree::fromText(R"(
module m;
    n #(4'd1) n1();
    n #(8'd1) n2();
endmodule

module n #(parameter p = 1);
    if ($bits(p) == 8) begin : blk
        $info("Hello");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("NaN parameters with instance caching") {
    // A NaN does not compare equal to itself, but two instances
    // given the same NaN can still share a body.
    auto tree = SyntaxTree::fromText(R"(
module m;
    n #($bitstoreal(64'h7ff8000000000000)) n1();
    n #($bitstoreal(64'h7ff8000000000000)) n2();
    n #($bitstoreal(64'h7ff8000000000001)) n3();
endmodule

module n #(parameter real p = 1.0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<InstanceSymbol>("m.n1").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.n2").getCanonicalBody() != nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.n3").getCanonicalBody() == nullptr);
}

TEST_CASE("Multiple type parameters in declaration list regress") {
    auto tree = SyntaxTree::fromText(R"(
bit failed = 1'b0;

`define check(expr, val) \
  if (expr != val) begin \
    failed = 1'b1; \
  end

module M1 #(
  parameter type T1
);
  T1 x;

  initial begin
    `check($bits(x), $bits(integer))
    `check($bits(T1), $bits(integer))
  end

endmodule

module M2 #(
  type T1
);
  T1 x;

  initial begin
    `check($bits(x), $bits(integer))
    `check($bits(T1), $bits(integer))
  end

endmodule

module M3 #(
  parameter type T1, T2
);
  T1 x;
  T2 y = 1.23;

  initial begin
    `check($bits(x), $bits(integer))
    `check($bits(T1), $bits(integer))
    `check(y, 1.23)
  end

endmodule

module M4 #(
  type T1, T2
);
  T1 x;
  T2 y = 1.23;

  initial begin
    `check($bits(x), $bits(integer))
    `check($bits(T1), $bits(integer))
    `check(y, 1.23)
  end

endmodule

module test;

  M1 #(
    .T1 (integer)
  ) i_m1 ();

  M2 #(
    .T1 (integer)
  ) i_m2 ();

  M3 #(
    .T1 (integer),
    .T2 (real)
  ) i_m3();

  M4 #(
    .T1 (integer),
    .T2 (real)
  ) i_m4 ();

  initial begin
    #1
    if (!failed) begin
      $display("PASSED");
    end
  end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Declared initializer eval regress -- GH #1472") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int f6;
        int i6 = &f6();
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("defparam OOM regress") {
    auto tree = SyntaxTree::fromText(R"(
defparam;I d
interface I
I I I d(
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
}

TEST_CASE("$info with defparam modified args") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    defparam n.p = '{1, 2};
endmodule

module n;
    parameter int p[2] = '{0, 0};

    $info("%p", p);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("defparam target must be a parameter") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    defparam x = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DefParamTarget);
}

TEST_CASE("Body parameter missing initializer") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BodyParamNoInitializer);
}

TEST_CASE("Local parameter port missing initializer") {
    auto tree = SyntaxTree::fromText(R"(
module m #(localparam int p) ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::LocalParamNoInitializer);
}

TEST_CASE("Invalid initializer for type parameter") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type T = int) ();
endmodule

module top;
    m #(.T(1 + 1)) i();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadTypeParamExpr);
}

TEST_CASE("Type parameter missing initializer") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter type T;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BodyParamNoInitializer);
}

TEST_CASE("Package value parameter missing initializer") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    localparam x;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BodyParamNoInitializer);
}

TEST_CASE("Package type parameter missing initializer") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    localparam type T;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BodyParamNoInitializer);
}

TEST_CASE("Param alias: global parameter") {
    auto tree = SyntaxTree::fromText(R"(
        parameter int p = 1;
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PreferLocalparam);
}

TEST_CASE("Param alias: global localparam") {
    auto tree = SyntaxTree::fromText(R"(
        localparam int p = 1;
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.empty());
}

TEST_CASE("Param alias: package parameter") {
    auto tree = SyntaxTree::fromText(R"(
        package m;
            parameter int p = 1;
            parameter type tp = int;
        endpackage
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::PreferLocalparam);
    CHECK(diags[1].code == diag::PreferLocalparam);
}

TEST_CASE("Param alias: package localparam") {
    auto tree = SyntaxTree::fromText(R"(
        package m;
            localparam int p = 1;
            localparam type tp = int;
        endpackage
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.empty());
}

TEST_CASE("Param alias: generate parameter") {
    auto tree = SyntaxTree::fromText(R"(
        module m;
            if (1) begin : generated
                parameter int p = 1;
                parameter type tp = int;
            end
        endmodule
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::PreferLocalparam);
    CHECK(diags[1].code == diag::PreferLocalparam);
}

TEST_CASE("Param alias: generate localparam") {
    auto tree = SyntaxTree::fromText(R"(
        module m;
            if (1) begin : generated
                localparam int p = 1;
                localparam type tp = int;
            end
        endmodule
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.empty());
}

TEST_CASE("Param alias: module parameter") {
    auto tree = SyntaxTree::fromText(R"(
        module m;
            parameter int p = 1;
            parameter type tp = int;
        endmodule
    )");

    // This situation is fine.
    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.empty());
}

TEST_CASE("Param alias: module localparam") {
    auto tree = SyntaxTree::fromText(R"(
        module m;
            localparam int p = 1;
            localparam type tp = int;
        endmodule
    )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    REQUIRE(diags.empty());
}

TEST_CASE("Implicit param type inferred from unbased unsized literal") {
    auto tree = SyntaxTree::fromText(R"(
module sub #(P = 0, parameter signed Q = 0) ();
  if (P > 2) $error("Unexpected value for P: %d", P);
  if ($bits(P) != 1) $error("Unexpected width for P");
  if ($bits(Q) != 1 || Q != -1) $error("Unexpected value for Q");
endmodule

module top;
  sub #('1, '1) u_sub ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Defparam inside instance array elements") {
    auto tree = SyntaxTree::fromText(R"(
module leaf #(parameter W = 1);
  if (W != 8) $error("Unexpected value for W: %0d", W);
endmodule

module mid;
  leaf l ();
  defparam l.W = 8;
endmodule

module top;
  mid m [1:0] ();
  mid n [1:0][2:0] ();
  mid s ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Instance caching with types declared in parameter defaults") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    n n1();
    n n2();
    n #(2) n3();
    o o1();
    o o2();
    o #(2) o3();
endmodule

module n #(parameter int N = 1, type T = enum logic [N:0] { A } [1:0]);
    T t;
endmodule

module o #(parameter int N = 1, type T = struct { enum { B = N } y; });
    T t;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<InstanceSymbol>("m.n1").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.n2").getCanonicalBody() != nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.n3").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.o1").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.o2").getCanonicalBody() != nullptr);
    CHECK(root.lookupName<InstanceSymbol>("m.o3").getCanonicalBody() == nullptr);
}

TEST_CASE("defparam on implicitly typed parameter infers type from value -- GH #2105") {
    auto tree = SyntaxTree::fromText(R"(
module child;
    parameter mode = "short";
    parameter r = 1;
    parameter s = 4'sd3;
    parameter [3:0] fixed = 1;
    parameter signed sgn = 1;
    parameter unsigned usgn = -1;

    if ($bits(mode) != 104) $error("mode is %0d bits", $bits(mode));
    if (mode != "a_longer_mode") $error("bad mode");
endmodule

module top;
    child by_defparam ();
    defparam by_defparam.mode = "a_longer_mode";
    defparam by_defparam.r = 2.5;
    defparam by_defparam.s = 64'd5;
    defparam by_defparam.fixed = 4'd9;
    defparam by_defparam.sgn = 16'sd5;
    defparam by_defparam.usgn = 6'd5;
    child #(.mode("a_longer_mode")) by_override ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& mode = root.lookupName<ParameterSymbol>("top.by_defparam.mode");
    CHECK(mode.getType().toString() == "logic[103:0]");
    CHECK(mode.isImplicitString({}));
    CHECK(mode.getValue().integer() ==
          root.lookupName<ParameterSymbol>("top.by_override.mode").getValue().integer());

    auto& r = root.lookupName<ParameterSymbol>("top.by_defparam.r");
    CHECK(r.getType().toString() == "real");
    CHECK(r.getValue().real() == 2.5);

    auto& s = root.lookupName<ParameterSymbol>("top.by_defparam.s");
    CHECK(s.getType().toString() == "logic[63:0]");
    CHECK(s.getValue().integer() == 5);

    auto& fixed = root.lookupName<ParameterSymbol>("top.by_defparam.fixed");
    CHECK(fixed.getType().toString() == "logic[3:0]");
    CHECK(fixed.getValue().integer() == 9);

    auto& sgn = root.lookupName<ParameterSymbol>("top.by_defparam.sgn");
    CHECK(sgn.getType().toString() == "logic signed[15:0]");
    CHECK(sgn.getValue().integer() == 5);

    auto& usgn = root.lookupName<ParameterSymbol>("top.by_defparam.usgn");
    CHECK(usgn.getType().toString() == "logic[5:0]");
    CHECK(usgn.getValue().integer() == 5);
}

TEST_CASE("defparam on implicitly typed parameter with unsupported value type") {
    auto tree = SyntaxTree::fromText(R"(
module child;
    parameter p = 1;
    parameter q = 1;
    parameter int r = 1;
    localparam int x = p;
endmodule

module top;
    typedef struct { int a; } s_t;
    localparam int arr [2] = '{1, 2};
    localparam s_t s = '{a: 1};

    child c1 ();
    defparam c1.p = arr;
    defparam c1.q = s;
    defparam c1.r = 3;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DefParamImplicitType);
    CHECK(diags[1].code == diag::DefParamImplicitType);

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("top.c1.p").getValue().bad());
    CHECK(root.lookupName<ParameterSymbol>("top.c1.q").getValue().bad());
    CHECK(root.lookupName<ParameterSymbol>("top.c1.r").getValue().integer() == 3);
}

TEST_CASE("defparam with NaN value") {
    auto tree = SyntaxTree::fromText(R"(
module leaf;
    parameter real p = 1.0;
    parameter q = 1;
endmodule

module top;
    leaf a ();
    defparam a.p = $sqrt(-1.0);
    defparam a.q = $sqrt(-1.0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(std::isnan(root.lookupName<ParameterSymbol>("top.a.p").getValue().real()));
    CHECK(std::isnan(root.lookupName<ParameterSymbol>("top.a.q").getValue().real()));
}

TEST_CASE("defparam with unbounded value") {
    auto tree = SyntaxTree::fromText(R"(
module leaf;
    parameter p = 1;
    parameter int q = 1;
    if (!$isunbounded(p)) $error("p not unbounded");
    if (!$isunbounded(q)) $error("q not unbounded");

    logic clk, a, b;
    assert property (@(posedge clk) a |-> ##[1:p] b);
    assert property (@(posedge clk) a |-> ##[1:q] b);
endmodule

module top;
    leaf l ();
    defparam l.p = $;
    defparam l.q = $;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("top.l.p").getType().isUnbounded());
    CHECK(root.lookupName<ParameterSymbol>("top.l.q").getValue().isUnbounded());
}

TEST_CASE("Parameters in generate regions can be overridden") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    generate
        parameter P = 1;
        localparam L = 3;
    endgenerate
    parameter Q = 5;
endmodule

module n;
    generate parameter P = 1; endgenerate
endmodule

module o #(parameter X = 1);
    generate parameter P = 1; endgenerate
endmodule

module top;
    m #(2, 6) u();
    n v();
    defparam v.P = 7;
    o #(.X(2), .P(3)) w();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AssignedToLocalBodyParam);

    auto getParam = [&](std::string_view name) {
        return compilation.getRoot().lookupName<ParameterSymbol>(name).getValue().integer();
    };
    CHECK(getParam("top.u.P") == 2);
    CHECK(getParam("top.u.Q") == 6);
    CHECK(getParam("top.u.L") == 3);
    CHECK(getParam("top.v.P") == 7);
    CHECK(getParam("top.w.P") == 1);
}

TEST_CASE("Overriding explicit and implicit body localparams") {
    auto tree = SyntaxTree::fromText(R"(
module a; localparam q = 1; endmodule
module b #(p = 1); parameter q = 2; endmodule
module top;
    a #(.q(2)) u1();
    b #(.q(3)) u2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::AssignedToLocalPortParam);
    CHECK(diags[1].code == diag::AssignedToLocalBodyParam);
}
