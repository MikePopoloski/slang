// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/statements/LoopStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/Type.h"
#include "slang/syntax/AllSyntax.h"

TEST_CASE("Functions -- mixed param types") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function foo(int j, int b);
        input i;
        output logic [1:0] baz;
        baz = 2'(i);
        foo = i;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MixingSubroutinePortKinds);
}

TEST_CASE("Functions -- body params") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic foo;
        input i;
        output logic [1:0] baz;
        const ref int asdf;
        logic [$bits(baz) - 2:0] i;
        baz[0] = i;
        foo = i;
    endfunction

    logic [1:0] b;
    logic j;
    int q;
    initial j = foo(1, b, q);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Functions -- body params -- port merging") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef logic[31:0] foo_t;
    function automatic foo;
        input unsigned a;
        int a;
        input signed b;
        foo_t b[3];
        ref c[1:3][4:2];
        int c[1:3][1:1];
        input d[1:2];
        int d;
        input e[1:2];
        int e[1:2][3:4];
        int e;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::SignednessNoEffect);
    CHECK(diags[1].code == diag::SignednessNoEffect);
    CHECK(diags[2].code == diag::PortDeclDimensionsMismatch);
    CHECK(diags[3].code == diag::PortDeclDimensionsMismatch);
    CHECK(diags[4].code == diag::PortDeclDimensionsMismatch);
    CHECK(diags[5].code == diag::RedefinitionDifferentType);
}

TEST_CASE("Various subroutine arg styles") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    task read(int j = 0, int k, int data = 1); endtask
    initial begin
        read(,5);
        read(2,5);
        read(,5,);
        read(,5,7);
        read(1,5,2);
    end

    function void fun(int j = 1, string s = "no"); endfunction
    initial begin
        fun(.j(2), .s("yes"));
        fun(.s("yes"));
        fun(, "yes");
        fun(.j(2));
        fun(.s("yes"), .j(2));
        fun(.s(), .j());
        fun(2);
        fun();
        fun(2, .s("yes"));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Various subroutine arg errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function void fun(int j, string s = "no"); endfunction
    initial begin
        fun(.j(0), .j(1));
        fun(.j(0), "yes");
        fun(,);
        fun(.j(), .s());
    end

    function void fun2(int j, string s); endfunction
    initial begin
        fun2(1);
        fun2(.j(1));
        fun2(1, "no", 2);
        fun2(1, .s("no"), .foo(3));
        fun2(1, "no", .j(1));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::DuplicateArgAssignment);
    CHECK(diags[1].code == diag::MixingOrderedAndNamedArgs);
    CHECK(diags[2].code == diag::ArgCannotBeEmpty);
    CHECK(diags[3].code == diag::ArgCannotBeEmpty);
    CHECK(diags[4].code == diag::TooFewArguments);
    CHECK(diags[5].code == diag::UnconnectedArg);
    CHECK(diags[6].code == diag::TooManyArguments);
    CHECK(diags[7].code == diag::ArgDoesNotExist);
    CHECK(diags[8].code == diag::DuplicateArgAssignment);
}

TEST_CASE("Function declaration") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    function static logic [15:0] foo(a, int b, output logic [15:0] u, v, inout w);
        return 16'(a + b[0]);
    endfunction
endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation);
    const auto& foo = instance.body.memberAt<SubroutineSymbol>(0);
    CHECK(foo.subroutineKind == SubroutineKind::Function);
    CHECK(foo.defaultLifetime == VariableLifetime::Static);
    CHECK(foo.getReturnType().getBitWidth() == 16);
    CHECK(foo.name == "foo");

    auto args = foo.getArguments();
    REQUIRE(args.size() == 5);
    CHECK(args[0]->getType().getBitWidth() == 1);
    CHECK(args[0]->direction == ArgumentDirection::In);
    CHECK(args[1]->getType().getBitWidth() == 32);
    CHECK(args[1]->direction == ArgumentDirection::In);
    CHECK(args[2]->getType().getBitWidth() == 16);
    CHECK(args[2]->direction == ArgumentDirection::Out);
    CHECK(args[3]->getType().getBitWidth() == 16);
    CHECK(args[3]->direction == ArgumentDirection::Out);
    CHECK(args[4]->getType().getBitWidth() == 1);
    CHECK(args[4]->direction == ArgumentDirection::InOut);

    const auto& returnStmt = foo.getBody().as<ReturnStatement>();
    REQUIRE(returnStmt.kind == StatementKind::Return);
    CHECK(!returnStmt.expr->bad());
    CHECK(returnStmt.expr->type->getBitWidth() == 16);

    NO_COMPILATION_ERRORS;
}

TEST_CASE("DPI Imports") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    import "DPI-C" context \begin = function void f1(input, output logic[3:0]);
    import "asdf" function void f2();
    import "DPI" function void f3();
    import "DPI-C" function void f4(ref i);
    import "DPI-C" pure function void f5(output i);
    import "DPI-C" pure function event f6(event e);
    import "DPI-C" function byte unsigned f7();

    logic [3:0] r;
    initial f1(1, r);

    import "DPI-C" function void f8(i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::ExpectedDPISpecString);
    CHECK(diags[1].code == diag::DPISpecDisallowed);
    CHECK(diags[2].code == diag::DPIRefArg);
    CHECK(diags[3].code == diag::DPIPureReturn);
    CHECK(diags[4].code == diag::DPIPureArg);
    CHECK(diags[5].code == diag::InvalidDPIReturnType);
    CHECK(diags[6].code == diag::InvalidDPIArgType);
}

TEST_CASE("DPI integer/time return type invalid") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    import "DPI-C" function integer f1();
    import "DPI-C" function time f2();

    // Enums are small values if their base type is [H.7.3].
    typedef enum {A, B} e_int;
    typedef enum bit {C, D} e_bit;
    typedef enum integer {E, F} e_integer;
    typedef enum bit [7:0] {G, H} e_byte;
    import "DPI-C" function e_int f3();
    import "DPI-C" function e_bit f4();
    import "DPI-C" function e_integer f5();
    import "DPI-C" function e_byte f6();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::InvalidDPIReturnType);
    CHECK(diags[1].code == diag::InvalidDPIReturnType);
    CHECK(diags[2].code == diag::InvalidDPIReturnType);
    CHECK(diags[3].code == diag::InvalidDPIReturnType);
}

TEST_CASE("DPI import with unnamed formal arguments missing values") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    import "DPI-C" function void f1(input int, output logic [3:0]);
    logic [3:0] r;
    initial begin
        f1(, r);
        f1(.x(1));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::UnnamedArgCannotBeEmpty);
    CHECK(diags[1].code == diag::UnnamedUnconnectedArg);
    CHECK(diags[2].code == diag::UnnamedUnconnectedArg);
    CHECK(diags[3].code == diag::ArgDoesNotExist);
}

TEST_CASE("DPI Exports") {
    auto tree = SyntaxTree::fromText(R"(
function bar; endfunction

module m;
    int boo;
    function foo; endfunction

    export "DPI-C" \begin = function foo;
    export "DPI" function baz;
    export "DPI-C" function boo;
    export "DPI-C" task foo;
    export "DPI-C" function bar;

    function event f1; endfunction
    function int f2(event e); endfunction

    export "DPI-C" function f1;
    export "DPI-C" function f2;
    export "DPI-C" function foo;

    function automatic void f3(ref r); endfunction
    export "DPI-C" function f3;

    import "DPI-C" function void f4;
    export "DPI-C" function f4;

    function void f5; endfunction
    export "DPI-C" \0a = function f5;

    import "DPI-C" a$ = function void f6;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 12);
    CHECK(diags[0].code == diag::DPISpecDisallowed);
    CHECK(diags[1].code == diag::TypoIdentifier);
    CHECK(diags[2].code == diag::NotASubroutine);
    CHECK(diags[3].code == diag::DPIExportKindMismatch);
    CHECK(diags[4].code == diag::DPIExportDifferentScope);
    CHECK(diags[5].code == diag::InvalidDPIReturnType);
    CHECK(diags[6].code == diag::InvalidDPIArgType);
    CHECK(diags[7].code == diag::DPIExportDuplicate);
    CHECK(diags[8].code == diag::DPIRefArg);
    CHECK(diags[9].code == diag::DPIExportImportedFunc);
    CHECK(diags[10].code == diag::InvalidDPICIdentifier);
    CHECK(diags[11].code == diag::InvalidDPICIdentifier);
}

TEST_CASE("Compilation collects DPI exports") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function void f1; endfunction
    function void f2; endfunction
    export "DPI-C" function f1;
    export "DPI-C" my_f2 = function f2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto exports = compilation.getDPIExports();
    REQUIRE(exports.size() == 2);
    CHECK(exports[0].subroutine->name == "f1");
    CHECK(exports[0].cIdentifier == "f1");
    CHECK(exports[0].syntax != nullptr);
    CHECK(exports[0].syntax->name.valueText() == "f1");
    CHECK(exports[1].subroutine->name == "f2");
    CHECK(exports[1].cIdentifier == "my_f2");
    CHECK(exports[1].syntax != nullptr);
    CHECK(exports[1].syntax->c_identifier.valueText() == "my_f2");
}

TEST_CASE("Compilation collects DPI exports from each instance") {
    auto tree = SyntaxTree::fromText(R"(
module Sub #(parameter int ID = 0);
    int id;
    export "DPI-C" function read_id;
    function int read_id(); return id; endfunction
    initial id = ID;
endmodule

module Top;
    Sub #(.ID(10)) m0();
    Sub #(.ID(20)) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    // The single export directive elaborates into two distinct instances. Both
    // are valid targets, selected at call time via svSetScope, so both must be
    // reported even though they share a C identifier.
    auto exports = compilation.getDPIExports();
    REQUIRE(exports.size() == 2);
    CHECK(exports[0].subroutine->getHierarchicalPath() == "Top.m0.read_id");
    CHECK(exports[0].cIdentifier == "read_id");
    CHECK(exports[1].subroutine->getHierarchicalPath() == "Top.m1.read_id");
    CHECK(exports[1].cIdentifier == "read_id");
}

TEST_CASE("DPI signature checking") {
    auto tree = SyntaxTree::fromText(R"(
import "DPI-C" function int foo(int a, output b);

function longint bar; endfunction
export "DPI-C" foo = function bar;

import "DPI-C" foo = function longint f1;

function int f2(int a, output b); endfunction
export "DPI-C" asdf = function f2;

module m1;
    function int f3(longint a, output b); endfunction
    export "DPI-C" asdf = function f3;
endmodule

module m2;
    function int f4(longint a, output b, input c); endfunction
    export "DPI-C" asdf = function f4;
endmodule

module m3;
    function int f5(int a, input b); endfunction
    export "DPI-C" asdf = function f5;
endmodule

module m4;
    function int asdf(int a, output b); endfunction
    export "DPI-C" function asdf;

    function int blah(int a, output b); endfunction
    export "DPI-C" asdf = function blah;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::DPISignatureMismatch);
    CHECK(diags[1].code == diag::DPISignatureMismatch);
    CHECK(diags[2].code == diag::DPISignatureMismatch);
    CHECK(diags[3].code == diag::DPISignatureMismatch);
    CHECK(diags[4].code == diag::DPISignatureMismatch);
    CHECK(diags[5].code == diag::DPIExportDuplicateCId);
}

TEST_CASE("DPI signatures in uninstantiated scopes are not compared") {
    auto tree = SyntaxTree::fromText(R"(
module used;
    import "DPI-C" function void c_inc(inout int v);
    export "DPI-C" function inc;
    function void inc(inout int v); v++; endfunction
endmodule

module unused;
    import "DPI-C" function void c_inc(input int v);
    export "DPI-C" function inc;
    function void inc(input int v); endfunction

    export "DPI-C" task f;
    function void f; endfunction
endmodule

module top;
    if (0) begin : g
        import "DPI-C" function void c_dec(input int v);
    end
    import "DPI-C" function void c_dec(inout int v);

    used u();
endmodule
)");

    CompilationOptions options;
    options.topModules.emplace("top");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DPIExportKindMismatch);

    auto exports = compilation.getDPIExports();
    REQUIRE(exports.size() == 1);
    CHECK(exports[0].subroutine->getHierarchicalPath() == "top.u.inc");

    // In lint mode all scopes are uninstantiated but should still be compared.
    auto lintTree = SyntaxTree::fromText(R"(
module m;
    import "DPI-C" function void c_inc(inout int v);
    import "DPI-C" c_inc = function void c_inc2(input int v);
endmodule
)");

    CompilationOptions lintOptions;
    lintOptions.flags |= CompilationFlags::LintMode;

    Compilation lintCompilation(lintOptions);
    lintCompilation.addSyntaxTree(lintTree);

    auto& lintDiags = lintCompilation.getAllDiagnostics();
    REQUIRE(lintDiags.size() == 1);
    CHECK(lintDiags[0].code == diag::DPISignatureMismatch);
}

TEST_CASE("Non-const subroutine check failures") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    import "DPI-C" function int f1(input);
    function void g; endfunction
    task t; endtask
    function int u(output o); endfunction

    if (1) begin : asdf
        function int v; endfunction
    end

    localparam int i = f1(1);
    localparam int j = f2();
    localparam int k = f3();
    localparam int l = f4();
    localparam int m = f5();

    function int f2; g(); endfunction
    function int f3; t(); endfunction
    function int f4;
        automatic logic l;
        return u(l);
    endfunction
    function int f5; return asdf.v(); endfunction

    if (t()) begin : blk end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::ConstEvalDPINotConstant);
    CHECK(diags[1].code == diag::TaskFromFunction);
    CHECK(diags[2].code == diag::ConstEvalFunctionArgDirection);
    CHECK(diags[3].code == diag::ConstEvalFunctionInsideGenerate);
    CHECK(diags[4].code == diag::ConstEvalTaskNotConstant);
}

TEST_CASE("Void function calls inside constant functions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic void inc(int a); endfunction
    function automatic void early(int a);
        if (a != 0) return;
        $error("not reached");
    endfunction
    function automatic int g(int a); return a; endfunction
    function automatic int f(int a);
        inc(a);
        early(1);
        void'(g(a));
        return a + 1;
    endfunction

    localparam int P = f(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("m.P");
    CHECK(p.getValue().integer() == 2);
}

TEST_CASE("Subroutine ref arguments") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic void foo;
        ref int a;
        const ref int b;
        ref int c;
    endfunction

    class C;
        int b;
    endclass

    int a;
    const C c = new;
    int d[3];
    initial begin
        foo(c.b, a, d[2]);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Subroutine ref argument errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic void foo;
        ref int a;
        const ref int b;
        ref int c;
        ref int d;
        ref logic e;
    endfunction

    const int a = 1;
    localparam int b = 2;
    logic [3:0] c;

    initial begin
        foo(a, a + 2, b, c, c[0]);
    end

    function void bar;
        ref r;
    endfunction
    function void baz(ref r);
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::ConstVarToRef);
    CHECK(diags[1].code == diag::InvalidRefArg);
    CHECK(diags[2].code == diag::InvalidRefArg);
    CHECK(diags[3].code == diag::RefTypeMismatch);
    CHECK(diags[4].code == diag::InvalidRefArg);
    CHECK(diags[5].code == diag::RefArgAutomaticFunc);
    CHECK(diags[6].code == diag::RefArgAutomaticFunc);
}

TEST_CASE("Subroutine return lookup location regress") {
    auto tree = SyntaxTree::fromText(R"(
module test;
    localparam w = 8;
    function [w-1:0] copy;
        input [w-1:0] w;
        begin
            copy = w;
        end
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Default lifetimes for subroutines") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function foo; endfunction
    initial begin : baz
        int bar;
    end
endmodule

module automatic n;
    function foo; endfunction
    initial begin : baz
        int bar;
    end
endmodule

package automatic p;
    function foo; endfunction
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto func = [&](std::string_view name) {
        return root.lookupName<SubroutineSymbol>(name).defaultLifetime;
    };

    CHECK(func("m.foo") == VariableLifetime::Static);
    CHECK(func("n.foo") == VariableLifetime::Automatic);
    CHECK(func("p::foo") == VariableLifetime::Automatic);

    CHECK(root.lookupName<VariableSymbol>("m.baz.bar").lifetime == VariableLifetime::Static);

    auto& block = root.lookupName<StatementBlockSymbol>("n.baz");
    CHECK(block.memberAt<VariableSymbol>(0).lifetime == VariableLifetime::Automatic);
}

TEST_CASE("Subroutine referring to itself in return type") {
    auto tree = SyntaxTree::fromText(R"(
function foo foo;
endfunction

class A;
    extern function bar bar;
endclass

function bar A::bar;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::RecursiveDefinition);
    CHECK(diags[1].code == diag::RecursiveDefinition);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Function call cycle through a return type found via an earlier lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam p = $bits(f);
    localparam int a = f();
    function logic [a-1:0] f; return 1; endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);
    CHECK(diags[1].code == diag::RecursiveDefinition);
}

TEST_CASE("Extern interface method errors") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    extern task t1;
    extern forkjoin function int f1(int i);

    logic l;
    function void f2; endfunction

    modport m(input l);
    modport o(export f1);
endinterface

module n (I.m m);
    function void n.foo(int i, real r); endfunction
    function void m.foo(int i, real r); endfunction
    function void m.l(int i, real r); endfunction
    function void m.f2(); endfunction
    function void m.f1(); endfunction
endmodule

module p (I.o o);
endmodule

module q (I.o o);
    function int o.f1(int i); endfunction
endmodule

module top;
    I i();
    n n1(i);
    p p1(i);
    q q1(i);

    function int n1.foo(int i); endfunction

    real r;
    function int r.foo(int i); endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 11);
    CHECK(diags[0].code == diag::MissingExternImpl);
    CHECK(diags[1].code == diag::ExternFuncForkJoin);
    CHECK(diags[2].code == diag::MethodReturnMismatch);
    CHECK(diags[3].code == diag::UndeclaredIdentifier);
    CHECK(diags[4].code == diag::UnknownMember);
    CHECK(diags[5].code == diag::NotASubroutine);
    CHECK(diags[6].code == diag::IfaceMethodNotExtern);
    CHECK(diags[7].code == diag::MissingExportImpl);
    CHECK(diags[8].code == diag::DupInterfaceExternMethod);
    CHECK(diags[9].code == diag::NotAnInterfaceOrPort);
    CHECK(diags[10].code == diag::NotAnInterfaceOrPort);
}

TEST_CASE("Extern iface method for iface array") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    extern function void foo(int i, real r);
    modport m(export foo);
endinterface

module n(I.m a[3]);
    initial begin
        a[0].foo(42, 3.14);
    end

    I j [3]();

    function void a.foo(int i, real r);
    endfunction

    function void j.foo(int i, real r);
    endfunction
endmodule

module m;
    I i1 [3]();
    n n1(i1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::MissingExternImpl);
    CHECK(diags[1].code == diag::MissingExportImpl);
    CHECK(diags[2].code == diag::ExternIfaceArrayMethod);
    CHECK(diags[3].code == diag::ExternIfaceArrayMethod);
}

TEST_CASE("Missing modport export impl with modport given by connection") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    extern forkjoin task Read(input int x);
    extern forkjoin task Write(input int x);
    modport t(export Read);
    modport w(export Write);
endinterface

module m1(interface a);
endmodule

module m2(I a);
endmodule

module m3(interface a);
    task a.Read(input int x);
    endtask
endmodule

module m4(interface a);
endmodule

module m5(I.w a);
    task a.Write(input int x);
    endtask
endmodule

module top;
    I i1();
    I i2();
    m1 u1(i1.t);
    m2 u2(i1.t);
    m3 u3(i1.t);
    m4 u4(i2.w);
    m5 u5(i2.w);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::MissingExportImpl);
    CHECK(diags[1].code == diag::MissingExportImpl);
    CHECK(diags[2].code == diag::MissingExportImpl);
}

TEST_CASE("Function non-ansi port defaults are illegal") {
    auto tree = SyntaxTree::fromText(R"(
function foo;
    input a = 1;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::SubroutinePortInitializer);
}

TEST_CASE("Function arg defaults are checked") {
    auto tree = SyntaxTree::fromText(R"(
function automatic foo(input a = baz, ref int b = 2);
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::InvalidRefArg);
}

TEST_CASE("Used-before-declared with function return types regress -- GH #1662") {
    auto tree = SyntaxTree::fromText(R"(
module top;

localparam K = 4;
bit[31:0] inp = 128;
bit [K-1:0] out;

function automatic bit [K-1:0] f;
    input bit [31:0] K;

    $display("f: K=%d", K);
    f = 12;
endfunction

initial
begin
    out = f(inp);
    $display("inp=%d, out=%d", inp, out);
end

endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Function unknown arg direction regress") {
    auto tree = SyntaxTree::fromText(R"(
function,(*;*)output
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Just check no crash.
    compilation.getAllDiagnostics();
}

TEST_CASE("Method return type does not match prototype") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    extern function int f();
endclass

function void C::f();
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MethodReturnMismatch);
}

TEST_CASE("Expected subroutine port with net header") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function void f;
        input wire x;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ExpectedFunctionPort);
}

TEST_CASE("Implicit return var lifetime matches subroutine -- GH #2079") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function [3:0] f1(input [3:0] value);
        f1 = value;
    endfunction

    function automatic [3:0] f2(input [3:0] value);
        f2 = value;
    endfunction
endmodule

class C;
    function int f3;
        return 1;
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& m = root.lookupName<InstanceSymbol>("m").body;
    auto& f1 = m.find<SubroutineSymbol>("f1");
    REQUIRE(f1.returnValVar);
    CHECK(f1.returnValVar->lifetime == VariableLifetime::Static);

    auto& f2 = m.find<SubroutineSymbol>("f2");
    REQUIRE(f2.returnValVar);
    CHECK(f2.returnValVar->lifetime == VariableLifetime::Automatic);

    auto& f3 =
        compilation.getRoot().compilationUnits[0]->find<ClassType>("C").find<SubroutineSymbol>(
            "f3");
    REQUIRE(f3.returnValVar);
    CHECK(f3.returnValVar->lifetime == VariableLifetime::Automatic);
}

TEST_CASE("Subroutines in generate blocks inherit default lifetime -- GH #2144") {
    auto tree = SyntaxTree::fromText(R"(
module automatic m;
    if (1) begin : g1
        function int f; int n = 0; return n; endfunction
        if (1) begin : g2
            task t; endtask
        end
    end
    for (genvar i = 0; i < 2; i++) begin : g3
        function int f; int n = 0; return n; endfunction
    end
    case (1)
        1: begin : g4
            function int f; int n = 0; return n; endfunction
        end
    endcase
endmodule

interface automatic i;
    if (1) begin : g
        function int f; int n = 0; return n; endfunction
    end
endinterface

program automatic p;
    if (1) begin : g
        function int f; int n = 0; return n; endfunction
    end
endprogram

module s;
    if (1) begin : g
        function int f; return 0; endfunction
    end
    i i1();
    p p1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto lifetime = [&](std::string_view name) {
        return root.lookupName<SubroutineSymbol>(name).defaultLifetime;
    };

    CHECK(lifetime("m.g1.f") == VariableLifetime::Automatic);
    CHECK(lifetime("m.g1.g2.t") == VariableLifetime::Automatic);
    CHECK(lifetime("m.g3[0].f") == VariableLifetime::Automatic);
    CHECK(lifetime("m.g3[1].f") == VariableLifetime::Automatic);
    CHECK(lifetime("m.g4.f") == VariableLifetime::Automatic);
    CHECK(lifetime("s.i1.g.f") == VariableLifetime::Automatic);
    CHECK(lifetime("s.p1.g.f") == VariableLifetime::Automatic);
    CHECK(lifetime("s.g.f") == VariableLifetime::Static);
}

TEST_CASE("DPI signature mismatch between packed and unpacked open arrays") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    import "DPI-C" function void f(input bit [] a);
endpackage

package p2;
    import "DPI-C" function void f(input bit a[]);
endpackage

module top;
    bit arr[2];
    initial begin
        p1::f(1);
        p2::f(arr);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DPISignatureMismatch);
}

TEST_CASE("Function implicit return variable in ANSI port list") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef struct packed {
        logic [7:0] data;
        logic [3:0] tag;
    } s_t;

    function automatic s_t fn_ansi(input logic [$bits(fn_ansi.data)-1:0] d);
        fn_ansi = '0;
        fn_ansi.data = d;
    endfunction

    function automatic logic [11:0] fn_vec(input logic [$bits(fn_vec)-1:0] d);
        fn_vec = d;
    endfunction

    function automatic s_t fn_non_ansi;
        input logic [$bits(fn_non_ansi.data)-1:0] d;
        fn_non_ansi = '0;
        fn_non_ansi.data = d;
    endfunction
endpackage

class C;
    typedef struct packed { logic [5:0] x; } c_t;
    function c_t m_ansi(input logic [$bits(m_ansi.x)-1:0] d);
        m_ansi.x = d;
    endfunction
endclass

module top;
    localparam int W1 = $bits(p::fn_ansi(8'hA5));
    localparam int W2 = $bits(p::fn_vec(12'h123));
    localparam int W3 = $bits(p::fn_non_ansi(8'h5A));
    localparam p::s_t R1 = p::fn_ansi(8'hA5);
    C c;
    initial begin
        c = new;
        void'(c.m_ansi(6'h1F));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    CHECK(top.find<ParameterSymbol>("W1").getValue().integer() == 12);
    CHECK(top.find<ParameterSymbol>("W2").getValue().integer() == 12);
    CHECK(top.find<ParameterSymbol>("W3").getValue().integer() == 12);
    CHECK(top.find<ParameterSymbol>("R1").getValue().integer() == 0xA50);
}

TEST_CASE("Function implicit return variable in ANSI port list -- error cases") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    function automatic logic [$bits(bad_ret)-1:0] bad_ret(input int a);
        return a;
    endfunction

    function automatic void bad_void(input logic [$bits(bad_void)-1:0] d);
    endfunction

    function automatic int bad_dup(input int bad_dup);
        return bad_dup;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::RecursiveDefinition);
    CHECK(diags[1].code == diag::TooFewArguments);
    CHECK(diags[2].code == diag::Redefinition);
    REQUIRE(diags[2].notes.size() == 1);
    CHECK(diags[2].notes[0].code == diag::NotePreviousDefinition);
    CHECK(diags[2].location > diags[2].notes[0].location);
}

TEST_CASE("Constant function rules apply to untaken branches") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int g = 1;
    function int nc(int a); return a + g; endfunction

    function automatic int f1(int a); if (a > 5) return a + g; return a; endfunction
    function automatic int f2(int a); if (a > 5) return a + m.g; return a; endfunction
    function automatic int f3(int a); if (a > 5) return nc(a); return a; endfunction
    function automatic int f4(int a); if (a > 5) g = a; return a; endfunction

    // Allowed: parameters, locals, system calls, ignored system tasks,
    // recursion, and default values bound in the callee.
    localparam int L = 2;
    function automatic int fact(int n); return n <= 1 ? 1 : n * fact(n - 1); endfunction
    function automatic int dflt(int a, int b = a + 1); return a + b; endfunction
    function automatic int ok(int a);
        int sum = L;
        for (int i = 0; i < 2; i++) sum += i;
        if (a > 5) begin
            $display("%0d", g);
            sum += $bits(g) + fact(a) + dflt(a);
        end
        return sum;
    endfunction

    localparam int p1 = f1(1);
    localparam int p2 = f2(1);
    localparam int p3 = f3(1);
    localparam int p4 = f4(1);
    localparam int p5 = ok(1);

    // Calls that don't need to be constant are still evaluated where possible.
    wire [31:0] w = f1(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[1].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[2].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[3].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);

    // The problem in nc (reached from f3) is reported with
    // a note for the call to nc and one for the call to f3.
    REQUIRE(diags[0].notes.size() == 3);
    CHECK(diags[0].notes[0].code == diag::NoteInCallTo);
    CHECK(diags[0].notes[1].code == diag::NoteInCallTo);
    CHECK(diags[0].notes[2].code == diag::NoteDeclarationHere);

    auto& w = compilation.getRoot().lookupName<NetSymbol>("m.w");
    CHECK(w.getInitializer()->getConstant() == nullptr);
}

TEST_CASE("Operands skipped by short-circuiting must still be constant") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic v;
    localparam int p1 = 1 || v;
    localparam int p2 = 0 && v;
    localparam int p3 = 0 -> v;
    localparam int p4 = 1 ? 2 : v;
    localparam int p5 = 0 ? v : 2;
    localparam int p6 = 1 || 0;
    localparam int p7 = 0 ? 1 : 2;

    // Conditions after a false one are skipped, as are branches guarded by patterns.
    localparam int p8 = 0 &&& v ? 1 : 2;
    localparam int p9 = 3 matches 3 ? 1 : v;
    localparam int p10 = 3 matches .x ? x : 2;

    for (genvar i = 0; i < 2 && (i < 10 || v); i++) begin : g end

    // Expressions that don't need to be constant are fine.
    wire w = 1 || v;
    always_comb if (0 && v) begin end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    for (auto& diag : diags)
        CHECK(diag.code == diag::ConstEvalNonConstVariable);

    auto& p10 = compilation.getRoot().lookupName<ParameterSymbol>("m.p10");
    CHECK(p10.getValue().integer() == 3);
}

TEST_CASE("Constant function checks of mutually recursive functions don't depend on order") {
    // fb is checked while fa is on the stack, so fb can't be marked clean until
    // fa is. The first wire only evaluates fa speculatively, which shouldn't hide
    // the error from the later required call to fb.
    auto tree = SyntaxTree::fromText(R"(
module m;
    int g;
    function automatic int fa(int n); if (n > 100) return fb(n); if (n > 200) return g; return n; endfunction
    function automatic int fb(int n); if (n > 1000) return fa(n); return fc(n); endfunction
    function automatic int fc(int n); if (n > 1000) return fb(n); return n; endfunction
    wire [31:0] w = fa(1);
    localparam int q = fc(1);

    // A clean recursive cycle is fine no matter which function is called first.
    function automatic int ca(int n); if (n > 1) return cb(n - 1); return n; endfunction
    function automatic int cb(int n); if (n > 1) return ca(n - 1); return cc(n); endfunction
    function automatic int cc(int n); if (n > 1) return cb(n - 1); return n; endfunction
    localparam int r1 = ca(5);
    localparam int r2 = cc(1);
    localparam int r3 = cb(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
}

TEST_CASE("Constant function rules apply to default values of calls that aren't executed") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int g;
    function automatic int inner(int a, int b = g); return a + b; endfunction
    function automatic int outer(int a); if (a > 5) return inner(a); return a; endfunction
    function automatic int outer2(int a); if (a > 5) return inner(a, 1); return a; endfunction
    localparam int p1 = outer(1);
    localparam int p2 = outer2(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    REQUIRE(diags[0].notes.size() == 3);
    CHECK(diags[0].notes[0].code == diag::NoteInCallTo);
    CHECK(diags[0].notes[1].code == diag::NoteInCallTo);
}

TEST_CASE("Constant function rules apply to default values of the outermost call") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int g;
    function automatic int h(int x); if (x > 5) return g; return x; endfunction
    function automatic int d1(int a, int b = h(a)); return a + b; endfunction
    function automatic int d2(int a, int b = (a > 5 ? g : 0)); return a + b; endfunction
    localparam int p1 = d1(1);
    localparam int p2 = d2(1);
    localparam int p3 = d2(1, 2);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[1].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);

    auto& p3 = compilation.getRoot().lookupName<ParameterSymbol>("m.p3");
    CHECK(p3.getValue().integer() == 3);
}

TEST_CASE("Constant function call and value rules apply to untaken branches") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    int x;
    function int get(); return x; endfunction
endclass

module m;
    import "DPI-C" function int dpi(int a);
    function automatic int outArg(int a, output int b); b = a; return a; endfunction

    function automatic int f1(int a); if (a > 5) return dpi(a); return a; endfunction
    function automatic int f2(int a); int t; if (a > 5) return outArg(a, t); return a; endfunction
    function automatic int f3(int a); if (a > 5) return $random; return a; endfunction
    function automatic int f4(int a); C c; if (a > 5) c = null; return a; endfunction
    function automatic int f5(int a); C c; if (a > 5) return c.get(); return a; endfunction
    specify specparam sp = 1; endspecify
    function automatic int f6(int a); if (a > 5) return sp; return a; endfunction

    localparam int p1 = f1(1);
    localparam int p2 = f2(1);
    localparam int p3 = f3(1);
    localparam int p4 = f4(1);
    localparam int p5 = f5(1);
    localparam int p6 = f6(1);
    localparam int p7 = f7(1);
    localparam int p8 = 1 || sp;
    localparam int LATE = 3;
    function automatic int f7(int a); if (a > 5) return LATE; return a; endfunction

    // The parameter is declared before this call, and system
    // tasks are ignored, so these are fine.
    localparam int ok1 = f7(1);
    function automatic int f8(int a); if (a > 5) $display("%0d", a); return a; endfunction
    localparam int ok2 = f8(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::ConstEvalDPINotConstant);
    CHECK(diags[1].code == diag::ConstEvalFunctionArgDirection);
    CHECK(diags[2].code == diag::SysFuncNotConst);
    CHECK(diags[3].code == diag::ConstEvalClassType);
    CHECK(diags[4].code == diag::ConstEvalClassType);
    CHECK(diags[5].code == diag::SpecparamInConstant);
    CHECK(diags[6].code == diag::SpecparamInConstant);
    CHECK(diags[7].code == diag::ConstEvalIdUsedInCEBeforeDecl);

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("m.ok1").getValue().integer() == 1);
    CHECK(root.lookupName<ParameterSymbol>("m.ok2").getValue().integer() == 1);
}

TEST_CASE("Constant function rules in unexecuted code: system calls, statements, caching") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    function int get(); return 1; endfunction
endclass

module m;
    int v;
    int g;
    event e;
    localparam int U[3] = '{1, 2, 3};

    // Evaluated speculatively first, as the condition of a conditional
    // operator, within an array method's 'with' clause.
    function automatic int f1(int a); if (a > 5) return a + g; return a; endfunction
    localparam int p1 = (U.sum() with (f1(item))) != 0 ? 1 : 2;

    // Arguments of system calls that are evaluated.
    function automatic int f2(int a); if (a > 5) return $signed(v); return a; endfunction
    localparam int p2 = f2(1);
    localparam bit p3 = 1'b1 || $clog2(v) != 0;

    // Statements that always fail evaluation.
    function automatic int f4(int a); if (a > 5) -> e; return a; endfunction
    localparam int p4 = f4(1);
    function automatic int f5(int a); if (a > 5) fork g = 1; join_none return a; endfunction
    localparam int p5 = f5(1);
    function automatic int f6(int a); if (a > 5) g <= 1; return a; endfunction
    localparam int p6 = f6(1);

    // A call through a class handle returned by a function.
    function automatic C mk(); return null; endfunction
    localparam int p7 = mk().get();

    // Built-in methods can be called on local variables, unevaluated arguments
    // aren't checked, and system tasks are ignored even where they are
    // implemented as functions.
    function automatic int ok(int a);
        int q[$]; int aa[int]; int k;
        if (a > 5) begin
            q.shuffle();
            void'(aa.first(k));
            $fflush;
            return $bits(v);
        end
        return a;
    endfunction
    localparam int ok1 = ok(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[1].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[2].code == diag::ConstEvalNonConstVariable);
    CHECK(diags[3].code == diag::ConstEvalTimedStmtNotConst);
    CHECK(diags[4].code == diag::ConstEvalParallelBlockNotConst);
    CHECK(diags[5].code == diag::ConstEvalTimedStmtNotConst);
    CHECK(diags[6].code == diag::ConstEvalClassType);

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("m.ok1").getValue().integer() == 1);
}

TEST_CASE("Constant function rules in unexecuted code: members of locals, bodies being bound") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int q[$]; int aa[int]; } s_t;
    function automatic int f1(int n);
        s_t s[2]; int k;
        if (n > 100) begin
            void'(s[0].aa.first(k));
            s[1].q.shuffle();
        end
        return n;
    endfunction
    localparam int P1 = f1(1);

    // f's body is being bound when g(4) is evaluated, so f can't be checked
    // then. That shouldn't cache g as clean for the call from P2.
    int state;
    function automatic int g(int n);
        if (n > 100) return f(n);
        return n;
    endfunction
    function automatic int f(int n);
        int x[g(4)];
        x[0] = state;
        return x[0];
    endfunction
    localparam int P2 = g(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
}

TEST_CASE("Constant function rules in unexecuted code: long call chains") {
    std::string text = "module m;\n";
    for (int i = 0; i < 1000; i++) {
        text += fmt::format("function automatic int f{}(int a); if (a > 5) return f{}(a); "
                            "return a; endfunction\n",
                            i, i + 1);
    }
    text += "function automatic int f1000(int a); return a; endfunction\n";
    text += "localparam int P = f0(1);\nendmodule\n";

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(text));
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Functions reached only from unexecuted code can't use the parameter being computed") {
    // Checking f (called from g) needs P while P is being computed. That's a
    // cycle even though the call to f never runs; other tools agree [13.4.3].
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int g(int n);
        if (n > 100) return f(n);
        return n;
    endfunction
    localparam int P = g(4);
    typedef logic [P-1:0] t;
    function automatic int f(int n);
        t x;
        x = t'(n);
        return int'(x);
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalParamCycle);
}

TEST_CASE("Constant function checks for calls bound in another scope") {
    // The calls are checked from where the let and sequence were declared.
    auto check = [](std::string_view decl, std::string_view use) {
        auto tree = SyntaxTree::fromText(fmt::format(R"(
module m(input clk, a, b);
    int v;
    {}
    {}
    function automatic int f(int n);
        return v;
    endfunction
endmodule
)",
                                                     decl, use));

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
        return diags[0].notes;
    };

    check("let L(x) = 1 ? x : f(x);", "localparam int P = L(3);");

    // The diagnostic from the sequence still says where it was expanded.
    auto notes = check("sequence s(int n); a ##n b; endsequence",
                       "assert property (@(posedge clk) s(1 ? 2 : f(1)));");
    REQUIRE(!notes.empty());
    CHECK(notes.back().code == diag::NoteWhileExpanding);
}

TEST_CASE("Replication count probe ignores violations in unexecuted code") {
    // f isn't a constant function, so strictly the first replication should be
    // a string replication and the second an error. The probe that decides
    // ignores violations in the untaken branch though, so both are treated as
    // constant replications.
    auto tree = SyntaxTree::fromText(R"(
module m;
    int v;
    function automatic int f(int n);
        return v;
    endfunction
    localparam int P = {(1 ? 2 : f(1)) {1'b1}};
    initial begin
        string s;
        s = {(1 ? 2 : f(1)) {"ab"}};
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Replication count probe with functions that need the parameter being computed") {
    // Checking f's body needs P, which is being computed.
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int P = {(1 ? 2 : f(1)) {1'b1}};
    function automatic int f(int n);
        logic [P:0] x;
        x = '0;
        return n;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalParamCycle);
}

TEST_CASE("Replication count probe inside a recursive function") {
    // h's body is still being bound, so it can't be checked from there;
    // the outermost call checks it instead.
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic logic [15:0] h(int n);
        logic [15:0] y;
        y = {(1 ? 2 : h(0)) {"a"}};
        return y;
    endfunction
    localparam logic [15:0] Q = h(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Replication with a runtime count ignores functions it skips") {
    // The count isn't constant because of n, so this is a string replication
    // and f's body doesn't need to follow the constant function rules.
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter bit P = 1);
    int v, n;
    initial begin
        string s;
        s = {(P ? n : f(1)) {"ab"}};
        s = {((1 ? 2 : f(1)) + n) {"ab"}};
    end
    function automatic int f(int k); return v; endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Constant function checks in uninstantiated generate blocks") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter bit EN = 0);
    int v;
    let L(x) = 1 ? x : f(x);
    if (EN) begin : g
        localparam int P = L(3);
    end
    function automatic int f(int n); return v; endfunction
endmodule

module top;
    m #(1) u1();
    m #(0) u2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalFunctionIdentifiersMustBeLocal);
    CHECK(diags[0].symbol);
    CHECK(diags[0].symbol->getHierarchicalPath() == "top.u1");
}
