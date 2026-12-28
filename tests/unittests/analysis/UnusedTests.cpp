// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "AnalysisTests.h"

#include "slang/analysis/AnalysisManager.h"

using namespace slang::analysis;

Diagnostics analyze(const std::string& text, Compilation& compilation) {
    auto tree = SyntaxTree::fromText(text);
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics();
    compilation.freeze();

    AnalysisOptions options;
    options.flags = AnalysisFlags::CheckUnused;

    AnalysisManager analysisManager(options);
    analysisManager.analyze(compilation);

    diags.append_range(analysisManager.getDiagnostics());
    return diags;
}

TEST_CASE("Inout ports are treated as readers and writers") {
    auto& text = R"(
module m(inout wire a);
    wire local_a;
    pullup(local_a);
    tranif1(a, local_a, 1'b1);
endmodule

module top;
    wire a;
    m m1(.*);
    m m2(.*);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Unused var checking intersected with generic classes -- GH #1142") {
    auto& text = R"(
class A #(type T);
endclass

class B #(type T);
    task get((* unused *) output T t);
    endtask
endclass

class C #(type T = int);
    B #(T) b;
    (* unused *) typedef A #(C) unused;

    task test();
        T t;
        forever begin
            b.get(t);
            process(t);
        end
    endtask

    function void process((* unused *) T t);
    endfunction
endclass

module top;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Diagnose unused modules / interfaces") {
    auto& text = R"(
interface I;
endinterface

interface J;
endinterface

module bar (I i);
endmodule

module top;
endmodule

module top2({a[1:0], a[3:2]});
    ref int a;
endmodule

module top3(ref int a);
    assign a = 1;
endmodule
)";

    CompilationOptions options;
    options.flags = CompilationFlags::None;

    Compilation compilation(options);
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::TopModuleIfacePort);
    CHECK(diags[1].code == diag::TopModuleUnnamedRefPort);
    CHECK(diags[2].code == diag::TopModuleRefPort);
    CHECK(diags[3].code == diag::UnusedDefinition);
}

TEST_CASE("Unused nets and vars") {
    auto& text = R"(
module m #(int foo)(input baz, output bar);
    int i;
    if (foo > 1) begin : blk assign i = 0; end

    int x = 1;
    int z;
    int y = x + z;

    wire j = 1;
    wire k;
    wire l = k;
    wire m;

    assign m = 1;
endmodule

module n(ref boz, inout buz, inout biz, inout bxz);
    assign biz = 1;
    (* maybe_unused *) logic n = bxz;
endmodule

module o(ref .a(boz), inout .b(buz), inout .c(biz), inout .d(bxz));
    int boz;
    wire buz,biz,bxz;

    assign biz = 1;
    (* maybe_unused *) logic n = bxz;
endmodule

module top;
    logic baz,bar;
    m #(1) m1(.*);
    m #(2) m2(bar, baz);
    m #(3) m3(a, b);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    diags = diags.filter({diag::StaticInitOrder, diag::StaticInitValue, diag::ImplicitNet});
    REQUIRE(diags.size() == 19);
    CHECK(diags[0].code == diag::UnusedPort);
    CHECK(diags[1].code == diag::UndrivenPort);
    CHECK(diags[2].code == diag::UnusedButSetVariable);
    CHECK(diags[3].code == diag::UnassignedVariable);
    CHECK(diags[4].code == diag::UnusedVariable);
    CHECK(diags[5].code == diag::UnusedNet);
    CHECK(diags[6].code == diag::UndrivenNet);
    CHECK(diags[7].code == diag::UnusedNet);
    CHECK(diags[8].code == diag::UnusedButSetNet);
    CHECK(diags[9].code == diag::UnusedPort);
    CHECK(diags[10].code == diag::UnusedPort);
    CHECK(diags[11].code == diag::UnusedButSetPort);
    CHECK(diags[12].code == diag::UndrivenPort);
    CHECK(diags[13].code == diag::UnusedPort);
    CHECK(diags[14].code == diag::UnusedPort);
    CHECK(diags[15].code == diag::UnusedButSetPort);
    CHECK(diags[16].code == diag::UndrivenPort);
    CHECK(diags[17].code == diag::UnusedImplicitNet);
    CHECK(diags[18].code == diag::UnusedImplicitNet);
}

TEST_CASE("Unused nets and vars false positives regress") {
    auto& text = R"(
interface I(input clk);
    logic baz;
    modport m(input clk, baz);
    modport n(output baz);
endinterface

module i_reader(I.m intf, output logic obs);
    assign obs = intf.clk & intf.baz;
endmodule

module i_writer(I.n intf);
    assign intf.baz = 1'b0;
endmodule

module m(output v);
    wire clk = 1;
    I i(clk);
    logic rd_obs;
    i_reader ir(i, rd_obs);
    i_writer iw(i);
    initial $display(rd_obs);

    int x,z;
    if (0) begin : blk1
        assign x = 1;
        always_ff @(posedge clk) v <= x;

        assign z = 1;
    end
    else begin : blk2
        assign z = 1;
    end

    wire integer y = z;
    initial $dumpvars(m.y);

    event e[4];
    initial begin
       for (int i = 0; i < 4; i++) begin
           ->e[i];
       end
       @ e[0] begin end
    end

    initial begin
        int b[$];
        static int q = 1;
        string s1;
        s1.itoa(q);
        b.push_back(1);
    end
endmodule

(* unused *) module n #(parameter int i)(input x, output y, output z);
    logic [i-1:0] a = 1;
    assign y = a[x];
endmodule

package p;
    (* unused *) int i;
endpackage

module q(
    output logic [7:0] lhs,
    input  logic [7:0] rhs,
    input  logic [2:0] lhs_lsb,
    input  logic [2:0] rhs_lsb
);
   always_comb begin
       lhs = 0;
       lhs[lhs_lsb +: 2] = rhs[rhs_lsb +: 2];
   end

   wire w, x;
   tranif1(w, x, 1'b1);
endmodule

class C;
    extern function int foo(int a);
    virtual function bar(int b);
        int c[$];
        c.push_back(1);
        return 0;
    endfunction
endclass

function int C::foo(int a);
    return a;
endfunction

(*unused*) import "DPI-C" function void dpi_func(int i);

class D;
    (*maybe_unused*) int s1[$];
    (*maybe_unused*) int s2[int];
    function void f();
        int i = 0;
        foreach (s2[j]) begin
            int k = j * 4;
            s1[i++] = k;
        end
    endfunction
endclass

module s;
    C c = new;
    D d = new;
    initial begin
        void'(c.bar(0));
        void'(c.foo(0));
        d.f();
    end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("No unused warning for error typed value") {
    auto& text = R"(
module m;
    missing_type unused;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].isError());
}

TEST_CASE("Unused diagnostics cover the symbol name") {
    auto& text = R"(
module m;
    int unused_name;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedVariable);
    REQUIRE(diags[0].ranges.size() == 1);

    auto range = diags[0].ranges[0];
    auto sm = compilation.getSourceManager();
    CHECK(range.end() - range.start() == 11);
    CHECK(sm->getColumnNumber(range.start()) == 9);
    CHECK(sm->getColumnNumber(range.end()) == 20);
}

TEST_CASE("Unused definition inside macro expansion uses point diagnostic") {
    auto libTree = SyntaxTree::fromText(R"(
`define DEFINE_UNUSED_DEF module unused_from_macro; endmodule
`DEFINE_UNUSED_DEF
)");
    libTree->isLibraryUnit = true;

    auto userTree = SyntaxTree::fromText(R"(
module top;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(libTree);
    compilation.addSyntaxTree(userTree);

    auto diags = compilation.getAllDiagnostics();
    compilation.freeze();

    AnalysisOptions options;
    options.flags = AnalysisFlags::CheckUnused;
    AnalysisManager analysisManager(options);
    analysisManager.analyze(compilation);

    diags.append_range(analysisManager.getDiagnostics());
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedDefinition);
    REQUIRE(diags[0].args.size() == 1);
    CHECK(std::get<std::string>(diags[0].args[0]) == "module");
    CHECK(compilation.getSourceManager()->isMacroLoc(diags[0].location));
    CHECK(diags[0].ranges.empty());
}

TEST_CASE("Undriven net via unused modport writer") {
    auto& text = R"(
interface status_if;
    wire status;
    modport reader(input status);
    modport writer(output status);
endinterface

module status_consumer(status_if.reader intf, output wire observed_status);
    assign observed_status = intf.status;
endmodule

module top;
    status_if intf();
    wire observed_status;
    status_consumer u(.intf(intf), .observed_status(observed_status));
    initial $display(observed_status);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndrivenNet);
}

TEST_CASE("Explicit modport output does not mask unused variable") {
    auto& text = R"(
interface I;
    logic a;
    modport m(output .x(a));
endinterface

module top;
    I i();
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedVariable);
}

TEST_CASE("Modport facade forwards reads and writes to underlying signal") {
    auto& text = R"(
interface I;
    wire a;
    modport m(inout a);
endinterface

module user(I.m iface, output wire b);
    assign iface.a = 1'b1;
    assign b = iface.a;
endmodule

module top;
    I i();
    wire b;
    user u(i, b);
    initial $display(b);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Ref args are considered used") {
    auto& text = R"(
class C;
    function void f1(ref bit [3:0] a);
        a = 4'hF;
    endfunction

    function int unsigned f2();
        bit [3:0] a;
        f1(a);
        return 0;
    endfunction
endclass

module top;
    C c = new;
    initial void'(c.f2());
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("'unused' warnings with clock vars") {
    auto& text = R"(
interface I;
    logic clk;
    logic a;

    clocking cb @(posedge clk);
        input a;
    endclocking
endinterface

class TB;
    (* unused *) virtual I intf;
    (* unused *) task run();
        @(intf.cb);
        if (intf.cb.a) begin
            $display("error!");
        end
    endtask
endclass

module M(
    input logic clk,
    output logic a
);
   always_ff @(posedge clk) begin
       a <= 1'b1;
   end
endmodule

module top;
    logic a;
    logic clk;
    I i();

    M m(.*);

    assign i.clk = clk;
    assign i.a = a;

    initial begin
        clk = 0;
        forever begin
            #1ns;
            clk = ~clk;
        end
    end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("'unassigned' warnings with clockvar outputs") {
    auto& text = R"(
interface I;
    logic clk;
    logic a;

    clocking cb_driver @(posedge clk);
        output a;
    endclocking
endinterface

class C;
    virtual I i;
    task drive();
        @(i.cb_driver);
        i.cb_driver.a <= 1'b0;
    endtask

    (*unused*) logic q = i.a;
endclass

module top;
   I i();
   C c;
   initial begin
       i.clk = 0;
       forever begin
           #1ns i.clk = ~i.clk;
       end
   end
   initial begin
       c = new();
       c.i = i;
       c.drive();
   end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Unused function args") {
    auto& text = R"(
(*unused*) function foo(input x, output y);
    y = 1;
    return 0;
endfunction

module m;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedArgument);
}

TEST_CASE("System function args count as outputs") {
    auto& text = R"(
class C;
    (* maybe_unused *) function bit f();
        bit a;
        int rc = std::randomize(a);
        assert(rc != 0);
        return a;
    endfunction
endclass

module m;
    string a = "foo", s = "a 3";
    int b = 0;
    enum { A, B } e;
    initial begin
        $cast(e, e);
        void'($sscanf(s, "%s %d", a, b));
    end

    (* unused *) int q = b + a.len;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Class handle access 'unused' warnings") {
    auto& text = R"(
class A;
    int i;
endclass

class C;
    task t1(A a);
        if (a.i != 3)
            a.i = 3;
    endtask

    task t2(A a);
        A a1 = a;
        a1.i = 3;
    endtask
endclass

module m;
    A a = new;
    C c = new;
    initial begin
        c.t1(a);
        c.t2(a);
    end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Virtual interface handle access 'unused' warnings") {
    auto& text = R"(
interface I;
    logic clk;
endinterface

class C;
    event sys_clk;

    virtual I i;
    function virtual I get_intf();
        return i;
    endfunction

    task t();
        virtual I intf = get_intf();
        @(intf.clk);
        ->sys_clk;
    endtask
endclass

module top;
    I intf();
    C c = new;
    initial begin
        intf.clk = 0;
        c.i = intf;
        c.t();
        forever begin
            #1ns;
            intf.clk = ~intf.clk;
        end
    end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Exclude 'unused' warnings based on attributes, underscore name") {
    auto& text = R"(
module m;
    int _;
    (* maybe_unused *) int foo;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Unused parameters") {
    auto& text = R"(
module m #(parameter p = 1, q = 2, parameter type t = int, u = real);
    (* unused *) u r = 3.14;
    (* unused *) int i = q;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UnusedParameter);
    CHECK(diags[1].code == diag::UnusedTypeParameter);
}

TEST_CASE("Unused typedefs") {
    auto& text = R"(
class C;
    parameter p = 1;
endclass

module m;
    typedef struct { int a, b; } asdf;
    typedef enum { A, B } foo;

    (* unused *) foo f = A;

    typedef C D;
    (* unused *) parameter p = D::p;

    typedef enum { E, F } bar;

    (* unused *) parameter q = E;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation).filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedTypedef);
}

TEST_CASE("Covergroups and class handles are 'used' if constructed") {
    auto& text = R"(
interface I;
    logic a = 1;
    covergroup cg;
        a: coverpoint a;
    endgroup

    cg cov = new();
endinterface

class C;
    function new; $display("Hello!"); endfunction
endclass

module m;
    I i();
    C c1 = new;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Unused genvars") {
    auto& text = R"(
module m;
    genvar g;
    genvar h;
    for (g = 0; g < 3; g++) begin : blk end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedGenvar);
}

TEST_CASE("Unused assertion decls") {
    auto& text = R"(
module m(input clk);
    sequence s1; 1; endsequence
    property p1; 1; endproperty
    let l1 = 1;

    sequence s2; 1; endsequence
    property p2; 1; endproperty
    let l2 = 1;

    assert property (@(posedge clk) s2);
    assert property (@(posedge clk) p2);
    (* unused *) int i = l2();
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UnusedAssertionDecl);
    CHECK(diags[1].code == diag::UnusedAssertionDecl);
    CHECK(diags[2].code == diag::UnusedAssertionDecl);
}

TEST_CASE("Instantiated checker isn't an unused assertion decl") {
    auto& text = R"(
checker chk(logic a);
    x: assert #0 (a);
endchecker
module top;
    logic a = 1;
    chk ch(a);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK(diags.empty());
}

TEST_CASE("Output port driven by a net declaration assignment") {
    auto& text = R"(
module m(o, i);
    output o;
    input i;
    wire o = i;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK(diags.empty());
}

TEST_CASE("Unused imports") {
    auto& text = R"(
package p;
    int a;
endpackage

module m;
    import p::a;
    import p::*;
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UnusedPackageVar);
    CHECK(diags[1].code == diag::UnusedImport);
    CHECK(diags[2].code == diag::UnusedWildcardImport);
}

TEST_CASE("Not gate undriven warning regress GH #1227") {
    auto& text = R"(
module test (Y, A);
  output Y;
  input A;
wire B;
not (B, A);
not (Y, B);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Unused package stuff") {
    auto& text = R"(
package p;
    int a;

    sequence s;
        1;
    endsequence

    typedef int I;

    parameter p = 1;
    parameter type T = real;

    function void foo;
    endfunction
endpackage

package P;
    const logic [7:0] A = 8'b0000_0001;
endpackage

interface rules
    import P::*;
(
    input logic clk,
    input logic rst_b,
    input logic v,
    input logic [7:0] a
);
    label: assert property(@(posedge clk) disable iff (rst_b !== 1) v |-> a != A);
endinterface
)";

    Compilation compilation;
    auto diags = analyze(text, compilation).filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::UnusedPackageVar);
    CHECK(diags[1].code == diag::UnusedPackageAssertionDecl);
    CHECK(diags[2].code == diag::UnusedPackageTypedef);
    CHECK(diags[3].code == diag::UnusedPackageParameter);
    CHECK(diags[4].code == diag::UnusedPackageTypeParameter);
    CHECK(diags[5].code == diag::UnusedPackageSubroutine);
    CHECK(diags[6].code == diag::UnusedDefinition);
}

TEST_CASE("Unused subroutines") {
    auto& text = R"(
task t;
endtask

virtual class A;
    virtual function void g;
    endfunction

    pure virtual function void h;
endclass

class C extends A;
    function int f;
        return 0;
    endfunction

    function void g;
    endfunction

    function void h;
    endfunction

    function new;
    endfunction

    local function void i;
    endfunction
endclass

class D;
    function new; endfunction
endclass

module m;
    A a = C::new;
    initial a.g();
endmodule

import "DPI-C" function void dpi_func(int i);
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::UnusedSubroutine);
    CHECK(diags[1].code == diag::UnusedClassMethod);
    CHECK(diags[2].code == diag::UnusedClassMethod);
    CHECK(diags[3].code == diag::UnusedLocalClassMethod);
    CHECK(diags[4].code == diag::UnusedConstructor);
    CHECK(diags[5].code == diag::UnusedDPIImport);
}

TEST_CASE("DPI exported subroutines are not unused -- GH #1969") {
    auto& text = R"(
module m;
    export "DPI-C" function sv_f;
    export "DPI-C" task     sv_t;

    function void sv_f(int x);
        $display("f %0d", x);
    endfunction

    task sv_t(int x);
        $display("t %0d", x);
    endtask
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Extern interface method implementations are not unused") {
    auto& text = R"(
interface I;
    extern function int f();
    extern forkjoin task t();
endinterface

module m(I i);
    int read_by_f = 1;

    function int i.f();
        int unused_local;
        return read_by_f;
    endfunction

    task i.t();
    endtask
endmodule

module top;
    I i();
    m m1(i);
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnusedVariable);
}

TEST_CASE("Unused class properties") {
    auto& text = R"(
class C;
    int i;
    int j;
    int k;
    local int l;
    local int m;
    local int n;

    (*unused*) function void foo;
        j = k;
        m = n;
    endfunction
endclass

class D;
    rand int unsigned cnt;

    constraint my_cons_c {
        cnt inside {[100:200]};
    }

    task body();
        repeat (cnt) begin
            // test traffic
        end
    endtask

endclass

class E;
    (*unused*) task body();
        D d = new();
        void'(d.randomize());
        d.body();
    endtask

    function void pre_randomize();
    endfunction

    function void post_randomize();
    endfunction
endclass

class C1;
    int a;

    (*unused*) function void f();
        if (a == 3) begin
        end
    endfunction
endclass

class C2;
    C1 c1;
endclass

module top;
    C1 c1;
    C2 c2;
    initial begin
        c1 = new();
        c2 = new();
        c2.c1 = c1;
        c2.c1.a = 3;
    end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::UnusedClassProperty);
    CHECK(diags[1].code == diag::UnusedButSetProperty);
    CHECK(diags[2].code == diag::UnassignedProperty);
    CHECK(diags[3].code == diag::UnusedLocalClassProperty);
    CHECK(diags[4].code == diag::UnusedButSetLocalProperty);
    CHECK(diags[5].code == diag::UnassignedLocalProperty);
}

TEST_CASE("Unused class property false positive on class handle array") {
    auto& text = R"(
class C;
    bit clear;

    function int f();
        if (clear) begin
        end
        return 0;
    endfunction
endclass

class A;
    C c1[];
    C c2;
    C c3[4];
    C c4[string];

    function new();
        c1 = new[4];
        c2 = new;
    endfunction

    function void setup(int i, C c);
        c1[i] = c;
        c3[i] = c;
        c4["a"] = c;
    endfunction

    function void clr(int i);
        c1[i].clear = 1'b1;
        c2.clear = 1'b1;
        c3[i].clear = 1'b1;
        c4["a"].clear = 1'b1;
    endfunction
endclass

module top;
    A a;
    initial begin
        automatic C c = new();
        a = new();
        a.setup(0, c);
        a.clr(0);
        $display(c.f());
    end
endmodule
)";

    Compilation compilation;
    auto diags = analyze(text, compilation);
    CHECK_DIAGS_EMPTY;
}

// Helper that runs analysis with only the CheckShadow flag enabled.
static Diagnostics analyzeShadow(const std::string& text, Compilation& compilation) {
    AnalysisOptions options;
    options.flags = AnalysisFlags::CheckShadow;

    AnalysisManager manager(options);
    return analyze(text, compilation, manager);
}

TEST_CASE("Shadowing warnings") {
    auto& text = R"(
class C;
endclass

typedef int Foo;

module m;
    int x;
    initial begin
        int x;  // shadows outer x
        x = 1;
    end

    initial begin
        int C;
    end

    function void Foo(real x);
    endfunction

    int m;
endmodule
)";

    Compilation compilation;
    auto diags = analyzeShadow(text, compilation);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ShadowValue);
    CHECK(diags[1].code == diag::ShadowHierarchy);
    CHECK(diags[2].code == diag::ShadowHierarchy);
    CHECK(diags[3].code == diag::ShadowValue);
}

TEST_CASE("Specparams don't shadow themselves") {
    auto& text = R"(
module m(input a, output b);
    specify
        specparam t = 1;
        (a => b) = t;
    endspecify
endmodule
)";

    Compilation compilation;
    auto diags = analyzeShadow(text, compilation);
    CHECK(diags.empty());
}

TEST_CASE("Shadowing false positives") {
    auto& text = R"(
interface intf;
    logic clk;
    logic a;

    clocking cb @(posedge clk);
        default input #1step;
        input a;
    endclocking
endinterface

module top;
    for (genvar i = 0; i < 4; i++) begin: gen_1
    end

    intf inst();
endmodule

module top2;
    localparam bit A = 1'b1;
    localparam bit B = 1'b1;

    if (A) begin
        if (B) begin
            always_comb begin
            end
        end
    end

endmodule

class C;
    rand int a;
    rand int b;

    covergroup CG;
        cp_a: coverpoint a;
        cp_b: coverpoint b;
        cx_ab: cross cp_a, cp_b;
    endgroup
endclass
)";

    Compilation compilation;
    auto diags = analyzeShadow(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Shadow property warning") {
    auto& text = R"(
class Base;
    int x;
    int y;
endclass

class Derived extends Base;
    int x;  // shadows Base::x
endclass
)";

    Compilation compilation;
    auto diags = analyzeShadow(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ShadowProperty);
}

TEST_CASE("Shadow property warning - no false positives") {
    auto& text = R"(
class Base;
    int x;
    function void f(); endfunction
endclass

class Derived extends Base;
    // Overriding a method is not a property shadow.
    function void f(); endfunction
    // A property that doesn't exist in the base is fine.
    int z;
endclass

class Base2;
    int x;
endclass

class Mid extends Base2;
endclass

class Derived3 extends Mid;
    int x;
endclass
)";

    Compilation compilation;
    auto diags = analyzeShadow(text, compilation);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ShadowProperty);
}

TEST_CASE("Shadow property - method shadowing property not warned") {
    auto& text = R"(
class Base;
    function void f(); endfunction
endclass

class Derived extends Base;
    int f;
endclass
)";

    Compilation compilation;
    auto diags = analyzeShadow(text, compilation);
    CHECK_DIAGS_EMPTY;
}

TEST_CASE("Missing extern method stubs are skipped by analysis") {
    auto& text = R"(
(* unused *) int shadow_arg;

class C;
    extern function new(int a);
    extern function void method(int shadow_arg);
    extern virtual function void virt_method(int shadow_arg);
    extern static function int static_fn(int x);
    extern function void inst_fn(int x);
    extern static task static_task();
    extern static function int resolve(int drivers[]);
endclass

nettype int my_net with C::resolve;

module top(input int x, output int y, output my_net n);
    C c = new(0);
    assign n = x;

    always_comb begin
        y = C::static_fn(x);
        c.inst_fn(x);
        C::static_task();
    end
endmodule
)";

    Compilation compilation;
    auto tree = SyntaxTree::fromText(text);
    compilation.addSyntaxTree(tree);

    auto compDiags = compilation.getAllDiagnostics();
    REQUIRE(compDiags.size() == 7);
    for (auto& d : compDiags)
        CHECK(d.code == diag::MemberImplNotFound);

    compilation.freeze();

    AnalysisOptions options;
    options.flags = AnalysisFlags::CheckUnused | AnalysisFlags::CheckShadow;

    AnalysisManager analysisManager(options);
    analysisManager.analyze(compilation);

    auto diags = analysisManager.getDiagnostics();
    CHECK_DIAGS_EMPTY;
}
