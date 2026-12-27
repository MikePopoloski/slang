// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/CoverSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"

TEST_CASE("Covergroup data type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup cg; endgroup

    cg c1 = null;
    cg c2 = c1;
    cg c3 = new;

    initial begin
        if (c1 == c2 || c1 == null || c1 !== null || c2 === c1) begin
        end

        if (c1) begin
            c2 = c1 ? c1 : null;
        end
    end

    int arr[cg];
    initial begin
        arr[c1] = 1;
        arr[c2] = 2;
        arr[null] = 3;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup with arguments") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo;
    covergroup cg(input int a, ref int b = foo, input int c = 1); endgroup

    cg c1 = new(3);
    cg c2 = new(3, foo, 52);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup basic errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup cg(int a, output b); endgroup

    logic foo;
    cg c1 = new(3, foo);

    localparam cg c2 = null;
    localparam int p = baz();

    function automatic int baz;
        cg c3;
        cg c4 = c3;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::CovergroupOutArg);
    CHECK(diags[1].code == diag::ConstEvalCovergroupType);
}

TEST_CASE("Covergroup coverage events") {
    auto tree = SyntaxTree::fromText(R"(
module n;
    function bar; endfunction
endmodule

module m;
    wire clk;

    covergroup cg1 @(clk); endgroup
    covergroup cg2 @@(begin n.bar or end baz); endgroup
    covergroup cg3 (asdf) @asdf; endgroup

    covergroup cg4 @@(begin foo); endgroup
    covergroup cg5 @@(begin clk or begin foo); endgroup

    task baz; endtask
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UpwardHierarchicalName);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::InvalidBlockEventTarget);
}

TEST_CASE("Covergroup block events on methods through class handles") {
    auto tree = SyntaxTree::fromText(R"(
class B;
    task bt; endtask
endclass

class K extends B;
    task t; endtask
    function void f; endfunction
    int v;
endclass

class K3;
    K k;
    covergroup cg @@(end k.t);
    endgroup
    function new; cg = new; endfunction
endclass

module m;
    K k;
    covergroup cg1 @@(begin k.f or end k.bt);
    endgroup
    covergroup cg2 @@(begin k.v);
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InvalidBlockEventTarget);
    CHECK(diags[1].code == diag::UnexpectedSelection);
}

TEST_CASE("Coverpoint names are not visible in bin expressions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3:0] addr;
    logic en;
    localparam int lim = 3;
    covergroup cg(bit [3:0] lo);
        coverpoint en;
        coverpoint addr {
            bins b1 = {[0:7]} iff (addr != 0);
            bins b2 = {[0:3]} iff (en);
            bins b3 = {[lo:7]};
        }
        lim: coverpoint addr;
        c2: coverpoint addr { bins b = {[0:lim]}; bins w[] = {[0:3]} with (item > 1); }
        x: cross c2, en { bins bb = binsof(c2.b); }
    endgroup
    cg cg_inst = new(4'd1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Coverpoint bin values are statically cast to enum types") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef enum {RED, GREEN, BLUE} color_t;
    typedef enum {X1, X2} other_t;
    color_t c;
    covergroup cg;
        color_t c1: coverpoint c {
            bins b1 = {1};
            bins b2 = {RED, 2};
            bins b3 = {X2};
            bins b4 = {[GREEN:$]};
            bins t1 = (RED => 1 => [0:2]);
        }
    endgroup
    cg cg_inst = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Coverpoint names are not visible in cross bin expressions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i, j;
    covergroup cg1;
        coverpoint i { bins lo = {[0:3]}; }
        coverpoint j;
        crs: cross i, j {
            bins b = binsof(i) iff (i > 0);
            bins x = binsof(i.lo) intersect {[j:5]};
            bins y = binsof(i) with (i + j < 3);
        }
    endgroup
    covergroup cg2 with function sample(int v, bit b);
        cr: cross v, b { bins w = binsof(v) iff (b); }
    endgroup
    cg1 c1 = new;
    cg2 c2 = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Bin names are not visible in bin expressions") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    typedef enum bit [1:0] {ResetSt, IdleSt, RunSt} st_e;
    st_e s, t;
    logic clk;
    covergroup cg @(posedge clk);
        cp: coverpoint s {
            bins IdleSt = {IdleSt};
            bins again = {IdleSt};
            bins arcs[] = (IdleSt => RunSt);
        }
        cq: coverpoint t;
        cx: cross cp, cq {
            bins RunSt = binsof(cp.IdleSt) intersect {RunSt};
            bins other = binsof(cq) intersect {RunSt};
        }
    endgroup
    cg c = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Cover points") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int arr[3];
    covergroup cg1 (ref int x, ref int y, input int c);
        coverpoint x; // creates coverpoint "x" covering the formal "x"
        x: coverpoint y; // INVALID: coverpoint label "x" already exists
        b: coverpoint y; // creates coverpoint "b" covering the formal "y"

        cx: coverpoint x iff (arr); // creates coverpoint "cx" covering the formal "x"

        option.weight = c; // set weight of "cg" to value of formal "c"

        bit [7:0] d: coverpoint y[31:24]; // creates coverpoint "d" covering the
                                          // high order 8 bits of the formal "y"

        real z: coverpoint y;

        e: coverpoint x {
            option.weight = 2; // set the weight of coverpoint "e"
        }
        e.option.weight = 2; // INVALID use of "e", also syntax error

        cross x, y { // Creates implicit coverpoint "y" covering
                     // the formal "y". Then creates a cross of
                     // coverpoints "x", "y"
            option.weight = c; // set weight of cross to value of formal "c"
        }
        b: cross y, x; // INVALID: coverpoint label "b" already exists

        cross x, y iff (arr);
        cross x, arr;
        cross x;
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::Redefinition);
    CHECK(diags[1].code == diag::NotBooleanConvertible);
    CHECK(diags[2].code == diag::InvalidCoverageExpr);
    CHECK(diags[3].code == diag::IntFloatConv);
    CHECK(diags[4].code == diag::ExpectedToken);
    CHECK(diags[5].code == diag::Redefinition);
    CHECK(diags[6].code == diag::NotBooleanConvertible);
    CHECK(diags[7].code == diag::InvalidCoverageExpr);
    CHECK(diags[8].code == diag::CoverCrossItems);
}

TEST_CASE("Coverpoints and cover cross name lookup") {
    auto tree = SyntaxTree::fromText(R"(
typedef int baz;
class C;
    baz foo;
    covergroup cg;
        bar: coverpoint foo;
        bax: coverpoint asdfasdf;
        cross foo, bar;
    endgroup
endclass

module m;
    C c = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Coverage options") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup cg1 (ref int x, ref int y, input int c);
        option.weight = c;
        type_option.foo = 1;
        option.weight = 1;
        option.comment = 3.14;
        type_option.weight = c;
    endgroup

    int a_var, b_var;
    wire clk;
    covergroup gc (int maxA, int maxB) @(posedge clk);
        a : coverpoint a_var;
        b : coverpoint b_var {
            option.weight = maxA;
            type_option.weight = 1;
        }
        c : cross a, b {
            option.weight = maxB;
            type_option.weight = 1;
        }
    endgroup

    gc g1 = new (10,20);
    initial begin
        g1.option.comment = "Here is a comment set for the instance g1";
        g1.type_option.comment = "New comment";
        gc::type_option.comment = "Here is a comment for covergroup g1";
        gc::foo = 1;
        gc::option.comment = "Invalid";

        g1.option.per_instance = 1;
        gc::type_option.strobe = 1;

        g1.a.option.weight = 3;
        g1.c.option.weight = 3;
        gc::a::type_option.weight = 1;
        gc::c::type_option.weight = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::UnknownMember);
    CHECK(diags[1].code == diag::CoverageOptionDup);
    CHECK(diags[2].code == diag::BadAssignment);
    CHECK(diags[3].code == diag::AutoFromStaticInit);
    CHECK(diags[4].code == diag::UnknownCovergroupMember);
    CHECK(diags[5].code == diag::NonStaticClassProperty);
    CHECK(diags[6].code == diag::CoverOptionImmutable);
    CHECK(diags[7].code == diag::CoverOptionImmutable);
}

TEST_CASE("Coverage option structures hold their fields") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit x, y;
    covergroup cg;
        a: coverpoint x;
        b: coverpoint y;
        c: cross a, b;
    endgroup

    localparam int g = $bits(type(cg::type_option));
    localparam int p = $bits(type(cg::a::type_option));
    localparam int c = $bits(type(cg::c::type_option));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& diag : diags)
        CHECK(diag.code == diag::QueryOnDynamicType);
}

TEST_CASE("Coverage options inside class") {
    auto tree = SyntaxTree::fromText(R"(
class txn;
    covergroup cg_txn;
        option.comment = "txn cov description";
    endgroup

    function new();
        cg_txn = new();
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Coverpoint bins") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int arr[];
    const int ci = 2;
    covergroup cg1 (ref int x, ref int y, input int c, int fa2[]);
        coverpoint x {
            bins a = { [0:63],65 } iff (arr);
            ignore_bins b[4] = { [127:150],[148:191] } iff (c != 0);
            illegal_bins cbins[] = { 200,201,202 };
            wildcard bins d = { [1000:$] };
            bins e = { [$:$] };
            bins f[fa2] = { 200,201,202 };
            bins others[] = default;
            wildcard bins foo = default;
            bins bar[] = default sequence;
            ignore_bins baz = default;
            bins t[] = (1,5 => 6,7), (1 => 12[*3:4] => [3:3],4 [-> 3]),
                (1 => 3 [=2:fa2] => 6[*3+:4] => 7[*]);
            bins u[3] = (1,5 => 6,7);
            bins v = func(1);
            bins w = 1+1;
            bins mod3[] = {[c:ci]} with (item % 3 == 0);
        }

        coverpoint c {
            bins func[] = c with (item % 3 == 0);
            bins func2 = asdf with (item % 3 == 0);
        }
    endgroup

    function type(arr) func(int i);
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 14);
    CHECK(diags[0].code == diag::NotBooleanConvertible);
    CHECK(diags[1].code == diag::ValueRangeUnbounded);
    CHECK(diags[2].code == diag::ExprMustBeIntegral);
    CHECK(diags[3].code == diag::CoverageBinDefaultWildcard);
    CHECK(diags[4].code == diag::CoverageBinDefSeqSize);
    CHECK(diags[5].code == diag::CoverageBinDefaultIgnore);
    CHECK(diags[6].code == diag::CoverageBinTransUnbounded);
    CHECK(diags[7].code == diag::CoverageBinTransUnbounded);
    CHECK(diags[8].code == diag::ExprMustBeIntegral);
    CHECK(diags[9].code == diag::InvalidRepeatRange);
    CHECK(diags[10].code == diag::ExpectedExpression);
    CHECK(diags[11].code == diag::CoverageBinTransSize);
    CHECK(diags[12].code == diag::CoverageSetType);
    CHECK(diags[13].code == diag::CoverageBinTargetName);
}

TEST_CASE("Covergroup in class") {
    auto tree = SyntaxTree::fromText(R"(
class xyz;
    bit [3:0] m_x;
    local int m_y;
    protected bit m_z;

    covergroup cov1 @m_z;
        coverpoint m_x;
        coverpoint m_y;
    endgroup

    function new(); cov1 = new; endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup coverage expr references later class member") {
    auto tree = SyntaxTree::fromText(R"(
class xyz;
    covergroup cov1;
        coverpoint analysis_txn.we;
    endgroup

    typedef struct packed { bit we; } txn_t;
    txn_t analysis_txn;

    function new(); cov1 = new; endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup coverage expr forward reference errors") {
    auto tree = SyntaxTree::fromText(R"(
class xyz;
    covergroup cov1;
        coverpoint does_not_exist.we;
    endgroup

    function new(); cov1 = new; endfunction
endclass

module m;
    covergroup cg1;
        coverpoint later.we;
    endgroup

    struct packed { bit we; } later;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UsedBeforeDeclared);
}

TEST_CASE("Covergroup built-in methods") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup cg (int xb, yb, ref int x, y) ;
        coverpoint x {bins xbins[] = { [0:xb] }; }
        coverpoint y {bins ybins[] = { [0:yb] }; }
    endgroup

    int a,b,c,d;
    cg cv1 = new (1,2,a,b); // cv1.x has 2 bins, cv1.y has 3 bins
    cg cv2 = new (3,6,c,d); // cv2.x has 4 bins, cv2.y has 7 bins

    int covered, total;
    real r;
    initial begin
        r = cv1.x.get_inst_coverage(covered,total); // total = 2
        r = cv1.get_inst_coverage(); // total = 5
        r = cg::x::get_coverage(covered,total); // total = 6
        r = cg::get_coverage(covered); // total = 16

        cv1.start();
        cv1.x.stop();
        cv1.set_inst_name("asdf");
        cv1.sample();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup overriding sample method") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup p_cg with function sample(bit a, int x);
        coverpoint x;
        cross x, a;
    endgroup : p_cg

    p_cg cg1 = new;

    wire clk;
    bit a;
    int b,c;
    property p1;
        int x;
        @(posedge clk)(a, x = b) ##1 (c > 0, cg1.sample(a, x));
    endproperty : p1

    c1: cover property (p1);

    function automatic void F(int j);
        bit d;
        cg1.sample(d, j);
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup overriding sample method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup cg1 (int x) with function sample(bit a, output int y);
        coverpoint x {
            bins b = {a} iff (a);
        }
    endgroup

    covergroup cg2 with function foo;
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::CovergroupOutArg);
    CHECK(diags[1].code == diag::CoverageSampleFormal);
    CHECK(diags[2].code == diag::ExpectedSampleKeyword);
    CHECK(diags[3].code == diag::ExpectedFunctionPortList);
}

TEST_CASE("Cover cross bins") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i,j;
    covergroup ct;
        coverpoint i { bins i[] = { [0:1] }; }
        coverpoint j { bins j[] = { [0:1] }; }
        x1: cross i,j;
        x2: cross i,j {
            bins i_zero = binsof(i) intersect { 0 } iff (1);
        }
    endgroup

    wire clk;
    bit [7:0] v_a, v_b;
    covergroup cg @(posedge clk);
        a: coverpoint v_a {
            bins a1 = { [0:63] };
            bins a2 = { [64:127] };
            bins a3 = { [128:191] };
            bins a4 = { [192:255] };
        }
        b: coverpoint v_b {
            bins b1 = {0};
            bins b2 = { [1:84] };
            bins b3 = { [85:169] };
            bins b4 = { [170:255] };
        }
        c : cross a, b {
            bins c1 = ! binsof(a) intersect {[100:200]};
            bins c2 = binsof(a.a2) || binsof(b.b2);
            bins c3 = binsof(a.a1) && binsof(b.b4);
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Coverpoint crossed with itself") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    covergroup cg with function sample(int x);
        cp: coverpoint x;
        cr: cross cp, cp;
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateCrossTarget);
    CHECK(diags[0].location != SourceLocation::NoLocation);
}

TEST_CASE("Cover cross filter bin selections") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [0:7] a, b;
    parameter [0:7] mask = 127;

    covergroup cg;
        coverpoint a {
            bins low[] = {[0:127]};
            bins high = {[128:255]};
        }

        coverpoint b {
            bins two[] = b with (item % 2 == 0);
            bins three[] = b with (item % 3 == 0);
        }

        X: cross a,b {
            bins apple = X with (a+b < 257) matches 127;
            bins cherry = ( binsof(b) intersect {[0:50]}
                         && binsof(a.low) intersect {[0:50]}) with (a==b);
            bins plum = binsof(b.two) with (b > 12)
                     || binsof(a.low) with (a & b & mask);
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Cover cross illegal matches expr") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [0:7] a, b;
    parameter [0:7] mask = 127;

    covergroup cg;
        coverpoint a {
            bins low[] = {[0:127]};
            bins high = {[128:255]};
        }

        coverpoint b {
            bins two[] = b with (item % 2 == 0);
            bins three[] = b with (item % 3 == 0);
        }

        X: cross a,b {
            bins apple = X matches 127;
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidBinsMatches);
}

TEST_CASE("Cover cross bin set expressions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a;
    logic [7:0] b;
    covergroup cg;
        coverpoint a { bins x[] = {[0:10]}; }
        coverpoint b { bins y[] = {[0:20]}; }

        aXb : cross a, b {
            bins one = '{ '{1,2}, '{3,4}, '{5,6} } matches 5;
            bins two = '{ '{1,2}, '{3,4}, '{5,6} } matches $;
        }
    endgroup

    int c,d;
    covergroup cg2(int cg_lim);
        coverpoint c;
        coverpoint d;
        cXd : cross c, d {
            function CrossQueueType myFunc1(int f_lim);
                for (int i = 0; i < f_lim; ++i)
                    myFunc1.push_back('{i,i});
            endfunction

            bins one = myFunc1(cg_lim);
            bins two = myFunc2(unsigned'(cg_lim));

            function CrossQueueType myFunc2(logic [31:0] f_lim);
                for (logic [31:0] i = 0; i < f_lim; ++i)
                    myFunc2.push_back('{int'(2*i),int'(2*i)});
            endfunction
        }
    endgroup

    cg2 cg_inst = new(3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("v1800-2023: derived covergroups") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
class base;
    enum {red, green, blue} color;

    covergroup g1 (bit [3:0] a) with function sample(bit b);
        option.weight = 10;
        option.per_instance = 1;
        coverpoint a;
        coverpoint b;
        c: coverpoint color;
    endgroup

    function new();
        g1 = new(3);
    endfunction
endclass

class derived extends base;
    bit d;
    covergroup extends g1;
        option.weight = 1;  // overrides the weight from base g1
                            // uses per_instance=1 from base g1
        c: coverpoint color // overrides the c coverpoint in base g1
        {
            ignore_bins ignore = {blue};
        }
        coverpoint d;       // adds new coverpoint
        cross a, d;         // crosses new coverpoint with inherited one
        q: coverpoint a[1:0];
    endgroup :g1

    function new();
        super.new();
        g1 = new(4);
        g1.sample(1);
    endfunction
endclass
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Covergroup missing base") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
class base;
    int i;
endclass

class derived extends base;
    covergroup extends i;
    endgroup

    covergroup extends a;
    endgroup
endclass
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UnknownCovergroupBase);
    CHECK(diags[1].code == diag::UnknownCovergroupBase);
}

TEST_CASE("v1800-2023: covergroups with real values") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
real a, b;
parameter real ZSTATE = -100.0;
parameter int XSTATE = 100;

covergroup cg_real_value;
    cvp_a: coverpoint a {
        bins highz = {[ZSTATE+/-0.1]};
        bins x_st = {[XSTATE+%-1.0]};
        bins a1[] = {[0.75:0.85]};
        bins a2[3] = {[0.75:0.85]};
        bins a3[] = {[1.0:5.0]};
        bins a4[] = {[1.0:2.0]};
        bins a5 = {[0.1:$]};
        bins a6 = default;
    }

    cvp_b: coverpoint b {
        type_option.real_interval = 0.01;
        bins xstate = {XSTATE};
        bins b1[] = {[0.75:0.85]};
        bins b2[] = {[0.75:0.85], [0.90:0.92]};
        bins b3[] = {[0.75:0.80], 0.902};
        bins b4[] = {[0.75:0.80], 0.752};
        bins b5[] = {[0.75:0.85], [0.753+/-0.01], 0.902};
    }

    ab_cross: cross cvp_a, cvp_b {
        bins az_and_bx = binsof(cvp_a.highz) && binsof(cvp_b.xstate);
        ignore_bins others = !binsof(cvp_a.highz) || !binsof(cvp_b.xstate);
    }
endgroup
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("v1800-2023: real coverpoint errors") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
real r, q;
covergroup g;
    coverpoint r;

    coverpoint r + 1 {
        bins a[] = default;
        wildcard bins b = {[1:$]} with (item == 1.0);
        bins c = (1.0 => 2.0 => 3.0);
    }

    cross r, q;
endgroup
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::RealCoverpointBins);
    CHECK(diags[1].code == diag::RealCoverpointDefaultArray);
    CHECK(diags[2].code == diag::RealCoverpointWildcardBins);
    CHECK(diags[3].code == diag::RealCoverpointWithExpr);
    CHECK(diags[4].code == diag::RealCoverpointTransBins);
    CHECK(diags[5].code == diag::RealCoverpointImplicit);
}

TEST_CASE("v1800-2023: real coverpoint with only ignore or illegal bins") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
real r;
covergroup g;
    a: coverpoint r { ignore_bins ig = {1.0}; }
    b: coverpoint r { illegal_bins il = {1.0}; }
    c: coverpoint r { ignore_bins ig = {1.0}; illegal_bins il = {2.0}; }
    d: coverpoint r { bins x = {[0.0:1.0]}; ignore_bins ig = {2.0}; }
    e: coverpoint r { bins x = {[0.0:1.0]}; bins s = default sequence; }
endgroup
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::RealCoverpointBins);
}

TEST_CASE("Covergroup formals are const") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function foo(output int unsigned o);
    endfunction

    logic [31:0] a, b;
    covergroup cg(ref int unsigned cg_lim);
        coverpoint foo(cg_lim);
        coverpoint b;

        aXb : cross a, b
        {
            function CrossQueueType myFunc1(int unsigned f_lim);
                cg_lim = 1;
                for (int unsigned i = 0; i < f_lim; ++i)
                    myFunc1.push_back('{i,i});
            endfunction

            bins one = myFunc1(cg_lim);
            bins two = myFunc2(cg_lim);

            function CrossQueueType myFunc2(logic [31:0] f_lim);
                for (logic [31:0] i = 0; i < f_lim; ++i)
                    myFunc2.push_back('{2*i,2*i});
            endfunction
        }
    endgroup

    int unsigned i;
    cg cg_inst = new(i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::AssignmentToConstVar);
    CHECK(diags[1].code == diag::AssignmentToConstVar);
}

TEST_CASE("Coverpoint non-constant bins expressions") {
    auto tree = SyntaxTree::fromText(R"(
class A;
    int unsigned NUM;

    int unsigned id;

    bit en;

endclass

class B;
    A a;
    event trig;

    covergroup cg (string name) @trig;
        label: coverpoint a.id {
            bins b1 [] = {[0:a.NUM]};
            bins b2 = {a.NUM+1} iff(a.en);
            ignore_bins ig = {a.NUM+1} iff(!a.en);
        }
    endgroup

endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Cover cross of crosses") {
    auto tree = SyntaxTree::fromText(R"(
module top;

class c;
   bit [1:0] m1;
   bit [1:0] m2;
   bit [1:0] m3;

  covergroup cg;
    cp1 : coverpoint m1;
    cx1 : cross cp1, m2;
    cx2 : cross m3, cx1;
  endgroup
endclass

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Cover cross with dotted member access") {
    auto tree = SyntaxTree::fromText(R"(
module top;

struct packed {
    logic [1:0] mpp;
    logic [1:0] mode;
} status;

logic [3:0] a, b;

covergroup cg @(posedge status.mpp[0]);
    cross status.mpp, status.mode;
    cross a[1:0], b[1:0];
endgroup

cg cg_inst = new;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::NonstandardHierarchicalCross);
    CHECK(diags[1].code == diag::NonstandardHierarchicalCross);
    CHECK(diags[2].code == diag::CoverCrossSelectNotAllowed);
    CHECK(diags[3].code == diag::CoverCrossSelectNotAllowed);
}

TEST_CASE("Cross identifier in binsof -- strict mode error") {
    // LRM §19.6 Syntax 19-4: bins_expression only allows variable_identifier or
    // cover_point_identifier[.bin_identifier]; a cross_identifier is not valid.
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk, a, b, c;
    covergroup cg @(posedge clk);
        cp_a : coverpoint a { bins zero = {0}; bins one = {1}; }
        cp_b : coverpoint b { bins zero = {0}; bins one = {1}; }
        cp_c : coverpoint c { bins zero = {0}; bins one = {1}; }
        cp_a_cross_b : cross cp_a, cp_b;
        cp_nested : cross cp_a_cross_b, cp_c {
            bins with_c = binsof(cp_a_cross_b) && binsof(cp_c.one);
        }
    endgroup
    cg cg_inst = new();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::CrossIdentInBinsof);
}

TEST_CASE("Legacy cross_auto_bin_max option -- error without flag") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    logic [1:0] a, b;
    covergroup cg @(posedge clk);
        cp_a : coverpoint a;
        cp_b : coverpoint b;
        x : cross cp_a, cp_b {
            option.cross_auto_bin_max = 0;
        }
    endgroup
    cg c = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownMember);
}

TEST_CASE("Legacy cross_auto_bin_max option -- allowed with flag at covergroup and cross scope") {
    // SystemVerilog 3.1a Table 20-2: cross_auto_bin_max is allowed at covergroup
    // scope (as default for crosses) and at cross scope.
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    logic [1:0] a, b;
    covergroup cg @(posedge clk);
        option.cross_auto_bin_max = 32;
        cp_a : coverpoint a;
        cp_b : coverpoint b;
        x : cross cp_a, cp_b {
            option.cross_auto_bin_max = 0;
        }
    endgroup
    cg c = new;
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowCrossAutoBinMax;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Legacy cross_auto_bin_max option -- still rejected at coverpoint scope") {
    // SystemVerilog 3.1a Table 20-2: cross_auto_bin_max is not allowed at
    // coverpoint scope even in 3.1a.
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    logic [1:0] a;
    covergroup cg @(posedge clk);
        cp_a : coverpoint a {
            option.cross_auto_bin_max = 0;
        }
    endgroup
    cg c = new;
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowCrossAutoBinMax;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownMember);
}

TEST_CASE("Invalid binsof target") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3:0] a, b;
    covergroup cg;
        x: coverpoint a;
        cross x {
            bins bad = binsof(b);
        }
    endgroup
    cg c1 = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::CoverCrossItems);
    CHECK(diags[1].code == diag::InvalidBinsTarget);
}

TEST_CASE("Coverpoint inferred types are the self-determined expression type") {
    auto tree = SyntaxTree::fromText(R"(
module t;
    typedef enum {RED, GREEN, BLUE} color_t;
    color_t c;
    logic [0:7] y;
    bit [3:0] q;
    byte b;

    covergroup cg;
        cp: coverpoint c {
            bins named[] = cp with (item.name() != "BLUE");
        }
        X: cross y, q, c;
        B: coverpoint b;
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& t = compilation.getRoot().lookupName<InstanceSymbol>("t").body;
    auto& cg = t.find("cg")->as<CovergroupType>();
    auto getType = [&](std::string_view name) {
        return cg.getBody().find(name)->as<CoverpointSymbol>().declaredType.getType().toString();
    };
    CHECK(getType("cp") == "t.color_t");
    CHECK(getType("y") == "logic[0:7]");
    CHECK(getType("q") == "bit[3:0]");
    CHECK(getType("B") == "byte");
}

TEST_CASE("this handle in covergroups embedded in classes") {
    auto tree = SyntaxTree::fromText(R"(
class T1;
    int b, c;
    bit en;
    covergroup cg;
        cp: coverpoint this.b iff (this.en) {
            bins lo = {[0:this.c]};
        }
        cq: coverpoint this.c;
        cx: cross cp, cq iff (this.en);
    endgroup
    function new();
        cg = new;
    endfunction
endclass

module top;
    int x;
    covergroup g;
        coverpoint this.x;
    endgroup
    T1 t = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidThisHandle);
}

TEST_CASE("Coverage set expression with bad coverpoint type doesn't cascade errors") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    typedef bit [3:0] q_t[$];
    function automatic q_t masks(int n);
        for (int i = 0; i < n; i++) masks.push_back(1 << i);
    endfunction
    covergroup cg(int n) with function sample();
        cp: coverpoint nosuch { bins single[] = masks(n); }
    endgroup
    cg c = new(3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Embedded covergroup variable assigned outside parent constructor") {
    auto tree = SyntaxTree::fromText(R"(
class A;
    bit x;
    covergroup g @(x);
        coverpoint x;
    endgroup
    function new;
        g = new;
    endfunction
    function void f;
        g = new;
    endfunction
endclass

class B extends A;
    function new;
        g = new;
    endfunction
endclass

class Other;
    A a;
    function new;
        a = new;
        a.g = new;
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::AssignmentToConstVar);
    CHECK(diags[1].code == diag::AssignmentToConstVar);
    CHECK(diags[2].code == diag::AssignmentToConstVar);
}

TEST_CASE("Coverage bin and repeat counts must be covergroup constants") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int P = 3;
    bit clk;
    int x, v;
    const int G = 2;

    covergroup cg(ref int r, input int a) @(posedge clk);
        coverpoint x {
            bins b1[v] = {[0:10]};
            bins b2 = (1 [* v]);
            bins b3[r] = {[0:10]};
            bins b4 = (1 [-> 1:r]);
            bins b5[a] = {[0:10]};
            bins b6[P + G] = {[0:10]};
            bins b7 = (1 [* P]), (2 [= 1:a]);
        }
    endgroup

    class C;
        const int k = 4;
        int nonc;
        int y;
        covergroup cgc @(posedge clk);
            coverpoint y {
                bins b1[k] = {[0:10]};
                bins b2[nonc] = {[0:10]};
            }
        endgroup
        function new; cgc = new; endfunction
    endclass

    cg c = new(v, 2);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    for (auto& d : diags)
        CHECK(d.code == diag::CoverageCountNotConst);
}

TEST_CASE("Unbounded length transitions in multiple, ignore and illegal bins") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    int v;
    covergroup cg @(posedge clk);
        coverpoint v {
            bins a[] = (3 [= 2]);
            bins b[] = (1 => 3 [-> 1]);
            bins c[] = (1 => 2 [= 3:6] => 5), (1 => 2);
            bins d1 = (3 [= 2]);
            bins d2 = (1 => 3 [-> 1]);
            bins d3[] = (1 => 3 [* 2]), (1, 2 => 5), (1 => 2 [* 1:3]);
            ignore_bins i1 = (3 [= 2]);
            ignore_bins i2 = (1 => 3 [-> 2:3]);
            illegal_bins i3 = (1 => 3 [-> 1]);
            illegal_bins i4 = (3 [= 1:2] => 4);
            ignore_bins i5 = (1 => 3 [* 2]);
            illegal_bins i6 = (5 => 6 => 7);
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    for (auto& d : diags)
        CHECK(d.code == diag::CoverageBinTransUnbounded);
}

TEST_CASE("Zero length transition bins") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    int v;
    covergroup cg(input int n) @(posedge clk);
        coverpoint v {
            bins a = (0);
            bins b = ([0:1]);
            bins c = (0[*1]);
            bins d = ([0:1][*1:1]);
            bins e[] = (1 => 2), (0);
            bins f1 = (0 => 1);
            bins f2 = ([0:1] => 2);
            bins f3 = (0[*2]);
            bins f4 = (0[*1:2]);
            bins f5 = (0[*n]);
            bins f6 = (0[->1]);
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    for (auto& d : diags)
        CHECK(d.code == diag::CoverageBinTransZeroLength);
}

TEST_CASE("Coverage bin value resolution warnings") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    bit [2:0] p1;
    bit signed [2:0] p2;
    logic [2:0] p3;
    typedef enum bit [1:0] { A, B, C } e_t;
    e_t e;

    covergroup g1(input int n) @(posedge clk);
        coverpoint p1 {
            bins b1 = { 1, [2:5], [6:10]};
            bins b2 = {-1, [1:10], 15};
            bins ok = {[0:$], n, [n:7]};
        }
        coverpoint p2 {
            bins b3 = { 1, [2:5], [6:10]};
            bins b4 = {-1, [1:10], 15};
        }
        coverpoint p3 {
            bins x1 = {3'b1x0};
            bins x2 = {[3'bz01 : 3'd5]};
            wildcard bins w = {3'b1x0};
            bins t = (1 => 9);
        }
        coverpoint e {
            bins e1 = {A, C};
            bins e2 = {5};
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    Diagnostics diags;
    for (auto& d : compilation.getAllDiagnostics()) {
        if (d.code == diag::CoverageBinRangeChanged || d.code == diag::CoverageBinValueChanged ||
            d.code == diag::CoverageBinValueUnknown) {
            diags.push_back(d);
        }
    }

    REQUIRE(diags.size() == 12);
    CHECK(diags[0].code == diag::CoverageBinRangeChanged);
    CHECK(diags[1].code == diag::CoverageBinValueChanged);
    CHECK(diags[2].code == diag::CoverageBinRangeChanged);
    CHECK(diags[3].code == diag::CoverageBinValueChanged);
    CHECK(diags[4].code == diag::CoverageBinRangeChanged);
    CHECK(diags[5].code == diag::CoverageBinRangeChanged);
    CHECK(diags[6].code == diag::CoverageBinRangeChanged);
    CHECK(diags[7].code == diag::CoverageBinValueChanged);
    CHECK(diags[8].code == diag::CoverageBinValueUnknown);
    CHECK(diags[9].code == diag::CoverageBinValueUnknown);
    CHECK(diags[10].code == diag::CoverageBinValueChanged);
    CHECK(diags[11].code == diag::CoverageBinValueChanged);
}

TEST_CASE("Coverage bin count must be positive") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int Z = 0;
    bit clk;
    int x;
    covergroup cg(input int n) @(posedge clk);
        coverpoint x {
            bins a[0] = {[0:3]};
            bins b[-2] = {1};
            bins c[Z] = {[0:3]};
            bins d[2] = {[0:3]};
            bins e[n] = {[0:3]};
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::CoverageBinCountNotPositive);
}

TEST_CASE("Coverage bin with expression must be integral compatible") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam string S = "1";
    class C; endclass
    C h;
    bit clk;
    int x;
    covergroup cg @(posedge clk);
        coverpoint x {
            bins a[] = {[0:10]} with (S);
            bins b[] = {[0:10]} with (item > 5 ? S : "");
            bins c[] = {[0:10]} with (h);
            bins d[] = {[0:10]} with (item > 5 ? 1 : 0);
            bins e[] = {[0:10]} with (real'(item) > 1.5);
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::CoverageWithExprType);
}

TEST_CASE("Cross bins matches values must be covergroup constants") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int P = 2;
    bit clk;
    int i, j, modvar;

    covergroup cg(ref int rr, input int a) @(posedge clk);
        cpi: coverpoint i { bins lo = {[0:3]}; bins hi = {[4:7]}; }
        cpj: coverpoint j { bins lo = {[0:3]}; bins hi = {[4:7]}; }
        crs: cross cpi, cpj {
            bins b1 = crs with (cpi > cpj) matches modvar;
            bins b2 = crs with (cpi < cpj) matches rr;
            bins b3 = crs with (cpi > a) matches P;
            bins b4 = crs with (cpi == cpj) matches a;
            bins b5 = crs with (cpi != cpj) matches $;
        }
    endgroup

    cg c = new(modvar, 2);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    for (auto& d : diags)
        CHECK(d.code == diag::CoverageCountNotConst);
}

TEST_CASE("Covergroup instance methods called through the type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    bit [7:0] a;
    real r;
    covergroup cg @(posedge clk);
        cp: coverpoint a;
    endgroup
    cg c = new;

    class C;
        bit [7:0] x;
        covergroup g;
            coverpoint x;
        endgroup
        function new; g = new; endfunction
        function void f; g.sample(); g.start(); endfunction
    endclass

    initial begin
        r = cg::get_inst_coverage();
        r = cg::cp::get_inst_coverage();
        cg::start();
        cg::stop();
        cg::sample();
        cg::set_inst_name("x");

        r = cg::get_coverage();
        r = cg::cp::get_coverage();
        r = c.get_inst_coverage();
        r = c.cp.get_inst_coverage();
        c.start();
        c.sample();
        c.set_inst_name("x");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    for (auto& d : diags)
        CHECK(d.code == diag::NonStaticClassMethod);
}

TEST_CASE("binsof target not part of the cross") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit clk;
    bit [1:0] i, j, k;
    covergroup cg @(posedge clk);
        cpi: coverpoint i { bins lo = {[0:1]}; bins hi = {[2:3]}; }
        cpj: coverpoint j;
        cpk: coverpoint k { bins lo = {[0:1]}; bins hi = {[2:3]}; }
        crs: cross cpi, cpj {
            bins a = binsof(cpk);
            bins b = binsof(cpk.lo);
            bins c = binsof(cpi) && binsof(cpj);
            bins d = binsof(cpi.lo) intersect {1};
        }
        cross i, j {
            bins e = binsof(i);
            bins f = binsof(cpk) || binsof(j);
        }
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::BinsTargetNotInCross);
}

TEST_CASE("Cross bins can reference protected / local class members") {
    auto tree = SyntaxTree::fromText(R"(
class coverage;
    protected int expected_size = 64;
    local int ls = 3;
    int size;
    bit valid;

    covergroup cg(int lim);
        size_cp: coverpoint size;
        valid_cp: coverpoint valid;
        size_cross: cross size_cp, valid_cp {
            illegal_bins a = !binsof(size_cp) intersect {expected_size, ls, lim};
            bins b = binsof(size_cp) with (size_cp > expected_size);
            bins c = size_cross with (size_cp > ls);
        }
    endgroup
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Void values and coverage members as display arguments") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    rand int a;
    constraint c1 { a > 0; }
endclass

module m;
    int i, j;
    covergroup cg;
        cp: coverpoint i { bins b0 = {0}; }
        crs: cross cp, j { bins xb = binsof(cp.nosuch); }
    endgroup

    cg c = new;
    C obj = new;
    initial begin
        $display(c.cp.get_coverage(), c.crs.get_inst_coverage());
        $display(c.cp.b0);
        $display("%d", 1, c.cp);
        $write(c.crs);
        $display(obj.c1);
        c.cp.sample();
        c.crs.set_inst_name("x");
        $display(f(), , i);
        $display("%d", i, f());
        $info(f());
    end

    function void f(); endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:11:48: error: no member named 'nosuch' in coverpoint 'cp'
        crs: cross cp, j { bins xb = binsof(cp.nosuch); }
                                            ~~ ^~~~~~
source:18:23: error: no member named 'b0' in coverpoint 'cp'
        $display(c.cp.b0);
                 ~~~~ ^~
source:19:27: error: 'cp' cannot be used in an expression
        $display("%d", 1, c.cp);
                          ^~~~
source:20:16: error: 'crs' cannot be used in an expression
        $write(c.crs);
               ^~~~~
source:21:18: error: 'c1' cannot be used in an expression
        $display(obj.c1);
                 ^~~~~~
source:22:14: error: no member named 'sample' in coverpoint 'cp'
        c.cp.sample();
        ~~~~ ^~~~~~
source:23:15: error: no member named 'set_inst_name' in cross 'crs'
        c.crs.set_inst_name("x");
        ~~~~~ ^~~~~~~~~~~~~
source:24:18: error: 'f' does not return a value and cannot be used in an expression
        $display(f(), , i);
                 ^~~
source:25:27: error: 'f' does not return a value and cannot be used in an expression
        $display("%d", i, f());
                          ^~~
source:26:15: error: 'f' does not return a value and cannot be used in an expression
        $info(f());
              ^~~
)");
}

TEST_CASE("Definition-only coverage options via ref args and whole structs") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    bit clk;
    int a;
    covergroup cg @(posedge clk);
        option.per_instance = 1;
        type_option.strobe = 1;
        cp: coverpoint a { option.auto_bin_max = 4; }
        cp2: coverpoint clk;
        cr: cross cp, cp2;
    endgroup
    cg c = new, d = new;

    task automatic setbit(ref bit x); x = 1; endtask
    task automatic setint(ref int x); x = 90; endtask
    task automatic rdbit(const ref bit x); endtask

    initial begin
        setbit(c.option.per_instance);
        setbit(cg::type_option.strobe);
        c.option = d.option;
        c.cp.option = d.cp.option;

        setint(c.option.goal);
        rdbit(c.option.per_instance);
        c.option.goal = d.option.goal;
        c.option.goal++;
        c.cp.option.goal = 3;
        setint(cg::type_option.goal);
        c.cr.option = d.cr.option;
        c.cr.type_option = d.cr.type_option;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::CoverOptionImmutable);
    CHECK(diags[1].code == diag::CoverOptionImmutable);
    CHECK(diags[2].code == diag::CoverOptionStructImmutable);
    CHECK(diags[3].code == diag::CoverOptionStructImmutable);
}

TEST_CASE("Covergroup members and arguments named after built-in coverage methods") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [1:0] a;
    real r;

    covergroup cg1(bit [1:0] get_coverage) @(a);
        cp: coverpoint a {
            bins start[] = {[0:3]};
            bins get_inst_coverage = {get_coverage};
        }
        stop: coverpoint a;
        x: cross cp, stop { bins start = binsof(cp); }
    endgroup

    covergroup cg2 with function sample(int start, int get_inst_coverage);
        c: coverpoint start iff (get_inst_coverage > 0);
    endgroup

    cg1 g = new(1);
    cg2 h = new;

    initial begin
        r = cg1::get_coverage();
        r = cg1::cp::get_coverage();
        r = g.cp.get_inst_coverage();
        g.stop.stop();
        g.x.start();
        h.start();
        r = h.get_inst_coverage();
        h.sample(1, 2);
    end
endmodule

class C;
    bit [1:0] v;
    covergroup cg;
        stop: coverpoint v;
    endgroup
    function new; cg = new; endfunction
endclass

class D extends C;
    covergroup extends cg;
        start: coverpoint v;
    endgroup
    function new; super.new(); cg = new; endfunction
    function void f;
        real r = cg.start.get_coverage();
        cg.stop.stop();
        cg.start.start();
    endfunction
endclass
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    auto& cg2 = m.find<CovergroupType>("cg2");
    auto& c = cg2.getBody().find<CoverpointSymbol>("c");
    CHECK(c.getType().isMatching(compilation.getIntType()));

    auto& cg1 = m.find<CovergroupType>("cg1");
    CHECK(cg1.getBody().find("stop")->kind == SymbolKind::Coverpoint);
    auto& cp = cg1.getBody().find<CoverpointSymbol>("cp");
    CHECK(cp.find("start")->kind == SymbolKind::CoverageBin);
}

TEST_CASE("Covergroup members hide built-in coverage methods of the same name") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [1:0] a;
    covergroup cg @(a);
        stop: coverpoint a { bins start = {0}; }
        x: cross stop, a { bins get_coverage = binsof(stop.start); }
    endgroup

    cg g = new;
    initial begin
        g.stop();
        g.stop.start();
        void'(g.x.get_coverage());
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ExpressionNotCallable);
}

TEST_CASE("Built-in coverage methods aren't visible to unqualified lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [1:0] a;
    function int get_inst_coverage; return 100; endfunction

    covergroup cg @(a);
        cp: coverpoint a { option.weight = get_inst_coverage() > 50 ? 3 : 7; }
        option.weight = stop();
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}
