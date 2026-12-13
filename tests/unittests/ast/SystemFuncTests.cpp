// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/Expression.h"
#include "slang/ast/Statement.h"
#include "slang/ast/statements/LoopStatements.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/types/Type.h"
#include "slang/syntax/AllSyntax.h"

TEST_CASE("I/O system tasks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    string foo;
    int blah[3];
    bit[7:0] q[$];

    typedef int arr_t[3];

    initial begin
        $display("asdf", , 5);
        $fdisplay(1, "asdf", , 5);
        $fmonitorb(1, "asdf", , 5);
        $fstrobeh(1, "asdf", , 5);
        $fwrite(1, "asdf", , 5);
        $swrite(foo, "asdf", , 5);
        $sformat(foo, "%d", 5);
        $readmemh("SDF", blah);
        $readmemb("SDF", blah, 3);
        $readmemh("SDF", blah, 3, 4);
        $writememh("SDF", arr_t'{1,2,3}, 3, 4);
        $sformat(foo, "%p", q);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Format string - errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int ua[3];
    string s = "%s";
    union { logic a; logic b; } foo;
    union tagged { string a; logic b; } fuz;
    struct { logic a; logic b; } bar;
    struct { logic a; string b; } baz;

    localparam string fmt = "%3.2d";

    initial begin
        $display("asdf %s%d", , 5);
        $display("%s", foo);
        $display(ua);
        $display("%d", 3.2);
        $display("%d", ua);
        $display("%9999999999d", 3);
        $display("%3.9999999999f", 3.2);
        $display("%", 3);
        $display("%-3.2d", 3);
        $display("%3m");
        $display("%0c");
        $display("%Q", 1);
        $display("%u", s);
        $display("%u", foo);
        $display("%u", fuz);
        $display("%z", bar);
        $display("%z", baz);
        $display("%z%s");
        void'($sformatf(s, "SDF"));
        void'($sformatf("%9999999999s", "SDF"));
        void'($sformatf(fmt, s));
        void'($sformatf("%d"));
        void'($sformatf("%d", 1, 2));
        void'($sformatf("%d", 3.2));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 21);
    CHECK(diags[0].code == diag::FormatEmptyArg);
    CHECK(diags[1].code == diag::FormatMismatchedType);
    CHECK(diags[2].code == diag::FormatUnspecifiedType);
    CHECK(diags[3].code == diag::FormatRealInt);
    CHECK(diags[4].code == diag::FormatMismatchedType);
    CHECK(diags[5].code == diag::FormatSpecifierInvalidWidth);
    CHECK(diags[6].code == diag::FormatSpecifierInvalidWidth);
    CHECK(diags[7].code == diag::MissingFormatSpecifier);
    CHECK(diags[8].code == diag::FormatSpecifierNotFloat);
    CHECK(diags[9].code == diag::FormatSpecifierWidthNotAllowed);
    CHECK(diags[10].code == diag::FormatSpecifierWidthNotAllowed);
    CHECK(diags[11].code == diag::UnknownFormatSpecifier);
    CHECK(diags[12].code == diag::FormatMismatchedType);
    CHECK(diags[13].code == diag::FormatMismatchedType);
    CHECK(diags[14].code == diag::FormatMismatchedType);
    CHECK(diags[15].code == diag::FormatNoArgument);
    CHECK(diags[16].code == diag::FormatNoArgument);
    CHECK(diags[17].code == diag::FormatSpecifierInvalidWidth);
    CHECK(diags[18].code == diag::FormatNoArgument);
    CHECK(diags[19].code == diag::FormatTooManyArgs);
    CHECK(diags[20].code == diag::FormatRealInt);
}

TEST_CASE("Raw format specifiers on unpacked unions use the first member") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef union { int a; real r; } uu_t;
    typedef union { real r; int a; } ur_t;

    function automatic string f1;
        uu_t u;
        u.r = 1.5;
        return $sformatf("%u%z", u, u);
    endfunction

    function automatic string f2;
        uu_t u;
        u.a = 65;
        return $sformatf("%u", u);
    endfunction

    localparam string s1 = f1();
    localparam string s2 = f2();

    uu_t uu;
    ur_t ur;
    initial begin
        $display("%u %z", uu, uu);
        $display("%u", ur);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::FormatMismatchedType);

    auto& s2 = compilation.getRoot().lookupName<ParameterSymbol>("m.s2");
    CHECK(s2.getValue().str() == "A");
}

TEST_CASE("String arguments of system functions accept integral values") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [8*20:1] fn = "out.txt";
    logic [8:1] mode = "w";
    logic [8*3:1] plus = "foo";
    string s = "x";
    real r;
    integer fd, fd2, p;
    initial begin
        fd = $fopen(fn);
        fd2 = $fopen("out2.txt", mode);
        p = $test$plusargs(plus);
        fd = $fopen(s, "r");
        $dumpfile(fn);
        fd = $fopen(r);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("fread into unpacked structs and unions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int x; byte y; } us_t;
    typedef union { int x; real r; } uu_t;
    typedef struct { int x; uu_t u; byte b[2]; } nest_t;
    typedef struct { int x; real r; } bs_t;
    typedef union { real r; int x; } bu_t;
    us_t us; uu_t uu; nest_t n; bs_t bs; bu_t bu;
    integer fd, c;
    initial begin
        c = $fread(us, fd);
        c = $fread(uu, fd);
        c = $fread(n, fd);
        c = $fread(bs, fd);
        c = $fread(bu, fd);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::BadSystemSubroutineArg);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
}

TEST_CASE("Format string - class handle and null types") {
    auto tree = SyntaxTree::fromText(R"(
class my_class;
    int x;
endclass

module m;
    my_class obj;
    chandle ch;
    initial begin
        obj = new();
        $display("obj=%0d", obj);
        $display("obj=%0x", obj);
        $display("obj=%0o", obj);
        $display("obj=%0b", obj);
        $display("null=%0d", null);
        $display("ch=%0d", ch);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("String output task - not an lvalue error") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        $swrite("SDF", "asdf %d", 5);
        $sformat("SDF", "asdf %d", 5);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ExpressionNotAssignable);
    CHECK(diags[1].code == diag::ExpressionNotAssignable);
}

TEST_CASE("Readmem error cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int bar;
    real foo[3];
    int baz[3];
    string s;
    int aa[string];

    initial begin
        $readmemb("F");
        $readmemb(3.4, "asdf");
        $readmemb(3.4, foo);
        $readmemb("asdf", foo);
        $readmemb("asdf", bar);
        $readmemb("asdf", baz, s);
        $readmemb("asdf", baz, 1, s);
        $readmemb("asdf", aa);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::TooFewArguments);
    CHECK(diags[1].code == diag::ExpressionNotAssignable);
    CHECK(diags[2].code == diag::BadSystemSubroutineArg);
    CHECK(diags[3].code == diag::BadSystemSubroutineArg);
    CHECK(diags[4].code == diag::BadSystemSubroutineArg);
    CHECK(diags[5].code == diag::BadSystemSubroutineArg);
    CHECK(diags[6].code == diag::BadSystemSubroutineArg);
    CHECK(diags[7].code == diag::QueryOnAssociativeNonIntegral);
}

TEST_CASE("sreadmem with a non-memory first argument") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    logic [7:0] notmem;
    initial $sreadmemb(notmem, 0, 3, "01");
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadSystemSubroutineArg);
    CHECK(compilation.getSourceManager()->getColumnNumber(diags[0].location) == 24);
}

TEST_CASE("Methods allowed in constant context") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum { SDF, BAR } foo;
    localparam int i = foo.num;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& i = compilation.getRoot().lookupName<ParameterSymbol>("m.i");
    CHECK(i.getValue().integer() == 2);
}

TEST_CASE("Enum method argument errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef enum { A, B } e_t;
    e_t e;
    initial begin
        e = e.first(1);
        e = e.last(1);
        e = e.next(1, 2);
        e = e.prev(1, 2);
    end
    int k;
    initial k = e.num(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    for (auto& d : diags)
        CHECK(d.code == diag::TooManyArguments);
}

TEST_CASE("Enum method hierarchical reference errors") {
    auto tree = SyntaxTree::fromText(R"(
typedef enum { A, B } e_t;
module m;
    localparam e_t f = n_ev.ev.first;
    localparam int cnt = n_ev.ev.num;
endmodule
module n_ev;
    e_t ev;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    for (auto& d : diags)
        CHECK(d.code == diag::SysFuncHierarchicalNotAllowed);
}

TEST_CASE("Enum method eval with non-const args") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef enum { A, B } e_t;
    e_t e;
    localparam e_t nxt = e.next;
    localparam string nm = e.name;
    localparam e_t ce = A;
    int n;
    localparam e_t nxt2 = ce.next(n);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    int count = 0;
    for (auto& d : compilation.getAllDiagnostics()) {
        if (d.code == diag::ConstEvalNonConstVariable)
            count++;
    }
    CHECK(count == 3);
}

TEST_CASE("String method eval with non-const args") {
    // Covers the null-return eval paths for non-void string methods
    // when their string argument cannot be constant-evaluated.
    auto tree = SyntaxTree::fromText(R"(
module m;
    string s;
    localparam int a = s.len;
    localparam byte b = s.getc(0);
    localparam string c = s.toupper;
    localparam int d = s.compare("abc");
    localparam string e = s.substr(0, 2);
    localparam int f = s.atoi;
    localparam real g = s.atoreal;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    int count = 0;
    for (auto& d : compilation.getAllDiagnostics()) {
        if (d.code == diag::ConstEvalNonConstVariable)
            count++;
    }
    CHECK(count == 7);
}

TEST_CASE("Math system function argument errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        void'($clog2());
        void'($clog2(3.14));
        void'($countbits());
        void'($countbits(3.14, 1));
        void'($countbits(4, 3.14));
        void'($countones());
        void'($countones(3.14));
        void'($onehot(3.14));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::TooFewArguments);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
    CHECK(diags[2].code == diag::TooFewArguments);
    CHECK(diags[3].code == diag::BadSystemSubroutineArg);
    CHECK(diags[4].code == diag::BadSystemSubroutineArg);
    CHECK(diags[5].code == diag::TooFewArguments);
    CHECK(diags[6].code == diag::BadSystemSubroutineArg);
    CHECK(diags[7].code == diag::BadSystemSubroutineArg);
}

TEST_CASE("Math system function eval with non-const args") {
    // Covers null-return eval paths when args cannot be constant-evaluated.
    auto tree = SyntaxTree::fromText(R"(
module m;
    int iv;
    int bv;
    real r;
    localparam int a = $countbits(iv, 0);
    localparam int b = $countbits(4, bv);
    localparam real c = $ln(r);
    localparam real d = $pow(r, 2.0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    int count = 0;
    for (auto& d : compilation.getAllDiagnostics()) {
        if (d.code == diag::ConstEvalNonConstVariable)
            count++;
    }
    CHECK(count == 4);
}

TEST_CASE("Utility system functions") {
    Compilation compilation;
    auto& scope = compilation.createScriptScope();

    auto declare = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        scope.getCompilation().addSyntaxTree(tree);
        scope.addMembers(tree->root());
    };

    auto typeof = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        ASTContext context(scope, LookupLocation::max);
        return Expression::bind(tree->root().as<ExpressionSyntax>(), context).type->toString();
    };

    // [18.13] Constrained pseudo-random value generation
    CHECK(typeof("$urandom") == "int unsigned");
    CHECK(typeof("$urandom_range(1)") == "int unsigned");
    CHECK(typeof("$urandom_range(1, 55)") == "int unsigned");

    // [20.3] Simulation time functions
    CHECK(typeof("$time") == "time");
    CHECK(typeof("$stime") == "int unsigned");
    CHECK(typeof("$realtime") == "realtime");

    // [20.4] Timescale system tasks
    CHECK(typeof("$printtimescale") == "void");
    CHECK(typeof("$timeformat") == "void");
    CHECK(typeof("$timeformat(5, 4, \"asdf\", 10)") == "void");

    // [20.15] Probabilistic distribution functions
    CHECK(typeof("$random") == "int");

    // [20.18] Miscellaneous tasks and functions
    CHECK(typeof("$system") == "int");
    CHECK(typeof("$system(\"foo bar\")") == "int");

    // [21.3] File input/output system functions
    CHECK(typeof("$fopen(\"dsa\")") == "int");
    CHECK(typeof("$fopen(\"dsa\", \"r\")") == "int");
    CHECK(typeof("$fclose(3)") == "void");
    CHECK(typeof("$fgetc(3)") == "int");
    CHECK(typeof("$ungetc(3, 4)") == "int");
    CHECK(typeof("$ftell(3)") == "int");
    CHECK(typeof("$fseek(3, 4, 5)") == "int");
    CHECK(typeof("$rewind(3)") == "int");
    CHECK(typeof("$fflush(3)") == "void");
    CHECK(typeof("$fflush()") == "void");
    CHECK(typeof("$feof(3)") == "int");

    // [21.6] Command line input
    declare("int i;");
    CHECK(typeof("$test$plusargs(\"HELLO\")") == "int");
    CHECK(typeof("$value$plusargs(\"HELLO=%d\", i)") == "int");

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Conversion system functions") {
    Compilation compilation;
    auto& scope = compilation.createScriptScope();

    auto typeof = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        ASTContext context(scope, LookupLocation::max);
        return Expression::bind(tree->root().as<ExpressionSyntax>(), context).type->toString();
    };

    CHECK(typeof("$signed(3'd4)") == "bit signed[2:0]");
    CHECK(typeof("$unsigned(3'sd4)") == "bit[2:0]");

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Conversion system function argument errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        void'($signed());
        void'($unsigned(3.14));
        void'($itor());
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::TooFewArguments);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
    CHECK(diags[2].code == diag::TooFewArguments);
}

TEST_CASE("Conversion system function eval with non-const args") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real r;
    int n;
    longint unsigned lu;
    shortreal sr;
    int unsigned ui;
    localparam int a = $rtoi(r);
    localparam real b = $itor(n);
    localparam longint unsigned c = $realtobits(r);
    localparam real d = $bitstoreal(lu);
    localparam int e = $shortrealtobits(sr);
    localparam shortreal f = $bitstoshortreal(ui);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    int count = 0;
    for (auto& d : diags) {
        if (d.code == diag::ConstEvalNonConstVariable)
            count++;
    }
    CHECK(count == 6);
}

TEST_CASE("Constant system functions with non-const arguments") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo[3];
    localparam int i = $size(foo);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Array query functions -- errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3:1][2:5] foo [3][][$];

    localparam int p1 = $left(foo, 4);  // fine
    localparam int p2 = $right(foo[0]); // not constant
    localparam int p3 = $left(foo, p2);
    localparam int p4 = $right(foo, p2);
    localparam int p5 = $low(foo, p2);
    localparam int p6 = $high(foo, p2);
    localparam int p7 = $increment(foo, p2);
    localparam int p8 = $size(foo, p2);

    localparam int p9 = $size(foo[0], 2);
    localparam int p10 = $size(foo[0], getIndex(2));
    localparam int p11 = $size(foo, 6);
    localparam int p12 = $size(foo, 7);
    localparam int p13 = $size(foo[0]);

    localparam int p14 = $size(foo, 1, 2);
    localparam int p15 = $size(logic);
    localparam int p16 = $size(foo, 3.4);

    typedef int asdf_t[];
    localparam int p17 = $size(asdf_t);

    function int getIndex(int i);
        return i;
    endfunction

    localparam int p18 = baz(2);

    function int baz(int j);
        int i[3][];
        return $size(i, j);
    endfunction

    localparam int asdfasdf[] = '{p2};
    localparam int p19 = boz();

    function int boz;
        automatic int i = $size(asdfasdf);
        return i;
    endfunction

    localparam int p20 = $dimensions(1, 2);
    localparam int p21 = $unpacked_dimensions(real);
    localparam int p22 = $dimensions(asdf_t);

    localparam int aa[string] = '{default: -1};
    localparam int p23 = $size(aa);

    int bb[logic[67:0]];
    integer dynindex;
    localparam string p24 = $typename($size(bb, dynindex));

    function int func3(int q);
        int cc[string];
        return $size(cc, q);
    endfunction

    localparam int p25 = func3(1);

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& p24 = compilation.getRoot().lookupName<ParameterSymbol>("m.p24");
    CHECK(p24.getValue().str() == "integer");

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 16);
    CHECK(diags[0].code == diag::ConstEvalNonConstVariable);
    CHECK(diags[1].code == diag::DynamicDimensionIndex);
    CHECK(diags[2].code == diag::DynamicDimensionIndex);
    CHECK(diags[3].code == diag::DimensionIndexInvalid);
    CHECK(diags[4].code == diag::DimensionIndexInvalid);
    CHECK(diags[5].code == diag::ConstEvalNonConstVariable);
    CHECK(diags[6].code == diag::TooManyArguments);
    CHECK(diags[7].code == diag::BadSystemSubroutineArg);
    CHECK(diags[8].code == diag::BadSystemSubroutineArg);
    CHECK(diags[9].code == diag::QueryOnDynamicType);
    CHECK(diags[10].code == diag::DynamicDimensionIndex);
    CHECK(diags[11].code == diag::TooManyArguments);
    CHECK(diags[12].code == diag::BadSystemSubroutineArg);
    CHECK(diags[13].code == diag::QueryOnDynamicType);
    CHECK(diags[14].code == diag::QueryOnAssociativeWildcard);
    CHECK(diags[15].code == diag::QueryOnAssociativeWildcard);
}

TEST_CASE("Array query functions on an associative array") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int narrow[bit [3:0]];
    int keyed[int];
    int byte_keyed[logic [7:0]];
    int rows[bit [7:0]][0:4];
    int wild[*][0:4];
    int wide[longint];
    int unsigned_keyed[bit [31:0]];
    typedef enum {A, B} two_state_e;
    typedef enum logic [1:0] {X0, X1} four_state_e;
    int by_enum[two_state_e];
    int by_four_state_enum[four_state_e];
    integer d;

    localparam string t1 = $typename($size(narrow));
    localparam string t2 = $typename($left(narrow));
    localparam string t3 = $typename($increment(byte_keyed));
    localparam string t4 = $typename($right(narrow));
    localparam string t5 = $typename($low(keyed));
    localparam string t6 = $typename($high(byte_keyed));
    localparam string t7 = $typename($increment(rows, 2));
    localparam string t8 = $typename($size(rows, 2));
    localparam string t9 = $typename($size(wild, 2));
    localparam string t10 = $typename($low(wide));
    localparam string t11 = $typename($right(unsigned_keyed));
    localparam string t12 = $typename($size(wide));
    localparam string t13 = $typename($low(wide, d));
    localparam string t14 = $typename($size(wide, d));
    localparam string t15 = $typename($low(keyed, d));
    localparam string t16 = $typename($low(by_enum));
    localparam string t17 = $typename($high(by_four_state_enum));
    localparam string t18 = $typename(four_state_e);

    function automatic integer size_of_sixteen();
        int a[bit [3:0]];
        for (int i = 0; i < 16; i++) a[i[3:0]] = i;
        return $size(a);
    endfunction

    function automatic integer increment_below();
        int a[bit [7:0]][0:4];
        return $increment(a, 2);
    endfunction

    function automatic integer low_of_empty();
        int a[int];
        return $low(a);
    endfunction

    function automatic byte low_of_negative();
        int a[byte];
        a[-3] = 1;
        a[7] = 2;
        return $low(a);
    endfunction

    function automatic integer right_of_signed();
        int a[int];
        return $right(a);
    endfunction

    localparam integer v1 = size_of_sixteen();
    localparam integer v2 = increment_below();
    localparam integer v3 = low_of_empty();
    localparam byte v4 = low_of_negative();
    localparam integer v5 = right_of_signed();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto typeOf = [&](std::string_view name) {
        auto param = root.lookupName("m." + std::string(name));
        REQUIRE(param);
        return param->as<ParameterSymbol>().getValue().str();
    };
    auto valueOf = [&](std::string_view name) {
        auto param = root.lookupName("m." + std::string(name));
        REQUIRE(param);
        return param->as<ParameterSymbol>().getValue().integer();
    };

    // $size and $increment return integer.
    CHECK(typeOf("t1") == "integer");
    CHECK(typeOf("t3") == "integer");
    CHECK(typeOf("t12") == "integer");
    CHECK(typeOf("t14") == "integer");

    // $left, $right, $low and $high return an index, so they take the index type, forced
    // to 4-state so that $low and $high of an empty array can be X. A 2-state enum has no
    // 4-state form, so it becomes the logic vector of its base type.
    CHECK(typeOf("t2") == "logic[3:0]");
    CHECK(typeOf("t4") == "logic[3:0]");
    CHECK(typeOf("t5") == "logic signed[31:0]");
    CHECK(typeOf("t6") == "logic[7:0]");
    CHECK(typeOf("t10") == "logic signed[63:0]");
    CHECK(typeOf("t11") == "logic[31:0]");
    CHECK(typeOf("t16") == "logic signed[31:0]");
    CHECK(typeOf("t17") == typeOf("t18"));

    // A dimension below the associative one is an ordinary fixed one.
    CHECK(typeOf("t7") == "integer");
    CHECK(typeOf("t8") == "integer");
    CHECK(typeOf("t9") == "integer");

    // When the dimension isn't known, only an index wider than integer takes its type.
    CHECK(typeOf("t13") == "logic signed[63:0]");
    CHECK(typeOf("t15") == "integer");

    CHECK(valueOf("v1") == 16);
    CHECK(valueOf("v2") == -1);
    CHECK(exactlyEqual(valueOf("v3"), SVInt::createFillX(32, true)));
    CHECK(valueOf("v4") == -3);
    CHECK(valueOf("v5") == INT32_MAX);
}

TEST_CASE("$printtimescale, $timeunit, $timeprecision") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module j;
endmodule

module k;
    j j1();
endmodule

module m;
    k k1();

    int foo;
    initial begin
        $printtimescale(m.k1.j1); // ok
        $printtimescale(5);
        $printtimescale(m.k1.j1, 5);
        $printtimescale(foo);
        $printtimescale($root);
        $printtimescale($unit);
    end

    initial begin
        foo = $timeunit;
        foo = $timeunit(5);
        foo = $timeprecision(m.k1.j1);
        foo = $timeprecision(m.k1.j1, 5);
        foo = $timeprecision(foo);
        foo = $timeunit($root);
        foo = $timeunit($unit);
    end

endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::ExpectedModuleName);
    CHECK(diags[1].code == diag::TooManyArguments);
    CHECK(diags[2].code == diag::ExpectedModuleName);
    CHECK(diags[3].code == diag::ExpectedModuleName);
    CHECK(diags[4].code == diag::TooManyArguments);
    CHECK(diags[5].code == diag::ExpectedModuleName);
}

TEST_CASE("dumpvars / dumpports") {
    auto tree = SyntaxTree::fromText(R"(
module j;
endmodule

module k;
    j j1();
endmodule

module m;
    k k1();

    int foo[];
    initial begin : asdf
        $dumpvars;
        $dumpvars(1);
        $dumpvars(1, foo, m.k1, m.k1.j1);
        $dumpvars(1, 2);
        $dumpvars(1, m.asdf);
        $dumpvars(foo);

        $dumpports;
        $dumpports(m.k1, m.k1.j1);
        $dumpports(m.k1, m.k1.j1, 5);
        $dumpports(m.k1, m.k1.j1, "asdf");
        $dumpports(, "asdf");
        $dumpports("asdf");
        $dumpports(foo);
        $dumpports(foo, "asdf");
        $dumpports(3.4);
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::ExpectedModOrVarName);
    CHECK(diags[1].code == diag::ExpectedModOrVarName);
    CHECK(diags[2].code == diag::BadSystemSubroutineArg);
    CHECK(diags[3].code == diag::BadSystemSubroutineArg);
    CHECK(diags[4].code == diag::ExpectedModuleName);
    CHECK(diags[5].code == diag::BadSystemSubroutineArg);
}

TEST_CASE("assertcontrol allows empty optional arguments") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        $assertcontrol(4, , , 0);
        $assertcontrol(3, , 7);
        $assertcontrol(3, 15, , 1, m);
        $assertcontrol(3, 15, 7, 1, );
        $assertoff(, m);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::EmptyArgNotAllowed);
    CHECK(diags[1].code == diag::EmptyArgNotAllowed);
}

TEST_CASE("assertcontrol") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo[];
    initial begin : asdf
        $asserton;
        $assertpasson(3);
        $assertpassoff(4, asdf);
        $assertoff;
        $assertkill(1, m.foo); // error, not scope
        $assertfailon(foo); // error
        $assertfailoff(1, 2); // error
        $assertnonvacuouson();
        $assertvacuousoff(1, m.asdf);

        $assertcontrol(1, 2, 3, 4, m.asdf);
        $assertcontrol(); // error
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ExpectedScopeOrAssert);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
    CHECK(diags[2].code == diag::ExpectedScopeOrAssert);
    CHECK(diags[3].code == diag::TooFewArguments);
}

TEST_CASE("assertion control of sequence and property declarations") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk, a;
    sequence sq; a; endsequence
    property pr; a; endproperty
    let l = a;
    a1: assert property (@(posedge clk) a);

    initial begin
        $assertoff(0, sq);
        $assertoff(0, pr);
        $assertcontrol(3, , , , l);
        $assertoff(0, a1);
        $asserton(0, m);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ExpectedScopeOrAssert);
    CHECK(diags[1].code == diag::ExpectedScopeOrAssert);
    CHECK(diags[2].code == diag::ExpectedScopeOrAssert);
}

TEST_CASE("file i/o functions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    string str;
    integer i;
    int mem[4];
    real r;
    initial begin
        i = $ferror(i, str);
        i = $fgets(str, i);
        i = $fscanf(i, "%d", i);
        i = $sscanf(str, "%d", i);
        i = $fread(i, i);
        i = $fread(mem, i);
        i = $fread(mem, i, 4);
        i = $fread(mem, i, , 5);

        $ferror(1, 2, 3);
        $ferror(mem, 2);
        $ferror(1, 2);
        $ferror(1, mem);

        $fgets(1, 2, 3);
        $fgets(1, 2);
        $fgets(mem, 2);
        $fgets(i, mem);

        $fscanf(1);
        $fscanf(mem, "str");
        $sscanf(mem, "str");
        $fscanf(1, mem);

        $fread(1);
        $fread(1, 2);
        $fread(r, 1);
        $fread(i, r);
        $fread(i, i, r);
        $fread(i, i, i, r);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(diags.size() == 18);
}

TEST_CASE("warning for skipped system tasks in constant functions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int i = foo();
    function int foo();
        $exit;
        $system("sdf");
        return $system("sdf"); // error
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ConstSysTaskIgnored);
    CHECK(diags[1].code == diag::ConstSysTaskIgnored);
    CHECK(diags[2].code == diag::SysFuncNotConst);
}

TEST_CASE("cast task") {
    auto tree = SyntaxTree::fromText(R"(
class A;
endclass

class B extends A;
endclass

module m;
    int i;
    int da[];
    A a;
    B b;

    initial begin
        $cast(b, a);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("$cast constant-result warning") {
    auto tree = SyntaxTree::fromText(R"(
class A;
endclass

class B extends A;
endclass

class C;
endclass

module m;
    int i;
    real r;
    int d[];
    A a;
    B b;
    C c;
    enum { Q, R } e;

    initial begin
        // These should warn: always succeeds (B is a subtype of A)
        $cast(a, b);
        $cast(a, null);

        // This should warn: always fails (A and C are unrelated)
        $cast(a, c);
        $cast(c, a);

        // Non-class dest with cast-compatible src: always succeeds
        if ($cast(i, r)) begin end

        // These should NOT warn: result depends on the runtime type of 'a'
        $cast(b, a);

        // Aggregate types require assignment compatibility
        $cast(i, d);

        // Enum dests with a constant source can be checked at compile time
        $cast(e, 1);
        $cast(e, 2);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::DynamicCastConst);
    CHECK(diags[1].code == diag::DynamicCastConst);
    CHECK(diags[2].code == diag::DynamicCastConst);
    CHECK(diags[3].code == diag::DynamicCastConst);
    CHECK(diags[4].code == diag::DynamicCastConst);
    CHECK(diags[5].code == diag::DynamicCastConst);
    CHECK(diags[6].code == diag::DynamicCastConst);
    CHECK(diags[7].code == diag::DynamicCastConst);
}

TEST_CASE("Associative array non-const methods") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i[*];
    int j[string];

    int k;
    string l;

    initial begin
        i.first(k);
        k = j.last(l);
        k = j.next(l);
        k = j.prev(l);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AssociativeWildcardNotAllowed);
}

TEST_CASE("std package lookups") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    std::process p;
    std::process::state s = std::process::RUNNING;
    process p2;
    int i = process::KILLED;
    semaphore sem = new;

    initial begin
        void'(process::self());
        p.set_randstate(p.get_randstate());
        p.srandom(1);

        sem = new(5);
        sem.get();
        i = sem.try_get(9);
        sem.put(2);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("std package error handling") {
    auto tree = SyntaxTree::fromText(R"(
package std;
endpackage

module m;
    string s;

    localparam int i = foo();
    function int foo;
        automatic std::process p = process::self();
        return 1;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DuplicateDefinition);
    CHECK(diags[1].code == diag::ConstEvalSubroutineNotConstant);
}

TEST_CASE("Non-const array funcs") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a[3];
    int b[$];
    initial begin
        a.shuffle();
        b.shuffle();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("std mailbox") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef mailbox #(string) s_mbox;
    string s;
    int i;

    initial begin
        automatic s_mbox sm = new;
        sm.put("hello");
        sm.get(s);
        i = sm.num;
        i = sm.try_get(s);
        i = sm.try_peek(s);
        i = sm.try_put(s);
        sm.peek("sdf");
    end

    function void vf(); endfunction

    mailbox mb2;
    initial begin
        mb2.put(3);
        mb2.put(3.14);
        mb2.put(s);
        mb2.put(vf());
        i = mb2.try_put(vf());
    end

    typedef struct { int x; } st_t;
    int arr[4];
    int q[$];
    st_t st;
    bit [3:0][7:0] parr;
    initial begin
        mb2.put(arr);
        mb2.put(q);
        mb2.put(st);
        i = mb2.try_get(arr);
        mb2.put(parr);
        i = mb2.try_get(parr);
        mb2.put(arr[0]);
    end

    mailbox #(st_t) mb3;
    initial mb3.put(st);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::InvalidRefArg);
    CHECK(diags[1].code == diag::VoidAssignment);
    CHECK(diags[2].code == diag::VoidAssignment);
    CHECK(diags[3].code == diag::UntypedArgNotSingular);
    CHECK(diags[4].code == diag::UntypedArgNotSingular);
    CHECK(diags[5].code == diag::UntypedArgNotSingular);
    CHECK(diags[6].code == diag::UntypedArgNotSingular);
}

TEST_CASE("Stochastic tasks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i, j;
    initial begin
        $q_initialize(1, 2, 3, i);
        $q_add(1, 2, 3, i);
        $q_remove(1, 2, i, j);
        j = $q_full(1, i);
        $q_exam(1, 2, i, j);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Distribution functions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int seed, j;
    initial begin
        j = $dist_uniform(seed, 1, 2);
        j = $dist_normal(seed, 1, 2);
        j = $dist_exponential(seed, 5);
        j = $dist_poisson(seed, 10);
        j = $dist_chi_square(seed, 10);
        j = $dist_t(seed, 10);
        j = $dist_erlang(seed, 10, 20);
        j = $random(seed);
        j = $random;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Distribution function seeds must be assignable") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int seed, j;
    initial begin
        j = $random(5);
        j = $random(seed + 1);
        j = $dist_uniform(5, 1, 2);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ExpressionNotAssignable);
    CHECK(diags[1].code == diag::ExpressionNotAssignable);
    CHECK(diags[2].code == diag::ExpressionNotAssignable);
}

TEST_CASE("sdf_annotate") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    string s;
    real r;
    initial begin
        $sdf_annotate(s);
        $sdf_annotate("sdf", m);
        $sdf_annotate(s, m, "asdf", "test", "TOOL_CONTROL", "1.0:1.0:1.0", "FROM_MTM");
        $sdf_annotate(s, 123);
        $sdf_annotate(s, s);
        $sdf_annotate("top.sdf", m, , , "MAXIMUM");
        $sdf_annotate("top.sdf", , , , , "1.0:1.0:1.0");
        $sdf_annotate("top.sdf", m, r);
        $sdf_annotate(, m);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ExpectedModuleInstance);
    CHECK(diags[1].code == diag::ExpectedModuleInstance);
    CHECK(diags[2].code == diag::BadSystemSubroutineArg);
    CHECK(diags[3].code == diag::EmptyArgNotAllowed);
}

TEST_CASE("Tracing automatic vars") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        automatic int i;
        $monitor("%d", i);
        $fstrobe(i, i);
        $dumpvars(0, i);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::AutoVarTraced);
    CHECK(diags[1].code == diag::AutoVarTraced);
    CHECK(diags[2].code == diag::AutoVarTraced);
}

TEST_CASE("Invalid clocking argument") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire clk;
    wire integer i = $bits(@(posedge clk));
    wire logic j = $rose(clk, @clk strong(a));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::TimingControlNotAllowed);
    CHECK(diags[1].code == diag::UnexpectedClockingExpr);
}

TEST_CASE("Hierarchical reference in $bits") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int k = $bits(n.foo);
endmodule

module n;
    int foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::SysFuncHierarchicalNotAllowed);
}

TEST_CASE("Sampled value functions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire clk;
    reg a, b;
    always @(posedge clk) begin
        a <= b & $rose(b);
        a <= b & $fell(b, @clk);
        a <= b & $changed(b, @(posedge clk));
        a <= b & $stable(b, @(posedge clk));
        a <= $sampled(b);
        a <= $past(b, , , @(posedge clk));
        a <= $past(b, 5);
        a <= $past(b, 5, a | b);
        a <= $past(b, 0);
        a <= $past_gclk(b);
        a <= $rose(s.matched);
    end

    sequence s;
        int i;
        $past(i) > 0;
    endsequence
endmodule

module n;
    wire clk;
    global clocking @(posedge clk); endclocking

    reg a, b;
    always @(posedge clk) begin
        a <= $changed_gclk(b);
        a <= $changing_gclk(b);
    end

    assert property (@clk $future_gclk(a || $rising_gclk(b)));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::PastNumTicksInvalid);
    CHECK(diags[1].code == diag::MissingGlobalClocking);
    CHECK(diags[2].code == diag::SampledValueMatched);
    CHECK(diags[3].code == diag::SampledValueLocalVar);
    CHECK(diags[4].code == diag::GlobalSampledValueAssertionExpr);
    CHECK(diags[5].code == diag::GlobalSampledValueNested);
}

TEST_CASE("Sampled value functions with empty trailing arguments") {
    auto tree = SyntaxTree::fromText(R"(
module m(input logic clk);
    logic a, r;
    logic [7:0] x, y;
    always @(posedge clk) begin
        r <= $rose(a,);
        r <= $fell(a,);
        r <= $stable(a,);
        r <= $changed(a,);
        x <= $past(y,,,);
        x <= $past(y,2,,);
    end

    assert property (@(posedge clk) $rose(a,) |-> $past(y,,,) == 0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Global clock sys func") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    n n1();

    wire clk;
    global clocking cb @clk; endclocking
endmodule

module n;
    int i = $global_clock;
    initial begin
        @($global_clock) i++;
    end
endmodule

module o;
    int i;
    initial begin
        @($global_clock) i++;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::GlobalClockEventExpr);
    CHECK(diags[1].code == diag::MissingGlobalClocking);
}

TEST_CASE("Global clocking in cached instance") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    n n1();
    o o1();
endmodule

module n;
    wire clk;
    global clocking cb @clk; endclocking

    p p1();
endmodule

module o;
    p p2();
endmodule

module p;
    int i;
    initial begin
        @($global_clock) i++;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MissingGlobalClocking);
}

TEST_CASE("System call output args in disallowed context") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
    wire j;
    assign j = $ferror(i, i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NonProceduralFuncArg);
}

TEST_CASE("System call output args that a call omits") {
    auto tree = SyntaxTree::fromText(R"(
module m(input logic clk);
    int s, i, x, idx;
    int aa[int];
    string str;
    wire n;

    wire integer w1 = $random;
    int w2, w4;
    bit w3;
    assign w2 = $random();
    assign w3 = $countdrivers(n);
    assign w4 = $sscanf(str, "abc");
    a1: assert property (@(posedge clk) $random != 0);
    always @($random) x = 1;

    wire integer e1 = $random(s);
    int e2, e3, e4;
    assign e2 = $countdrivers(n, i);
    assign e3 = $sscanf(str, "%d", i);
    assign e4 = aa.first(idx);
    a2: assert property (@(posedge clk) $random(s) != 0);
    always @($random(s)) x = 2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::NonProceduralFuncArg);
    CHECK(diags[1].code == diag::NonProceduralFuncArg);
    CHECK(diags[2].code == diag::NonProceduralFuncArg);
    CHECK(diags[3].code == diag::NonProceduralFuncArg);
    CHECK(diags[4].code == diag::AssertionFuncArg);
    CHECK(diags[5].code == diag::EventExpressionFuncArg);
}

TEST_CASE("Coverage system functions") {
    auto tree = SyntaxTree::fromText(R"(
`undef SV_COV_START

module A(input logic x, input logic y);
endmodule

interface Z(input logic x);
endinterface

module top;
    string modName = "A";
    string hierString = "top.a";
    string bad;
    logic x, y;

    A a(.*);
    A b(.*);
    Z z(.*);

    initial begin
        int result;
        real r;
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, "A", "B"); // too many args
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, 4);        // bad type
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, modName);
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, hierString);
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, "A");
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, "B");
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, "top.a");
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, "top.b");
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, "top.c");
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, top.a);
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, top.b);
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, top.c);   // bad hierarchy
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, d);       // undeclared
        result = $coverage_control(`SV_COV_RESET, `SV_COV_TOGGLE, `SV_COV_MODULE, z);       // not a module instance
        bad = $coverage_get_max(23, 10, "top"); // bad return type
        result = $coverage_get_max(23, 10, a);
        result = $coverage_get(23, 10, b);
        result = $coverage_merge(23, "merged_cov");
        result = $coverage_save(23, "merged_cov");
        r = $get_coverage();
        $set_coverage_db_name("coverage.db");
        $load_coverage_db("coverage.db");
    end

    initial begin
        int result;
        result = $coverage_control(0, 0, 0, $root);
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    // The coverage macros are ordinary text macros, so undefining one is fine.
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::TooManyArguments);
    CHECK(diags[1].code == diag::NoImplicitConversion);
    CHECK(diags[2].code == diag::CouldNotResolveHierarchicalPath);
    CHECK(diags[3].code == diag::UndeclaredIdentifier);
    CHECK(diags[4].code == diag::ExpectedModuleInstance);
    CHECK(diags[5].code == diag::NoImplicitConversion);
}

TEST_CASE("Coverage function non-string value argument error") {
    // An identifier that resolves to a non-string value symbol triggers
    // the BadSystemSubroutineArg path in CoverageNameOrHierFunc::checkArguments.
    auto tree = SyntaxTree::fromText(R"(
module top;
    int bad;
    initial begin
        int result;
        result = $coverage_control(0, 0, 0, bad);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadSystemSubroutineArg);
}

TEST_CASE("Coverage function in constant context") {
    // Calling a coverage function in a constant context triggers the
    // notConst eval path.
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int k = $coverage_get_max(0, 0, "top");
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::SysFuncNotConst);
}

TEST_CASE("PLA system tasks") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [0:7] mem[0:3];
    logic [0:7] in;
    logic [0:3] out;
    logic [7:0] memBadOrder1[0:3];
    logic [0:7] memBadOrder2[3:0];
    string      memString[0:3];
    logic [7:0] inBadOrder;
    logic [3:0] outBadOrder;
    int i;
    real r;
    logic a;
    wire [0:3] w;
    const logic [0:3] cv = 0;

    initial begin
        $async$and$plane(mem, in, out);
        $sync$and$array(mem, in, out, r);         // Too many arguments
        $sync$or$array(a, in, out);               // Bad mem type
        $async$nand$plane(memString, in, out);    // Bad mem type
        $sync$nor$array(mem, i, out);             // Bad input type
        $async$and$plane(mem, in, r);             // Bad output type
        $sync$or$array(memBadOrder1, in, out);    // Bad mem bit ordering
        $async$nand$plane(memBadOrder2, in, out); // Bad mem bit ordering
        $sync$nor$array(mem, inBadOrder, out);    // Bad input bit ordering
        $async$and$plane(mem, in, outBadOrder);   // Bad output bit ordering
        $async$and$array(mem, in, w);             // Output must be a variable
        $async$and$array(mem, in, cv);            // Output must be a variable
        $async$and$array(mem, in, out ^ out);     // Output must be a variable
    end
endmodule

module async_array(a1,a2,a3,a4,a5,a6,a7,b1,b2,b3);
    input a1, a2, a3, a4, a5, a6, a7;
    output b1, b2, b3;
    logic [1:7] mem[1:3]; // memory declaration for array personality
    logic b1, b2, b3;
    initial begin
        // set up the personality from the file array.dat
        $readmemb("array.dat", mem);
        // set up an asynchronous logic array with the input
        // and output terms expressed as concatenations
        $async$and$array(mem,{a1,a2,a3,a4,a5,a6,a7},{b1,b2,b3});
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 12);
    CHECK(diags[0].code == diag::TooManyArguments);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
    CHECK(diags[2].code == diag::BadSystemSubroutineArg);
    CHECK(diags[3].code == diag::BadSystemSubroutineArg);
    CHECK(diags[4].code == diag::BadSystemSubroutineArg);
    CHECK(diags[5].code == diag::PlaRangeInAscendingOrder);
    CHECK(diags[6].code == diag::PlaRangeInAscendingOrder);
    CHECK(diags[7].code == diag::PlaRangeInAscendingOrder);
    CHECK(diags[8].code == diag::PlaRangeInAscendingOrder);
    CHECK(diags[9].code == diag::AssignToNet);
    CHECK(diags[10].code == diag::AssignmentToConstVar);
    CHECK(diags[11].code == diag::ExpressionNotAssignable);
}

TEST_CASE("PLA system task literal inputs aren't range checked") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    logic [1:7] mem[1:3];
    logic [1:3] o;
    initial $async$and$array(mem, 7'b1010101, o);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Non-standard system funcs") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo = 0;
    string s = $psprintf("%0d", foo);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NonstandardSysFunc);
}

TEST_CASE("Sampled value functions with clocking in always_comb") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    logic clk;
    logic a, b;
    always_comb begin
        a = $past(b,,,@(posedge clk));
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Assert control functions referencing instances") {
    auto tree = SyntaxTree::fromText(R"(
module M(
    input logic clk,
    input logic rst_b
);
    myprop: assert property(@(posedge clk) disable iff (rst_b) ~1);
endmodule

module top;
    logic clk;
    logic rst_b;

    M m(
        .clk   (clk),
        .rst_b (rst_b)
    );

    initial begin
        $assertoff(0, m);
        $assertoff(0, m.myprop);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("No width warning for randomize method") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    function bit f();
        bit x;
        bit rc = std::randomize(x);
        assert (rc);
        return x;
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Array map method") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module m;
    int A[] = {1,2,3}, B[] = {2,3,5}, C[$];
    bit Compare[];

    initial begin
        A = A.map() with (item + 1); // A = {2,3,4}
        C = A.map(a) with (a + B[a.index]); // C = {4,6,9}
        Compare = A.map(a) with (a == B[a.index]); // Compare = {1,1,0}
    end
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Array map method not allowed in 2017") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int A[] = {1,2,3};
    int B[] = A.map with (item);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::WrongLanguageVersion);
}

TEST_CASE("Assert control functions force hierarchical lookup") {
    auto tree = SyntaxTree::fromText(R"(
module top();
  m m1();
endmodule

module m();
  initial begin
    $assertoff(0, m);
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Scope arguments of $dumpvars, $sdf_annotate, and assertion control tasks search upward "
          "for instances") {
    // Instances in a parent instance can be named by their instance name or
    // definition name [23.8], but other kinds of symbols, such as variables,
    // aren't searched for upward.
    auto tree = SyntaxTree::fromText(R"(
module child;
    initial begin
        $assertoff(0, child, parent, p1, c2);
        $dumpvars(0, child, parent, p1, c2);
        $sdf_annotate("a.sdf", child);
        $sdf_annotate("a.sdf", parent);
        $sdf_annotate("a.sdf", p1);
        $sdf_annotate("a.sdf", c2);
        $dumpvars(0, v);
    end
endmodule

module parent;
    int v;
    child c1();
    child c2();
endmodule

module top;
    parent p1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // The only error is for the variable; the rest are off-by-default
    // warnings about the upward names.
    auto& diags = compilation.getAllDiagnostics();
    std::vector<int> errorLines;
    for (auto& diag : diags) {
        if (diag.code == diag::UpwardHierarchicalName)
            continue;
        CHECK(diag.code == diag::UndeclaredIdentifier);
        errorLines.push_back(int(compilation.getSourceManager()->getLineNumber(diag.location)));
    }
    CHECK(errorLines == std::vector<int>{10});
}

TEST_CASE("Scope arguments of system tasks in a class in $unit name top-level instances") {
    // The class isn't inside any instance, so a top-level instance found by
    // searching upward from it is still an upward match.
    auto tree = SyntaxTree::fromText(R"(
class C;
    task t;
        $printtimescale(top);
        $dumpvars(0, top);
    endtask
endclass

module top;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Weak References") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module m;
    class A;
    endclass

    A a = new;
    weak_reference #(A) ref1 = new (a);
    weak_reference #(A) ref2 = new (a);

    longint l = weak_reference #(A)::get_id(a);

    initial begin
        assert(ref1 != ref2);
        assert(ref1.get() == ref2.get());

        ref1.clear();
        ref2.clear();
    end
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Weak reference errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    weak_reference a;
    weak_reference #(int) b;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::NoDefaultSpecialization);
    CHECK(diags[1].code == diag::WrongLanguageVersion);
    CHECK(diags[2].code == diag::TypeIsNotAClass);
}

TEST_CASE("v1800-2023 clarification: severity system tasks should work in constant functions") {
    auto tree = SyntaxTree::fromText(R"(
function foo(int i);
    assert(i > 10) else $info("Not greater than 10: %0d", i);
    assert(i > 9) else $fatal(2);
endfunction

localparam p = foo(8);
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InfoTask);
    CHECK(diags[1].code == diag::FatalTask);
}

TEST_CASE("Deferred assertion void-returning system funcs allowed regress GH #925") {
    auto tree = SyntaxTree::fromText(R"(
module Test;
  function logic my_func();
    static logic my_var = 1'b1;
    assert final (my_var == 1'b1)
      else $error();
  endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("System function call args are not considered 'top-level' statements") {
    auto tree = SyntaxTree::fromText(R"(
module my_mod;
  function automatic logic my_func();
    my_func = 1'b1;
    assert (my_func === 1'b1)
      else $error("Expect my_func to return 1 but got %0b", my_func);
  endfunction
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowRecursiveImplicitCall;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("$bits of >32bit sized type") {
    auto tree = SyntaxTree::fromText(R"(
logic [7:0] a [2147483647];
localparam p = $bits(a);
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& p = compilation.getCompilationUnits()[0]->find<ParameterSymbol>("p");
    CHECK(p.getValue().integer() == -8);
}

TEST_CASE("$bits on simple integer parameter") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef int my_int_t;
    parameter int P = 5;
    localparam int LP = 10;
    parameter my_int_t R = 42;
    localparam a = $bits(P);
    localparam b = $bits(P+1);
    localparam c = $bits(LP);
    localparam d = $bits(R);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(diags.size() == 4);
    for (auto& d : diags)
        CHECK(d.code == diag::BitsOfIntegerConstant);
}

TEST_CASE("$bits on simple integer parameter: no warn cases") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type T = int, parameter T TP = 5);
    typedef struct packed { logic [7:0] a; logic [7:0] b; } my_t;
    parameter my_t S = '{default: 0};

    // Allow type parameters that happen to be ints
    localparam a = $bits(T);
    localparam b = $bits(S);
    // It will warn in this case, but $bits(T) can be used instead.
    // localparam c = $bits(TP);
    localparam d = $bits(int);

    // Allow signals that are ints
    int x;
    logic [31:0] y;
    byte z;
    localparam e = $bits(x);
    localparam f = $bits(y);
    localparam g = $bits(z);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Restriction on automatic variables in $past") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        automatic int b;
        automatic int c = $past(b, 1, b > 0, @b);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::AutoFromNonProcedural);
    CHECK(diags[1].code == diag::AutoInAssertionClock);
}

TEST_CASE("$isunbounded of non-param name") {
    auto tree = SyntaxTree::fromText(R"(
localparam p = $isunbounded(1 + 1);
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::IsUnboundedParamArg);
}

TEST_CASE("$typename argument errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        string s;
        s = $typename();
        s = $typename(int, int);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::TooFewArguments);
    CHECK(diags[1].code == diag::TooManyArguments);
}

TEST_CASE("$typename hierarchical reference") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam string p = $typename(n.foo);
endmodule

module n;
    int foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::SysFuncHierarchicalNotAllowed);
}

TEST_CASE("$isunbounded argument errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        bit b;
        b = $isunbounded();
        b = $isunbounded(1, 2);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::TooFewArguments);
    CHECK(diags[1].code == diag::TooManyArguments);
}

TEST_CASE("$isunbounded hierarchical reference") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam p = $isunbounded(n.foo);
endmodule

module n;
    int foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(), [](auto& d) {
              return d.code == diag::SysFuncHierarchicalNotAllowed;
          }) == 1);
}

TEST_CASE("$isunbounded with unbounded literal") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam p = $isunbounded($);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::IsUnboundedParamArg);

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("m.p");
    CHECK(p.getValue().integer() == 1);
}

TEST_CASE("Array query function hierarchical reference") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int p1 = $left(n.foo);
    localparam int p2 = $dimensions(n.foo);
endmodule

module n;
    int foo[3];
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(), [](auto& d) {
              return d.code == diag::SysFuncHierarchicalNotAllowed;
          }) == 2);
}

TEST_CASE("Query functions through an interface port") {
    auto tree = SyntaxTree::fromText(R"(
interface I #(parameter int W = 12);
    logic [W-1:0] data;
endinterface

module m(I i);
    localparam int p1 = $bits(i.data);
    localparam int p2 = $left(i.data);
    localparam int p3 = $size(i.data);
    wire [$bits(i.data)-1:0] w;
endmodule

module top;
    I i();
    m u(i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("top.u.p1").getValue().integer() == 12);
    CHECK(root.lookupName<ParameterSymbol>("top.u.p2").getValue().integer() == 11);
    CHECK(root.lookupName<ParameterSymbol>("top.u.p3").getValue().integer() == 12);
}

TEST_CASE("$stacktrace function") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin
        string s;
        $stacktrace;
        s = $stacktrace;
    end

    function automatic void f;
        $stacktrace;
        void'($stacktrace);
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    // A void cast calls a function [13.4.1], so only the bare statement is the task.
    auto& f = compilation.getRoot().lookupName<SubroutineSymbol>("m.f");
    auto& stmts = f.getBody().as<StatementList>().list;
    REQUIRE(stmts.size() == 2);
    CHECK(stmts[0]->as<ExpressionStatement>().expr.type->isVoid());
    CHECK(stmts[1]->as<ExpressionStatement>().expr.type->isString());
}

TEST_CASE("Annex D option system tasks and functions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire n = 1;
    initial begin : baz
        bit f;
        int a, b, c, d, e;
        real r;
        f = $countdrivers(m.n, a, b, c, d, e);
        $list;
        $list(m);
        $input("asdf");
        $key("asdf");
        $nokey;
        $reset;
        $reset(0, 1, 2);
        a = $reset_count;
        b = $reset_value;
        $save("SDF");
        $reset("SDF");
        $incsave("SDF");
        $scope(m.baz);
        r = $scale(m.n);
        $showscopes;
        $showscopes(1);
        $showvars;
        $showvars(a, b[0]);
    end

    logic [1:4] in_mem[100];
    wire i1, i2, i3, i4;
    assign {i1,i2,i3,i4} = $getpattern(in_mem[n]);

    initial begin
        $sreadmemb(in_mem, 0, 1, "SDF");
        $sreadmemh(in_mem, 0, 1, "SDF", "BAZ");
    end

    var v;
    initial begin
        bit b;
        b = $countdrivers(v);
        $list(m.n);
        $showvars(v + 1);
        $sreadmemh(in_mem, 0, 1, "SDF", in_mem);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ExpectedNetRef);
    CHECK(diags[1].code == diag::ExpectedScopeName);
    CHECK(diags[2].code == diag::ExpectedVariableName);
    CHECK(diags[3].code == diag::BadSystemSubroutineArg);
}

TEST_CASE("$countdrivers argument checking") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    wire s;
    wire [3:0] v;
    wire [1:0][3:0] p;
    wire [3:0] a[2];
    wire sa[2];
    wire struct packed { logic a; logic b; } ps;
    logic l;
    logic [3:0] lv;

    bit i;
    initial begin
        // Fine
        i = $countdrivers(s);
        i = $countdrivers(v[1]);
        i = $countdrivers(v[l]);
        i = $countdrivers(p[1][2]);
        i = $countdrivers(a[0][3]);
        i = $countdrivers(sa[1]);

        // Not a scalar net or bit-select
        i = $countdrivers(v);
        i = $countdrivers(p[1]);
        i = $countdrivers(v[2:1]);
        i = $countdrivers(ps.b);

        // Not nets
        i = $countdrivers(l);
        i = $countdrivers(lv[1]);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::ExpectedScalarNetRef);
    CHECK(diags[1].code == diag::ExpectedScalarNetRef);
    CHECK(diags[2].code == diag::ExpectedScalarNetRef);
    CHECK(diags[3].code == diag::ExpectedScalarNetRef);
    CHECK(diags[4].code == diag::ExpectedNetRef);
    CHECK(diags[5].code == diag::ExpectedNetRef);
}

TEST_CASE("$sformat invalid %p call") {
    auto tree = SyntaxTree::fromText(R"(
function void void_fn;
endfunction

module m;
  initial begin
    $sformatf("%p", void_fn());
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::VoidCallValue);
}

TEST_CASE("Format args with type parameter types are not checked -- GH #2173") {
    auto tree = SyntaxTree::fromText(R"(
class formatter #(type T = string);
  typedef T U;
  static function string render(T value, U value2, bit as_time);
    if (as_time) return $sformatf("%0t %0t", value, value2);
    $display(value);
    return $sformatf("%s", value);
  endfunction
endclass

module n #(type T = string, parameter T p = "hello");
  $info("%t", p);
endmodule

module top;
  typedef int arr_t[2];
  string text;
  arr_t arr;
  initial begin
    text = formatter#(string)::render("hello", "world", 0);
    text = formatter#(time)::render($time, 0, 1);
    text = formatter#(arr_t)::render(arr, arr, 0);
  end

  n n1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::FormatMismatchedType);
}

TEST_CASE("Format arg errors don't invalidate the call") {
    auto tree = SyntaxTree::fromText(R"(
module m;
  string s;
  int arr[2];
  function automatic string f;
    $display(arr);
    return $sformatf("%t %d", s);
  endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::FormatUnspecifiedType);
    CHECK(diags[1].code == diag::FormatNoArgument);
    CHECK(diags[2].code == diag::FormatMismatchedType);

    auto& f = compilation.getRoot().lookupName<SubroutineSymbol>("m.f");
    auto& stmts = f.getBody().as<StatementList>().list;
    REQUIRE(stmts.size() == 2);
    CHECK(!stmts[0]->as<ExpressionStatement>().expr.bad());
    CHECK(!stmts[1]->as<ReturnStatement>().expr->bad());
}

TEST_CASE("$sformat eval corner cases") {
    auto tree = SyntaxTree::fromText(R"(
function string f1;
    return "%f %d";
endfunction

function string f2;
    return "%d";
endfunction

function string f3;
    return "%q";
endfunction

module m;
    int a[];
    int b;

    $info($sformatf(f1(), 3.2));
    $info($sformatf(f2(), ));
    $info($sformatf(f2(), 3, 4));
    $info($sformatf(f2(), a));
    $info($sformatf(f2(), b));
    $info($sformatf(f3(), b));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::FormatNoArgument);
    CHECK(diags[1].code == diag::InfoTask);
    CHECK(diags[2].code == diag::InfoTask);
    CHECK(diags[3].code == diag::FormatTooManyArgs);
    CHECK(diags[4].code == diag::FormatMismatchedType);
    CHECK(diags[5].code == diag::ConstEvalNonConstVariable);
    CHECK(diags[6].code == diag::UnknownFormatSpecifier);
    CHECK(diags[7].code == diag::FormatTooManyArgs);
}

TEST_CASE("Array reduction method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real r[];
    initial begin
        void'(r.sum() with (item)); // iterExpr type (real) not integral
        void'(r.sum());             // element type (real) not integral
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ArrayMethodIntegral);
    CHECK(diags[1].code == diag::ArrayMethodIntegral);
}

TEST_CASE("Array reduction method eval corner cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    // Empty array with with-clause: returns zero of iterExpr type
    localparam int empty[] = '{};
    localparam int p1 = empty.sum() with (item * 2);

    // Non-const var used in iterExpr: eval returns null
    int x;
    localparam int arr[] = '{1, 2, 3};
    localparam int p2 = arr.sum() with (item + x);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(),
                        [](auto& d) { return d.code == diag::ConstEvalNonConstVariable; }) >= 1);

    auto& p1 = compilation.getRoot().lookupName<ParameterSymbol>("m.p1");
    CHECK(p1.getValue().integer() == 0);
}

TEST_CASE("Array sort/reverse method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int a; string b; } s_t;
    int a[];
    s_t s[];
    initial begin
        s.sort() with (item);  // iterExpr type (struct) not comparable
        s.sort();              // element type (struct) not comparable
        a.reverse(1);         // too many args for reverse
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ArrayMethodComparable);
    CHECK(diags[1].code == diag::ArrayMethodComparable);
    CHECK(diags[2].code == diag::TooManyArguments);
}

TEST_CASE("Array locator/minmax/unique method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int a; } s_t;
    s_t s[];
    int a[];
    int wa[*];
    initial begin
        a.find();                          // missing with clause
        wa.find_index() with (item > 0);   // wildcard assoc + indexed
        s.min() with (item);               // iterExpr (struct) not comparable
        s.min();                           // element (struct) not comparable
        wa.unique_index() with (item > 0); // wildcard assoc + indexed unique
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::ArrayLocatorWithClause);
    CHECK(diags[1].code == diag::AssociativeWildcardNotAllowed);
    CHECK(diags[2].code == diag::ArrayMethodComparable);
    CHECK(diags[3].code == diag::ArrayMethodComparable);
    CHECK(diags[4].code == diag::AssociativeWildcardNotAllowed);
}

TEST_CASE("Array method eval null paths") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int arr[];
    int aa[string];

    localparam int q1[$] = arr.find() with (item > 0);    // null arr in find eval
    localparam int q2[$] = arr.min();                     // null arr in min eval
    localparam int q3[$] = arr.unique();                  // null arr in unique eval
    localparam int p4 = aa.num();                     // null val in size eval
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(),
                        [](auto& d) { return d.code == diag::ConstEvalNonConstVariable; }) >= 4);
}

TEST_CASE("Associative array method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int aa[string];
    int wild[*];
    string key;
    initial begin
        // AssocArrayDelete
        wild.delete(1, 2);   // too many args
        wild.delete(3.5);    // non-integral arg for wildcard
        aa.delete(key);      // valid delete with key (triggers bindArgument fallback for arr)
        aa.delete();         // valid delete all

        // AssocArrayExists
        aa.exists();         // too few args
        aa.exists("a", "b"); // too many args
        wild.exists(3.5);    // non-integral arg for wildcard

        // AssocArrayTraversal
        aa.first();          // too few args
        aa.first(key, 1);    // too many args
        wild.first(key);     // wildcard - AssociativeWildcardNotAllowed
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::TooManyArguments);              // wild.delete(1, 2)
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);        // wild.delete(3.5)
    CHECK(diags[2].code == diag::TooFewArguments);               // aa.exists()
    CHECK(diags[3].code == diag::TooManyArguments);              // aa.exists("a", "b")
    CHECK(diags[4].code == diag::BadSystemSubroutineArg);        // wild.exists(3.5)
    CHECK(diags[5].code == diag::TooFewArguments);               // aa.first()
    CHECK(diags[6].code == diag::TooManyArguments);              // aa.first(key, 1)
    CHECK(diags[7].code == diag::AssociativeWildcardNotAllowed); // wild.first(key)
}

TEST_CASE("Associative array traversal non-const eval") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int aa[string];
    string k;
    localparam int p = aa.first(k);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(),
                        [](auto& d) { return d.code == diag::SysFuncNotConst; }) >= 1);
}

TEST_CASE("Queue method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int q[$];
    string s;
    initial begin
        q.pop_front(1);    // too many args
        q.push_back();     // too few args
        q.insert();        // too few args (needs 2)
        q.insert(3.5, 1);  // real index is converted
        q.delete(1, 2);    // too many args
        q.delete(3.5);     // real index is converted
        q.delete(s);       // not convertible
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::TooManyArguments);
    CHECK(diags[1].code == diag::TooFewArguments);
    CHECK(diags[2].code == diag::TooFewArguments);
    CHECK(diags[3].code == diag::ConstantConversion);
    CHECK(diags[4].code == diag::TooManyArguments);
    CHECK(diags[5].code == diag::ConstantConversion);
    CHECK(diags[6].code == diag::NoImplicitConversion);
}

TEST_CASE("Queue method out-of-bounds eval") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int f_insert();
        automatic int q[$] = '{1, 2, 3};
        q.insert(5, 42);  // index 5 out of bounds (size 3, max insert is 3)
        return 0;
    endfunction

    function automatic int f_delete();
        automatic int q[$] = '{1, 2, 3};
        q.delete(5);  // index 5 out of bounds (size 3)
        return 0;
    endfunction

    localparam int p1 = f_insert();
    localparam int p2 = f_delete();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(),
                        [](auto& d) { return d.code == diag::ConstEvalDynamicArrayIndex; }) == 2);
}

TEST_CASE("Methods that modify their object require a modifiable lvalue") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int p[3] = '{3, 1, 2};
    const int q[$] = {1, 2, 3};
    const int aa[int] = '{1:2};
    const int d[] = '{1, 2};
    const string s = "abc";

    function automatic void f(const ref int r[$], input int i[$]);
        r.push_back(1);
        i.push_back(1);
    endfunction

    function automatic int g(); return 0; endfunction

    initial begin
        p.sort();
        p.reverse();
        q.rsort();
        q.shuffle();
        q.delete(0);
        q.push_front(1);
        q.insert(0, 1);
        void'(q.pop_back());
        aa.delete(1);
        d.delete();
        s.putc(0, "x");
        s.itoa(1);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 13);
    CHECK(diags[0].code == diag::AssignmentToConstVar);
    CHECK(diags[1].code == diag::CantModifyConst);
    CHECK(diags[2].code == diag::CantModifyConst);
    for (size_t i = 3; i < diags.size(); i++)
        CHECK(diags[i].code == diag::AssignmentToConstVar);
}

TEST_CASE("Queue delete with non-constant index in constant function") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int f();
        int q[$] = {1, 2, 3};
        q.delete($urandom);
        return q.size();
    endfunction

    localparam int p = f();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::SignConversion);
    CHECK(diags[1].code == diag::SysFuncNotConst);
}

TEST_CASE("Iterator index method errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a[];
    int wa[*];
    initial begin
        a.find() with (item.index(1, 2) > 0);  // too many args for index
        a.find() with (item.index(3.5) > 0);   // non-integral arg for index
        wa.find_index() with (item > 0);        // wildcard assoc + indexed
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::TooManyArguments);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
    CHECK(diags[2].code == diag::AssociativeWildcardNotAllowed);
}

TEST_CASE("Iterator index const eval") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int arr[] = '{10, 20, 30};
    localparam int q[$] = arr.find_index() with (item.index() > 0);
    localparam int a[2][3] = '{'{1, 2, 3}, '{4, 5, 6}};
    localparam int b = a.sum with (item.index(2) == 0 ? 1 : 0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Only the first dimension is iterated, so the index of other dimensions isn't constant.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::SysFuncNotConst);

    auto& q = compilation.getRoot().lookupName<ParameterSymbol>("m.q");
    CHECK(q.getValue().toString() == "[1,2]");
}

TEST_CASE("Array map method errors and null eval") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int a[];
    int x;
    initial begin
        a.map(1);   // too many args
        a.map();    // missing with clause
    end

    // null arr in map eval
    localparam int res1[] = a.map() with (item * 2);

    // null cv in map eval (arr is const, but iterExpr uses non-const x)
    localparam int arr[] = '{1, 2, 3};
    localparam int res2[] = arr.map() with (item + x);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(std::count_if(diags.begin(), diags.end(),
                        [](auto& d) { return d.code == diag::ArrayLocatorWithClause; }) == 1);
    CHECK(std::count_if(diags.begin(), diags.end(),
                        [](auto& d) { return d.code == diag::ConstEvalNonConstVariable; }) >= 1);
}

TEST_CASE("$sformat diag locs with escape codes") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module m;
    $info($sformatf("""\x250d""", 3));

    int a[];
    initial begin
        string s;
        s = $sformatf("""\t\n %d \x250d \1 \xf""", a);
        s = $sformatf(""")"
                                     "\n\r\n"
                                     R"(\45d""");
    end
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:3:5: note: $info encountered: 3
    $info($sformatf("""\x250d""", 3));
    ^
source:8:34: warning: no argument provided for '%d' format specifier [-Wformat-no-arg]
        s = $sformatf("""\t\n %d \x250d \1 \xf""", a);
                                 ^~~~~~
source:8:52: warning: value of type 'int$[]' is invalid for '%d' format specifier [-Wformat-type]
        s = $sformatf("""\t\n %d \x250d \1 \xf""", a);
                              ~~                   ^
source:11:1: warning: no argument provided for '%d' format specifier [-Wformat-no-arg]
\45d""");
^~~~
)");
}

TEST_CASE("$deposit system task") {
    auto tree = SyntaxTree::fromText(R"(
module child;
    reg r;
    reg [7:0] byte_r;
    reg [31:0] word_r;
endmodule

module top;
    child ch();

    initial begin
        // Single-bit deposit
        $deposit(ch.r, 1'b0);
        // Multi-bit deposits: value type matches the target width
        $deposit(ch.byte_r, 8'hAB);
        $deposit(ch.word_r, 32'hDEAD_BEEF);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("$deposit system task -- errors") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    reg [7:0] r;
    string s;

    initial begin
        $deposit(r);           // too few arguments
        $deposit(r, 8'h0, 0);  // too many arguments
        $deposit(r, s);        // incompatible type: string vs integral
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::TooFewArguments);
    CHECK(diags[1].code == diag::TooManyArguments);
    CHECK(diags[2].code == diag::NoImplicitConversion);
}

TEST_CASE("$monitor field check regress -- GH #1768") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    typedef struct {
        logic [7:0] a1;
    } s2_t;

    typedef struct {
        s2_t s2;
    } s1_t;

    logic [7:0] a2;
    logic clk;
    s1_t s1;

    initial begin
        forever @(negedge clk) $strobe("%t %m a1=%x", $time, s1.s2.a1);
    end

    initial begin
        forever @(negedge clk) $strobe("%t %m a2=%x", $time, a2);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("$finish argument must be 0 1 or 2") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial $finish(3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadFinishNum);
}

TEST_CASE("Invalid string argument to formatting function") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real r;
    string s;
    initial s = $sformatf(r);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidStringArg);
}

TEST_CASE("$timeunit function requires newer language version") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real t;
    initial t = $timeunit;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::WrongLanguageVersion);
}

TEST_CASE("Iterator index on wildcard associative array") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int aa[*];
    int r[$];
    initial r = aa.find with (item.index > 0);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AssociativeWildcardNotAllowed);
}

TEST_CASE("Invalid string argument to value plusargs") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real r;
    int x;
    initial x = $value$plusargs(r, x);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidStringArg);
}

TEST_CASE("Invalid string argument to swrite and sformat") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real r;
    initial begin
        $swrite(r, "x");
        $sformat(r, "y");
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InvalidStringArg);
    CHECK(diags[1].code == diag::InvalidStringArg);
}

TEST_CASE("Array query functions on instance arrays") {
    auto tree = SyntaxTree::fromText(R"(
interface I #(parameter int W = 8);
    logic [W-1:0] data;
endinterface

module leaf;
endmodule

module sink #(parameter int N = 1) (I b[N]);
    localparam int ps = $size(b);
    localparam int pl = $left(b);
endmodule

module top;
    I ports[4]();
    I desc[7:4]();
    defparam desc[4].W = 16;
    leaf l[2:5][3]();
    wire [3:0] y, a, c;
    and g[3:0] (y, a, c);

    sink #(.N($size(desc))) u(.b(desc));

    localparam int l1 = $left(ports);
    localparam int r1 = $right(ports);
    localparam int lo = $low(desc);
    localparam int hi = $high(desc);
    localparam int inc = $increment(desc);
    localparam int d2 = $dimensions(l);
    localparam int u2 = $unpacked_dimensions(l);
    localparam int s1 = $size(l);
    localparam int s2 = $size(l, 2);
    localparam int s3 = $size(l[3]);
    localparam int gl = $left(g);
    localparam logic [31:0] rep = {$size(ports){8'ha5}};
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 15);
    for (auto& diag : diags)
        CHECK(diag.code == diag::NonstandardInstanceArrayQuery);

    auto& root = compilation.getRoot();
    auto get = [&](std::string_view name) {
        return root.lookupName<ParameterSymbol>(name).getValue().integer();
    };
    CHECK(get("top.u.ps") == 4);
    CHECK(get("top.u.pl") == 0);
    CHECK(get("top.l1") == 0);
    CHECK(get("top.r1") == 3);
    CHECK(get("top.lo") == 4);
    CHECK(get("top.hi") == 7);
    CHECK(get("top.inc") == 1);
    CHECK(get("top.d2") == 2);
    CHECK(get("top.u2") == 2);
    CHECK(get("top.s1") == 4);
    CHECK(get("top.s2") == 3);
    CHECK(get("top.s3") == 3);
    CHECK(get("top.gl") == 3);
    CHECK(get("top.rep") == 0xa5a5a5a5);
}

TEST_CASE("Array query functions on instance arrays -- errors") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module leaf;
endmodule

module other;
    leaf l[3]();
endmodule

module top;
    I one();
    other o();

    localparam int p1 = $size(one);
    localparam int p2 = $size(o.l);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::NotAValue);
    CHECK(diags[1].code == diag::SysFuncHierarchicalNotAllowed);
    CHECK(diags[2].code == diag::NonstandardInstanceArrayQuery);
}

TEST_CASE("%p formatting of empty associative arrays and untagged unions") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    function automatic string f1();
        int aa[int];
        return $sformatf("%p|%0p", aa, aa);
    endfunction

    typedef union {int i; byte b;} u_t;
    function automatic u_t mkb(); u_t u; u.b = 8'd7; return u; endfunction
    function automatic u_t mki(); u_t u; u.i = 9; return u; endfunction

    localparam string s1 = f1();
    localparam u_t ub = mkb();
    localparam u_t ui = mki();
    localparam string s2 = $sformatf("%p", ub);
    localparam string s3 = $sformatf("%p|%0p", ui, ui);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto get = [&](std::string_view name) {
        return root.lookupName<ParameterSymbol>(name).getValue().str();
    };
    CHECK(get("top.s1") == "'{}|'{}");
    CHECK(get("top.s2") == "'{i:7}");
    CHECK(get("top.s3") == "'{i:9}|'{9}");
}

TEST_CASE("Elaboration tasks format byte arrays with no format specifier as strings") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    localparam byte ba[0:1] = '{"o", "k"};
    $info(ba);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
    CHECK(report(diags).find("$info encountered: ok") != std::string::npos);
}

TEST_CASE("$typename of class types includes the scope prefix") {
    auto tree = SyntaxTree::fromText(R"(
package P;
    class C; endclass
    class D #(int N = 1); endclass
endpackage

module top;
    class MC; endclass
    P::C c;
    MC mc;
    P::D#(3) d;

    localparam string s1 = $typename(c);
    localparam string s2 = $typename(mc);
    localparam string s3 = $typename(d);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto get = [&](std::string_view name) {
        return root.lookupName<ParameterSymbol>(name).getValue().str();
    };
    CHECK(get("top.s1") == "P::C");
    CHECK(get("top.s2") == "top.MC");
    CHECK(get("top.s3") == "P::D#(3)");
}

TEST_CASE("Type matching distinguishes signed packed arrays from arrays of signed elements") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    typedef bit signed [3:0] sb4;
    typedef bit signed sb;
    localparam sb4 [1:0] P2 = '1;
    localparam bit signed [1:0][3:0] P3 = '1;
    sb [3:0] v1;
    bit signed [3:0] v2;

    localparam string s1 = $typename(P2);
    localparam string s2 = $typename(P3);
    localparam string s3 = $typename(v1);
    localparam string s4 = $typename(v2);
    localparam bit m1 = type(P2) == type(P3);
    localparam bit m2 = type(v1) == type(v2);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto get = [&](std::string_view name) {
        return root.lookupName<ParameterSymbol>(name).getValue();
    };

    // $typename doesn't distinguish these; this matches other tools.
    CHECK(get("top.s1").str() == "bit signed[1:0][3:0]");
    CHECK(get("top.s2").str() == "bit signed[1:0][3:0]");
    CHECK(get("top.s3").str() == "bit signed[3:0]");
    CHECK(get("top.s4").str() == "bit signed[3:0]");
    CHECK(get("top.m1").integer() == 0);
    CHECK(get("top.m2").integer() == 0);
}

TEST_CASE("v1800-2023: $timeunit and $timeprecision are constant") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
timeunit 100ps / 10fs;
module a_dat;
    timeunit 1ms / 1us;
    localparam int RU = $timeunit($root);
    localparam int RP = $timeprecision($root);
    localparam int UU = $timeunit($unit);
    localparam int UP = $timeprecision($unit);
    localparam int AU = $timeunit;
    localparam int AP = $timeprecision;
    localparam int CU = $timeunit(b_dat.c1);
    localparam int CP = $timeprecision(b_dat.c1);
endmodule

`timescale 10 fs / 1 fs
module b_dat;
    c_dat c1 ();
endmodule

`timescale 1 ns / 1 ns
module c_dat;
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto get = [&](std::string_view name) {
        return root.lookupName<ParameterSymbol>("a_dat."s + std::string(name))
            .getValue()
            .integer()
            .as<int32_t>()
            .value();
    };

    // These match the example output in [20.4.1].
    CHECK(get("RU") == -15);
    CHECK(get("RP") == -15);
    CHECK(get("UU") == -10);
    CHECK(get("UP") == -14);
    CHECK(get("AU") == -3);
    CHECK(get("AP") == -6);
    CHECK(get("CU") == -9);
    CHECK(get("CP") == -9);

    CHECK(compilation.getSimulationTimeUnit() ==
          TimeScaleValue(TimeUnit::Femtoseconds, TimeScaleMagnitude::One));
}

TEST_CASE("Simulation time unit ignores scopes that don't use a time scale") {
    auto run = [](std::vector<std::string_view> texts,
                  std::optional<TimeScale> defaultTimeScale = {}) {
        auto options = optionsFor(LanguageVersion::v1800_2023);
        options.insertOrGet<CompilationOptions>().defaultTimeScale = defaultTimeScale;

        Compilation compilation(options);
        for (auto text : texts)
            compilation.addSyntaxTree(SyntaxTree::fromText(text, options));
        NO_COMPILATION_ERRORS;

        auto& root = compilation.getRoot();
        auto& param = root.lookupName<ParameterSymbol>("top.RU");
        return param.getValue().integer().as<int32_t>().value();
    };

    auto top = R"(
`timescale 1us / 1us
module top;
    localparam int RU = $timeunit($root);
endmodule
)";

    // The built-in std package doesn't count.
    CHECK(run({top}) == -6);

    // Neither do compilation units without a time scale that don't contain
    // anything that depends on one.
    CHECK(run({top, R"(
typedef int foo_t;
localparam int P = 1;
)"}) == -6);

    // But they do count if they contain constructs that use the default time scale.
    CHECK(run({top, R"(
class C;
endclass
)"}) == -9);

    CHECK(run({top, R"(
function automatic int f; return 1; endfunction
)"}) == -9);

    // Explicitly declared time scales always count.
    CHECK(run({top, R"(
timeunit 1ns / 1ps;
)"}) == -12);

    CHECK(run({top, R"(
`timescale 1ns / 10ps
package p;
endpackage
)"}) == -11);

    // A configured default time scale is likewise only used where needed.
    auto def = TimeScale::fromString("1ns/1ps");
    CHECK(run({top, "package p; localparam int P = 1; endpackage"}, def) == -6);
    CHECK(run({top, "package p; task t; endtask endpackage"}, def) == -12);
    CHECK(run({top, "task t; endtask"}, def) == -12);

    // Variables don't need a time step, even with initializers,
    // but nets with delays do.
    CHECK(run({top, "package p; int i; realtime r = 1.5ns; endpackage"}, def) == -6);
    CHECK(run({top, "package p; wire w; endpackage"}, def) == -6);
    CHECK(run({top, "package p; wire #1 w; endpackage"}, def) == -12);
    CHECK(run({top, R"(
package p;
    nettype logic nt;
    nt #1 w;
endpackage
)"},
              def) == -12);

    // Anonymous programs count based on their contents.
    CHECK(run({top, "package p; program; endprogram endpackage"}, def) == -6);
    CHECK(run({top, "package p; program; class C; endclass endprogram endpackage"}, def) == -12);
}

TEST_CASE("Scope arguments accept instance names found by upward lookup") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
`timescale 1ns/1ps
module k;
    initial begin
        int c;
        $printtimescale(k);
        $list(k);
        $scope(k);
        c = $timeunit(k);
        c = $timeprecision(k);
        $dumpports(k);
        c = $coverage_control(1, 1, 1, k);
    end
endmodule

module m;
    k k1();
    initial begin
        int c;
        $printtimescale(m);
        $list(m);
        $scope(m);
        c = $timeunit(m);
        c = $timeprecision(m);
        $dumpports(m);
        c = $coverage_control(1, 1, 1, m);
    end
endmodule

module leaf;
    initial begin
        int c;
        $printtimescale(b);
        $list(b);
        $scope(b);
        c = $timeunit(b);
        c = $timeprecision(b);
        $dumpports(b);
        c = $coverage_control(1, 1, 1, b);
    end
endmodule

module a;
    leaf l();
endmodule

module b;
endmodule
)",
                                     options);

    auto& co = options.insertOrGet<CompilationOptions>();
    co.topModules.emplace("m");
    co.topModules.emplace("a");
    co.topModules.emplace("b");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Scanf format string checking") {
    auto tree = SyntaxTree::fromText(R"(
typedef struct { int a; } us_t;
class C #(type T = int);
    T t;
    function void f(string s);
        void'($sscanf(s, "%s", t));
    endfunction
endclass

module m;
    string s, fmt;
    int i, j, fd;
    logic [7:0] b;
    real r;
    byte ba[4];
    us_t us;
    C #(real) c;
    initial begin
        // Valid uses.
        i = $sscanf(s, "%d %h %x %o %b %c", i, b, i, b, i, b);
        i = $sscanf(s, "%D %H %X %O %B %C %S", i, b, i, b, i, b, s);
        i = $sscanf(s, "%e %f %g %t", r, r, r, r);
        i = $sscanf(s, "%d %f", r, i);
        i = $sscanf(s, "%s %s %s %m", s, b, ba, s);
        i = $sscanf(s, "%u %z %v", i, b, b);
        i = $sscanf(s, "%*d %5d %*10s %3s abc%%", i, s);
        i = $fscanf(fd, "%d:%d", i, j);
        i = $sscanf(s, fmt, i, j, r);
        i = $sscanf(s, "no conversions");

        // Invalid uses.
        i = $sscanf(s, "%d %d", i);
        i = $sscanf(s, "%d", i, j);
        i = $sscanf(s, "%q", i);
        i = $sscanf(s, "%5.2f", r);
        i = $sscanf(s, "%d", us);
        i = $sscanf(s, "%s", r);
        i = $sscanf(s, "%u", r);
        i = $fscanf(fd, "%f", s);
        i = $sscanf(s, "abc %");
        i = $sscanf(s, "%d", );
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 10);
    CHECK(diags[0].code == diag::FormatNoArgument);
    CHECK(diags[1].code == diag::FormatTooManyArgs);
    CHECK(diags[2].code == diag::UnknownFormatSpecifier);
    CHECK(diags[3].code == diag::UnknownFormatSpecifier);
    CHECK(diags[4].code == diag::FormatMismatchedType);
    CHECK(diags[5].code == diag::FormatMismatchedType);
    CHECK(diags[6].code == diag::FormatMismatchedType);
    CHECK(diags[7].code == diag::FormatMismatchedType);
    CHECK(diags[8].code == diag::MissingFormatSpecifier);
    CHECK(diags[9].code == diag::EmptyArgNotAllowed);
}

TEST_CASE("Value plusargs format string checking") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    string s, fmt;
    int i;
    logic [8*32:1] v;
    real r;
    initial begin
        // Valid uses.
        i = $value$plusargs("TEST=%d", i);
        i = $value$plusargs("TEST=%0D", v);
        i = $value$plusargs("TEST=%h", i);
        i = $value$plusargs("TEST=%X", i);
        i = $value$plusargs("TEST=%o", i);
        i = $value$plusargs("TEST=%b", v);
        i = $value$plusargs("FREQ=%f", r);
        i = $value$plusargs("FREQ=%e", r);
        i = $value$plusargs("FREQ=%G", r);
        i = $value$plusargs("NAME=%s", s);
        i = $value$plusargs("NAME=%s", v);
        i = $value$plusargs("PCT%%=%d", i);
        i = $value$plusargs(fmt, i);

        // Invalid uses.
        i = $value$plusargs("TEST=%c", i);
        i = $value$plusargs("TEST=%m", s);
        i = $value$plusargs("TEST=%q", i);
        i = $value$plusargs("TEST=", i);
        i = $value$plusargs("TEST=%d,%d", i);
        i = $value$plusargs("NAME=%s", r);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::PlusArgsInvalidFormat);
    CHECK(diags[1].code == diag::PlusArgsInvalidFormat);
    CHECK(diags[2].code == diag::UnknownFormatSpecifier);
    CHECK(diags[3].code == diag::PlusArgsFormatCount);
    CHECK(diags[4].code == diag::PlusArgsFormatCount);
    CHECK(diags[5].code == diag::FormatMismatchedType);
}

TEST_CASE("Queue insert and delete index argument conversion") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic int f();
        int q[$] = {10, 20, 30};
        real r = 1.5;
        longint big = 64'h1_0000_0000;
        q.insert(r, 99);   // index 2: {10, 20, 99, 30}
        q.insert(big, 5);  // truncated to index 0: {5, 10, 20, 99, 30}
        q.delete(r);       // index 2: {5, 10, 99, 30}
        return q[0] * 1000 + q[2] * 10 + q.size();
    endfunction

    localparam int p = f();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // The conversions only warn, as they would for any input argument.
    for (auto& diag : compilation.getAllDiagnostics())
        CHECK(!diag.isError());

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("m.p");
    CHECK(p.getValue().integer() == 5000 + 990 + 4);
}

TEST_CASE("$scale takes a time value from another module") {
    auto tree = SyntaxTree::fromText(R"(
`timescale 1ns/1ps
module sub;
    time t = 5;
    parameter P = 10;
    string s;
endmodule

`timescale 1us/1ps
module top;
    sub u();
    real r;
    initial begin
        r = $scale(u.t);
        r = $scale(u.P);
        r = $scale(u);
        r = $scale(u.s);
        r = $scale(u.t + 1);
    end
    localparam real C = $scale(u.P);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::NotAValue);
    CHECK(diags[1].code == diag::BadSystemSubroutineArg);
    CHECK(diags[2].code == diag::BadSystemSubroutineArg);
    CHECK(diags[3].code == diag::SysFuncNotConst);
}

TEST_CASE("$getpattern argument must be a memory element") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    logic [1:0] mem[0:3];
    logic [1:0] mem2[2][4];
    logic [1:0] notmem;
    wire a, b, c, d, e, f, g, h;
    assign {a, b} = $getpattern(mem[0]);
    assign {c, d} = $getpattern(mem2[1][2]);
    assign {e, f} = $getpattern(notmem);
    assign {g, h} = $getpattern(mem[0] + 1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ExpectedMemoryElement);
    CHECK(diags[1].code == diag::ExpectedMemoryElement);
}
