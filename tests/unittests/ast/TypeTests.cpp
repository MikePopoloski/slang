// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/Expression.h"
#include "slang/ast/ScriptSession.h"
#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/NetType.h"
#include "slang/ast/types/TypePrinter.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxRewriter.h"

TEST_CASE("Enum declaration") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    enum logic [3:0] {
        A,
        B = 4,
        C
    } someVar;
endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    // Make sure the enum value can be looked up in the parent scope.
    CHECK(instance.find("A"));
    CHECK(instance.find("B"));
    CHECK(instance.find("C"));

    const auto& someVar = instance.memberAt<VariableSymbol>(3);
    REQUIRE(someVar.getType().kind == SymbolKind::EnumType);
    const auto& et = someVar.getType().as<EnumType>();

    auto values = et.values().begin();
    CHECK(values->getValue().integer() == 0);
    values++;
    CHECK(values->getValue().integer() == 4);
    values++;
    CHECK(values->getValue().integer() == 5);
    values++;

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum range declaration") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    enum logic [3:0] {
        A[2],
        B[3:1] = 4,
        C[9:10]
    } e1;

    enum logic [3:0] {
        D[1] = 1
    } e2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& top = compilation.getRoot().find<InstanceSymbol>("Top").body;
    auto get = [&](std::string_view name) {
        return top.find<EnumValueSymbol>(name).getValue().integer();
    };

    CHECK(get("A0") == 0);
    CHECK(get("A1") == 1);
    CHECK(get("B3") == 4);
    CHECK(get("B2") == 5);
    CHECK(get("B1") == 6);
    CHECK(get("C9") == 7);
    CHECK(get("C10") == 8);
    CHECK(get("D0") == 1);

    auto& e1 = top.find<VariableSymbol>("e1");
    CHECK(std::ranges::distance(e1.getType().as<EnumType>().values()) == 7);

    auto& e2 = top.find<VariableSymbol>("e2");
    CHECK(std::ranges::distance(e2.getType().as<EnumType>().values()) == 1);
}

TEST_CASE("Enum initializer restrictions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter logic [3:0] foo = '0;
    parameter struct packed { logic [2:0] asdf; } foo2 = '0;

    enum logic [2:0] { SDF1 = 1 + 1 } e1;           // ok
    enum logic [2:0] { SDF2 = 1'd1 } e2;            // bad
    enum logic [2:0] { SDF3 = 2.0 } e3;             // bad
    enum logic [2:0] { SDF4 = foo } e4;             // ok
    enum logic [2:0] { SDF5 = foo + 1 } e5;         // ok
    enum logic [2:0] { SDF8 = 1 ? foo : '1 } e6;    // ok
    enum logic [2:0] { SDF9 = foo2.asdf } e7;       // ok

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::EnumValueSizeMismatch);
    CHECK(diags[1].code == diag::ValueMustBeIntegral);
}

TEST_CASE("Enum initializer exceeds the constant size limit") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef enum int { A = 1 } e;
endmodule
)");

    CompilationOptions options;
    options.maxConstantSize = 16;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalExceededMaxSize);
}

TEST_CASE("Enum value errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum bit [2:0] { A, B = 'x } e1;            // unknown not allowed
    enum logic [2:0] { C, D = 'x, E } e2;       // incremented 'x not allowed
    enum logic [2:0] { F, G = 3'b111, H } e3;   // overflow
    enum logic [2:0] { I = 2, J = 1, K } e4;    // reuse of value
    enum logic [2:0] { L = 2, M = 2 } e5;       // reuse of value
    enum logic [2:0] { } e6;                    // no members
    enum logic [2:0] { N[4'sb1111] } e7;        // negative range
    enum logic [2:0] { O[3:4'sb1110] } e8;      // negative range
    enum logic [2:0] { P[3:2][2] } e9;          // multidimensional
    enum logic [2:0] { Q[2] = 3'b111 } e10;     // overflow
    enum logic [2:0] { R = 'x, S[1] } e11;      // incremented 'x not allowed
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 11);
    CHECK(diags[0].code == diag::EnumValueUnknownBits);
    CHECK(diags[1].code == diag::EnumIncrementUnknown);
    CHECK(diags[2].code == diag::EnumValueOverflow);
    CHECK(diags[3].code == diag::EnumValueDuplicate);
    CHECK(diags[4].code == diag::EnumValueDuplicate);
    CHECK(diags[5].code == diag::ExpectedDeclarator);
    CHECK(diags[6].code == diag::ValueMustBePositive);
    CHECK(diags[7].code == diag::ValueMustBePositive);
    CHECK(diags[8].code == diag::EnumRangeMultiDimensional);
    CHECK(diags[9].code == diag::EnumValueOverflow);
    CHECK(diags[10].code == diag::EnumIncrementUnknown);
}

TEST_CASE("Enum signed overflow check") {
    // A signed enum whose previous value is -1 shouldn't report overflow.
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum int { A = -1, B, C } e1;
    enum int { D = 2147483647, E } e2;  // max int, next should overflow
    enum byte { F = 126, G, H } e3;    // 126->127->overflow
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& root = compilation.getRoot();
    auto& m = root.lookupName<InstanceSymbol>("m");

    auto& e1 = m.body.lookupName<EnumValueSymbol>("B");
    CHECK(e1.getValue().integer() == 0);
    auto& e1c = m.body.lookupName<EnumValueSymbol>("C");
    CHECK(e1c.getValue().integer() == 1);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::EnumValueOverflow);
    CHECK(diags[1].code == diag::EnumValueOverflow);
}

TEST_CASE("Enum value count limit") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef enum logic [31:0] { BIG[0:99999] } big_e;
endmodule
)");

    CompilationOptions options;
    options.maxEnumValues = 16;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::EnumValueCountExceeded);
}

TEST_CASE("Enum value count limit - scalar members") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef enum { A, B, C, D, E } small_e;
endmodule
)");

    CompilationOptions options;
    options.maxEnumValues = 3;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::EnumValueCountExceeded);
}

TEST_CASE("Enum assignment exception") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    integer i;
    enum {A, B} foo;

    // Would be disallowed because 4-state 'i' forces a 4-state result.
    // We carve out an exception for this.
    initial foo = i != 0 ? A : B;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum value leakage") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(enum { FOO, BAR } asdf = BAR) ();

    function enum {SDF, KJH} foshizzle(enum logic [1:0] { HELLO, GOODBYE } p);
    endfunction

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    CHECK(instance.find("FOO"));
    CHECK(instance.find("BAR"));

    // Try to look up after the parameter but before the function; should fail.
    CHECK(!instance.lookupName("SDF", LookupLocation::before(
                                          instance.memberAt<TransparentMemberSymbol>(0))));

    const auto& foshizzle = instance.memberAt<SubroutineSymbol>(5);
    CHECK(instance.lookupName("SDF", LookupLocation::after(foshizzle)));

    // The formal argument enum should not leak into the containing scope.
    CHECK(!instance.lookupName("HELLO"));

    // Inside the function we should be able to see everything
    CHECK(foshizzle.lookupName("HELLO"));
    CHECK(foshizzle.lookupName("SDF"));
    CHECK(foshizzle.lookupName("BAR"));
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum -- bad value propagation") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module m #(parameter int foo)();
    enum { ASDF = foo, BAR } baz;
    I i[BAR]();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum range literal check") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int foo = 3;
    enum { A[foo:1], B[foo], C[foo+:2] } asdf;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::EnumRangeLiteral);
    CHECK(diags[1].code == diag::EnumRangeLiteral);
    CHECK(diags[2].code == diag::EnumRangeLiteral);
}

TEST_CASE("Packed structs") {
    auto tree = SyntaxTree::fromText(R"(
module Top;

    struct packed {
        logic bar;
        int baz;
        logic [5:1] bif;
    } foo;

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    const auto& foo = instance.memberAt<VariableSymbol>(0);
    REQUIRE(foo.getType().kind == SymbolKind::PackedStructType);

    const auto& structType = foo.getType().as<PackedStructType>();
    CHECK(structType.bitWidth == 38);
    CHECK(structType.isFourState);
    CHECK(!structType.isSigned);
    CHECK(structType.isIntegral());
    CHECK(!structType.isAggregate());

    CHECK(structType.find("bar"));
    CHECK(structType.find("baz"));
    CHECK(structType.find("bif"));
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Packed unions") {
    auto tree = SyntaxTree::fromText(R"(
module Top;

    union packed {
        logic [4:0] bar;
        logic [5:1] bif;
    } foo;

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    const auto& foo = instance.memberAt<VariableSymbol>(0);
    REQUIRE(foo.getType().kind == SymbolKind::PackedUnionType);

    const auto& unionType = foo.getType().as<PackedUnionType>();
    CHECK(unionType.bitWidth == 5);
    CHECK(unionType.isFourState);
    CHECK(!unionType.isSigned);
    CHECK(unionType.isIntegral());
    CHECK(!unionType.isAggregate());

    CHECK(unionType.find("bar"));
    CHECK(unionType.find("bif"));
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Friendly struct/union name printing") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic a; int b; } ps;

    struct packed signed { logic [3:0] x; logic y; } sps;

    union packed { logic [7:0] u8; logic [3:0][1:0] pair; } pu;

    struct { int i; real r; } us;

    union { int i; real r; } uu;

    typedef struct packed { logic b; } my_t;
    my_t named;

    struct { struct { int x; int y; } inner; int z; } nested;

    struct {
        int f0[]; int f1[$]; int f2[*]; int f3[int]; int f4[4];
        int f5; int f6; int f7; int f8; int f9;
    } wide;

    enum logic [1:0] { FOO, BAR, BAZ } ue;

    typedef enum { X, Y } my_enum_t;
    my_enum_t named_enum;

    enum { E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15 } wide_enum;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    TypePrinter printer;
    printer.options.quoteChar = '\'';
    printer.options.anonymousTypeStyle = TypePrintingOptions::FriendlyName;
    printer.options.elideScopeNames = true;

    auto& m = compilation.getRoot().find<InstanceSymbol>("m").body;
    auto typeStr = [&](std::string_view name) {
        printer.clear();
        printer.append(m.find<VariableSymbol>(name).getType());
        return printer.toString();
    };

    CHECK(typeStr("ps") == "'struct packed{logic a, int b}'");

    CHECK(typeStr("sps") == "'struct packed signed{logic[3:0] x, logic y}'");

    CHECK(typeStr("pu") == "'union packed{logic[7:0] u8, logic[3:0][1:0] pair}'");

    CHECK(typeStr("us") == "'struct{int i, real r}'");

    CHECK(typeStr("uu") == "'union{int i, real r}'");

    CHECK(typeStr("named") == "'my_t'");

    CHECK(typeStr("nested") == "'struct{struct{int x, int y} inner, int z}'");

    CHECK(typeStr("wide") ==
          "'struct{int$[] f0, int$[$] f1, int$[*] f2, int$[int] f3, int$[4] f4, ...}'");

    CHECK(typeStr("ue") == "'enum{FOO, BAR, BAZ}'");

    CHECK(typeStr("named_enum") == "'my_enum_t'");

    CHECK(typeStr("wide_enum") ==
          "'enum{E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, ...}'");
}

TEST_CASE("Type printer integral ranges") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum logic [2:0] { A, B } e;
    struct packed { logic [3:0] a; bit b; } s;
    union packed { logic [7:0] u; bit [7:0] v; } u;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    TypePrinter printer;
    printer.options.printIntegralRange = true;
    printer.options.anonymousTypeStyle = TypePrintingOptions::FriendlyName;
    printer.options.elideScopeNames = true;

    auto& m = compilation.getRoot().find<InstanceSymbol>("m").body;
    auto typeStr = [&](std::string_view name) {
        printer.clear();
        printer.append(m.find<VariableSymbol>(name).getType());
        return printer.toString();
    };

    CHECK(typeStr("e") == "enum{A, B} (logic[2:0])");
    CHECK(typeStr("s") == "struct packed{logic[3:0] a, bit b} (logic[4:0])");
    CHECK(typeStr("u") == "union packed{logic[7:0] u, bit[7:0] v} (logic[7:0])");
}

TEST_CASE("Typedefs") {
    auto tree = SyntaxTree::fromText(R"(
module Top;

    typedef logic [3:0] foo_t;
    foo_t f;

    typedef struct packed { logic b; } bar_t;
    bar_t b;

    typedef enum { SDF, BAZ } enum_t;
    parameter enum_t e = BAZ;

    typedef logic [1:0] asdf_t [3];
    parameter asdf_t p = '{ 1, 2, 3 };

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    const auto& f = instance.memberAt<VariableSymbol>(1);
    const Type& type = f.getType().getCanonicalType();
    REQUIRE(type.kind == SymbolKind::PackedArrayType);
    REQUIRE(type.isMatching(instance.memberAt<TypeAliasType>(0).targetType.getType()));

    const Type& barType = instance.memberAt<VariableSymbol>(3).getType().getCanonicalType();
    CHECK(barType.getBitWidth() == 1);
    CHECK(barType.isFourState());

    CHECK(instance.memberAt<ParameterSymbol>(7).getValue().integer() == 1);

    auto& pVal = instance.find<ParameterSymbol>("p").getValue();
    CHECK(pVal.elements().size() == 3);
    CHECK(pVal.elements()[0].integer() == 1);
    CHECK(pVal.elements()[1].integer() == 2);
    CHECK(pVal.elements()[2].integer() == 3);

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Forwarding typedefs") {
    auto tree = SyntaxTree::fromText(R"(
module Top;

    // Forward declared enum
    typedef enum e1_t;
    e1_t e1;
    typedef enum logic [4:0] { SDF, FOO } e1_t;

    // Forward declared struct, multiple forward declarations
    typedef struct s1_t;
    s1_t s;
    typedef struct s1_t;
    typedef s1_t;
    typedef struct packed { logic [9:0] l; } s1_t;

    // Typedef first, then forward decls
    typedef struct packed { logic r; } s2_t;
    typedef s2_t;
    typedef struct s2_t;

    // Forward declared union, multiple forward declarations
    typedef union u1_t;
    u1_t u;
    typedef union u1_t;
    typedef u1_t;
    typedef union packed { logic [9:0] l; } u1_t;

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    const auto& e = instance.memberAt<VariableSymbol>(1);
    const Type& type = e.getType().getCanonicalType();
    REQUIRE(type.kind == SymbolKind::EnumType);
    CHECK(type.getBitWidth() == 5);

    const Type& s1_t = instance.memberAt<VariableSymbol>(5).getType().getCanonicalType();
    CHECK(s1_t.getBitWidth() == 10);

    const auto& s2_t = instance.find<TypeAliasType>("s2_t");
    REQUIRE(s2_t.getFirstForwardDecl());
    REQUIRE(s2_t.getFirstForwardDecl()->getNextForwardDecl());
    REQUIRE(!s2_t.getFirstForwardDecl()->getNextForwardDecl()->getNextForwardDecl());

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Forwarding typedef errors") {
    auto tree = SyntaxTree::fromText(R"(
module Top;

    // These have no actual type and should error.
    typedef enum e1_t;
    typedef enum e1_t;
    typedef e2;

    // Forward declare but get the base type wrong.
    typedef struct s1_t;
    typedef s1_t;

    typedef enum { SDF } s1_t;

    typedef struct s1_t;

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    CHECK(instance.find("e1_t") == nullptr);
    CHECK(instance.find("e2") == nullptr);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UnresolvedForwardTypedef);
    CHECK(diags[1].code == diag::UnresolvedForwardTypedef);
    CHECK(diags[2].code == diag::ForwardTypedefDoesNotMatch);

    CHECK(report(diags) ==
          R"(source:6:18: error: forward typedef 'e1_t' does not resolve to a data type
    typedef enum e1_t;
                 ^
source:7:13: error: forward typedef 'e2' does not resolve to a data type
    typedef e2;
            ^
source:10:20: error: forward typedef basic type 'struct' does not match declaration
    typedef struct s1_t;
                   ^
source:13:26: note: declared here
    typedef enum { SDF } s1_t;
                         ^
)");
}

TEST_CASE("v1800-2023: forward typedefs allowed in type operator and type param assignments") {
    auto tree = SyntaxTree::fromText(R"(
typedef C;
typedef C::T c_t;
var type(C::T) foo;
parameter type PT = C::T;

class C;
    typedef int T;
endclass
)");

    CompilationOptions options;
    options.languageVersion = LanguageVersion::v1800_2023;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Packed arrays") {
    auto tree = SyntaxTree::fromText(R"(
module Top(logic[0:3][2:1] f);

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    const auto& fType = instance.find<NetSymbol>("f").getType();
    CHECK(fType.isPackedArray());
    CHECK(fType.as<PackedArrayType>().range == ConstantRange{0, 3});

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Unpacked array ports") {
    auto tree = SyntaxTree::fromText(R"(
module Top(logic f[3], g, h[0:1]);

endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;

    const auto& fType = instance.find<NetSymbol>("f").getType();
    CHECK(fType.isUnpackedArray());
    CHECK(fType.as<FixedSizeUnpackedArrayType>().range == ConstantRange{0, 2});

    const auto& gType = instance.find<NetSymbol>("g").getType();
    CHECK(!gType.isUnpackedArray());

    const auto& hType = instance.find<NetSymbol>("h").getType();
    CHECK(hType.isUnpackedArray());
    CHECK(hType.as<FixedSizeUnpackedArrayType>().range == ConstantRange{0, 1});

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Unpacked array kinds") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real a[][3];
    real b[*];
    real c[int];
    real d[$];
    real e[$:9999];
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& a = compilation.getRoot().lookupName<VariableSymbol>("m.a").getType();
    CHECK(a.kind == SymbolKind::DynamicArrayType);
    CHECK(a.getArrayElementType()->toString() == "real$[0:2]");

    auto& b = compilation.getRoot().lookupName<VariableSymbol>("m.b").getType();
    CHECK(b.kind == SymbolKind::AssociativeArrayType);
    CHECK(b.getArrayElementType()->toString() == "real");
    CHECK(b.getAssociativeIndexType() == nullptr);

    auto& c = compilation.getRoot().lookupName<VariableSymbol>("m.c").getType();
    CHECK(c.kind == SymbolKind::AssociativeArrayType);
    CHECK(c.getArrayElementType()->toString() == "real");
    REQUIRE(c.getAssociativeIndexType());
    CHECK(c.getAssociativeIndexType()->toString() == "int");

    auto& d = compilation.getRoot().lookupName<VariableSymbol>("m.d").getType();
    CHECK(d.kind == SymbolKind::QueueType);
    CHECK(d.getArrayElementType()->toString() == "real");
    CHECK(d.as<QueueType>().maxBound == 0);

    auto& e = compilation.getRoot().lookupName<VariableSymbol>("m.e").getType();
    CHECK(e.kind == SymbolKind::QueueType);
    CHECK(e.getArrayElementType()->toString() == "real");
    CHECK(e.as<QueueType>().maxBound == 9999);
}

TEST_CASE("Associative array -- invalid index type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    real a[struct { int i; }];

    typedef struct { int i; } t;
    real b[t]; // this is ok

    typedef struct { real r[3][*]; } t2;
    int c[t2]; // invalid

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::CannotDeclareType);
    CHECK(diags[1].code == diag::InvalidAssociativeIndexType);
}

TEST_CASE("Invalid unpacked dimensions") {
    auto tree = SyntaxTree::fromText(R"(
module Top(logic f[3'b1x0],
           g[-1],
           h[72'hffffffffffffffffff],
           i[0]);

    struct packed { logic j[3]; } foo;

endmodule
)");

    Compilation compilation;
    evalModule(tree, compilation);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::ValueMustNotBeUnknown);
    CHECK(diags[1].code == diag::ValueMustBePositive);
    CHECK(diags[2].code == diag::ValueOutOfRange);
    CHECK(diags[3].code == diag::ValueMustBePositive);
    CHECK(diags[4].code == diag::PackedMemberNotIntegral);

    CHECK("\n" + report(diags) == R"(
source:2:20: error: value must not have any unknown bits
module Top(logic f[3'b1x0],
                   ^~~~~~
source:3:14: error: value must be positive
           g[-1],
             ^~
source:4:14: error: 72'hffffffffffffffffff is out of allowed range (-2147483648 to 2147483647)
           h[72'hffffffffffffffffff],
             ^~~~~~~~~~~~~~~~~~~~~~
source:5:14: error: value must be positive
           i[0]);
             ^
source:7:27: error: packed members must be of integral type (not 'logic$[3]')
    struct packed { logic j[3]; } foo;
                          ^~~~
)");
}

TEST_CASE("Typedef AKA in diagnostics") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { logic a; } asdf;
    typedef asdf blah;
    blah b;
    int i = b;

    typedef logic[3:0] test1;
    typedef test1 test2[3];
    test2 t;
    chandle j = t;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK("\n" + report(diags) == R"(
source:6:11: error: value of type 'blah' (aka 'asdf') cannot be assigned to type 'int'
    int i = b;
          ^ ~
source:11:15: error: value of type 'test2' (aka 'logic[3:0]$[3]') cannot be assigned to type 'chandle'
    chandle j = t;
              ^ ~
)");
}

TEST_CASE("Type matching") {
    std::vector<std::shared_ptr<SyntaxTree>> savedTrees;

    Compilation compilation;
    auto& scope = compilation.createScriptScope();

    auto declare = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        savedTrees.push_back(tree);
        scope.addMembers(tree->root());
    };

    auto typeof = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        ASTContext context(scope, LookupLocation::max);
        return Expression::bind(tree->root().as<ExpressionSyntax>(), context).type;
    };

    // [6.22.1] - Matching types
    auto matching = [&](const std::string& lhs, const std::string& rhs) {
        // All matching types are also equivalent; check that here.
        auto lt = typeof(lhs);
        auto rt = typeof(rhs);
        bool result = lt->isMatching(*rt);
        if (result) {
            CHECK(result == lt->isEquivalent(*rt));
        }
        return result;
    };

    declare("typedef bit bit_t;");
    declare("typedef struct { logic l; } type1_t;");
    declare("typedef type1_t type2_t;");
    declare("typedef struct { logic l; } type3_t;");

    // a) Built-in types match themselves.
    declare("bit a;");
    declare("bit b;");
    declare("logic c;");
    declare("reg d;");
    declare("real e;");
    declare("realtime f;");
    CHECK(matching("a", "b"));
    CHECK(matching("a", "a"));
    CHECK(matching("b", "a"));
    CHECK(!matching("b", "c"));
    CHECK(matching("c", "d"));
    CHECK(matching("e", "f"));

    // b) Typedefs match their unwrapped types.
    declare("bit_t bt;");
    declare("type1_t t1;");
    declare("type2_t t2;");
    CHECK(matching("bt", "a"));
    CHECK(matching("t1", "t2"));

    // c) Anonymous enums / structs match themselves and none others.
    declare("struct packed {int A; int B;} AB1, AB2;");
    declare("struct packed {int A; int B;} AB3;");
    CHECK(matching("AB1", "AB2"));
    CHECK(!matching("AB1", "AB3"));

    // d) Typedefs for enums / structs match themselves and none others.
    declare("type1_t u1;");
    declare("type3_t u3;");
    CHECK(!matching("u1", "u3"));

    // e) Simple bit vector matches built-in types
    declare("bit signed [7:0] BYTE;");
    declare("bit signed [0:7] NOTBYTE;");
    declare("byte realByte;");
    CHECK(matching("BYTE", "realByte"));
    CHECK(!matching("NOTBYTE", "realByte"));

    // f) Matching array types
    declare("byte memBytes[256];");
    declare("bit signed [7:0] myMemBytes[256];");
    declare("logic [1:0][3:0] nibbles;");
    declare("logic [7:0] myNibbles;");
    declare("logic [3:0] fooArray;");
    declare("logic [0:3] reverseFoo;");
    declare("logic da1[];");
    declare("bit da2[];");
    declare("logic da3[];");
    declare("bit aa1[int];");
    declare("bit aa2[*];");
    declare("bit aa3[string];");
    declare("bit aa4[int];");
    declare("logic q1[$:1];");
    declare("logic q2[$];");
    declare("logic q3[$:1];");
    declare("logic q4[$];");
    CHECK(matching("memBytes", "myMemBytes"));
    CHECK(!matching("nibbles", "myNibbles"));
    CHECK(!matching("fooArray", "reverseFoo"));
    CHECK(!matching("da1", "da2"));
    CHECK(matching("da1", "da3"));
    CHECK(!matching("da1", "myMemBytes"));
    CHECK(!matching("aa1", "aa2"));
    CHECK(!matching("aa2", "aa1"));
    CHECK(!matching("aa1", "aa3"));
    CHECK(matching("aa1", "aa4"));
    CHECK(!matching("q1", "q2"));
    CHECK(matching("q1", "q3"));
    CHECK(matching("q2", "q4"));
    CHECK(!matching("q1", "da1"));

    // g) Adding default signedness keyword doesn't change anything
    declare("byte signed stillRealByte;");
    declare("byte unsigned notRealByte;");
    CHECK(matching("realByte", "stillRealByte"));
    CHECK(!matching("realByte", "notRealByte"));

    // h) Types imported from packages still match.
    declare("package p; typedef logic[3:0] some_type; some_type st; endpackage");
    declare("import p::some_type;");
    declare("some_type st2;");
    CHECK(matching("p::st", "st2"));

    // Special case for keyword integer types that have signing applied.
    declare("byte signed byteSigned2;");
    declare("byte unsigned byteUnsigned2;");
    declare("bit signed ls2;");
    declare("bit signed ls3;");
    CHECK(matching("stillRealByte", "byteSigned2"));
    CHECK(matching("byteUnsigned2", "notRealByte"));
    CHECK(matching("ls2", "ls3"));

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Type equivalence") {
    std::vector<std::shared_ptr<SyntaxTree>> savedTrees;

    Compilation compilation;
    auto& scope = compilation.createScriptScope();

    auto declare = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        savedTrees.push_back(tree);
        scope.addMembers(tree->root());
    };

    auto typeof = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        ASTContext context(scope, LookupLocation::max);
        return Expression::bind(tree->root().as<ExpressionSyntax>(), context).type;
    };

    // [6.22.2] - Equivalent types
    auto equiv = [&](const std::string& lhs, const std::string& rhs) {
        return typeof(lhs)->isEquivalent(*typeof(rhs));
    };

    // b) Anonymous enum / unpacked struct is equivalent only in same decl.
    declare("struct {int A; int B;} AB1, AB2;");
    declare("struct {int A; int B;} AB3;");
    declare("enum {eA, eB} e1, e2;");
    declare("enum {eC, eD} e3;");
    CHECK(equiv("AB1", "AB2"));
    CHECK(!equiv("AB1", "AB3"));
    CHECK(equiv("e1", "e2"));
    CHECK(!equiv("e2", "e3"));

    // c) All integral types are equivalent if they have the same signedness, four state, and bit
    // width.
    declare("bit signed [7:0] BYTE;");
    declare("struct packed signed {bit[3:0]a,b;} uint8;");
    declare("struct packed signed {logic[3:0]a,b;} uint8_4st;");
    CHECK(equiv("BYTE", "uint8"));
    CHECK(!equiv("BYTE", "uint8_4st"));

    // d) Unpacked arrays are equivalent if they have the same element type and size.
    declare("bit [9:0] A[0:5];");
    declare("bit [1:10] B[6];");
    declare("typedef bit [10:1] uint10;");
    declare("uint10 C[6:1];");
    declare("bit [10:0] D[0:5];");
    declare("bit [9:0] E[0:6];");
    declare("bit [9:0] F[$];");
    declare("bit [1:10] G[$];");
    declare("bit [9:0] H[*];");
    declare("bit [1:10] I[int];");
    declare("bit [1:10] J[bit signed[31:0]];");
    declare("bit [1:10] K[];");
    declare("bit [9:0] L[];");
    CHECK(equiv("A", "B"));
    CHECK(equiv("B", "C"));
    CHECK(equiv("C", "A"));
    CHECK(!equiv("D", "A"));
    CHECK(!equiv("E", "A"));
    CHECK(equiv("F", "G"));
    CHECK(!equiv("F", "H"));
    CHECK(!equiv("H", "I"));
    CHECK(equiv("I", "J"));
    CHECK(equiv("K", "L"));

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Assignment compatibility") {
    std::vector<std::shared_ptr<SyntaxTree>> savedTrees;

    Compilation compilation;
    auto& scope = compilation.createScriptScope();

    auto declare = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        savedTrees.push_back(tree);
        scope.addMembers(tree->root());
    };

    auto typeof = [&](const std::string& source) {
        auto tree = SyntaxTree::fromText(source);
        ASTContext context(scope, LookupLocation::max);
        return Expression::bind(tree->root().as<ExpressionSyntax>(), context).type;
    };

    // [6.22.3] - Assignment compatibility
    auto compat = [&](const std::string& lhs, const std::string& rhs) {
        return typeof(lhs)->isAssignmentCompatible(*typeof(rhs));
    };

    declare("bit [9:0] A[0:5];");
    declare("bit [9:0] B[$];");
    declare("bit [1:10] C[$];");
    declare("bit [9:0] D[*];");
    declare("bit [1:10] E[int];");
    declare("bit [1:10] F[];");
    declare("bit [9:0] G[];");
    CHECK(compat("A", "B"));
    CHECK(compat("B", "A"));
    CHECK(!compat("C", "D"));
    CHECK(!compat("D", "F"));
    CHECK(compat("F", "A"));
    CHECK(compat("A", "G"));
    CHECK(!compat("G", "D"));
}

TEST_CASE("$typename") {
    ScriptSession session;

    session.eval(R"(
typedef bit node;
node [2:0] X;
int signed Y;
logic [3:0][1:4] foo[$][][4][*][logic[3:0]][2:1][$:99];

package A;
    enum {A,B,C=99} X;
    typedef bit [9:1'b1] word;
endpackage : A

import A::*;
module top;
    if (1) begin : foo
        typedef struct {node A,B;} AB_t;
        AB_t AB[10];
        struct {node A,B;} bar;
    end
    typedef enum{J,K} e_t;
    e_t baz;
    wire [-1:0] asdf;
endmodule
)");

    // Force the compilation to create top-level instances before we try to
    // query their names via hierarchical path.
    session.compilation.getRoot();

    auto tn = [&](auto& name) { return session.eval("$typename("s + name + ")"s).str(); };

    CHECK(tn("node") == "bit");
    CHECK(tn("X") == "bit[2:0]");
    CHECK(tn("Y") == "int");
    CHECK(tn("A::X") == "enum{A=32'sd0,B=32'sd1,C=32'sd99}A::e$1");
    CHECK(tn("A::word") == "bit[9:1]");
    CHECK(tn("top.foo.AB") == "struct{bit A;bit B;}top.foo.AB_t$[0:9]");
    CHECK(tn("top.foo.bar") == "struct{bit A;bit B;}top.foo.s$2");
    CHECK(tn("foo") == "logic[3:0][1:4]$[$][][0:3][*][logic[3:0]][2:1][$:99]");
    CHECK(tn("top.baz") == "enum{J=32'sd0,K=32'sd1}top.e_t");
    CHECK(tn("top.J") == "enum{J=32'sd0,K=32'sd1}top.e_t");
    CHECK(tn("top.asdf") == "logic[-1:0]");

    NO_SESSION_ERRORS;
}

TEST_CASE("Identical enums in different compilation units") {
    // It's expected that this should work, even though technically
    // the enums are defined in different compilation units and therefore
    // would not strictly be considered matching.
    auto tree1 = SyntaxTree::fromText(R"(
typedef enum logic [3:0] {
    A = 3, B = 7, EF = 6
} foo_t;

module m(input foo_t f);
endmodule
)");

    auto tree2 = SyntaxTree::fromText(R"(
typedef enum logic [3:0] {
    A = 3, B = 7, EF = 6
} foo_t;

module top;
    foo_t f = EF;
    m m1(.f(f));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree1);
    compilation.addSyntaxTree(tree2);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Packed dimensions on struct / union / enum") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic [3:0] a; int b; } [4:1] s;
    union packed { logic [3:0] a; bit [1:4] b; } [4:1] u;
    enum { A, B, C } [4:1] e;

    initial e[1] = A;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    for (auto& name : {"s"s, "u"s, "e"s}) {
        auto& type = m.find<VariableSymbol>(name).getType();
        REQUIRE(type.isPackedArray());
        CHECK(type.as<PackedArrayType>().range.upper() == 4);
    }
}

TEST_CASE("Packed array errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef logic [31:0] int_t;
    int_t [31:0][80:0][99:0][128:0] asdf;

    typedef real r_t;
    r_t [3:0] foo;

    logic [12] asdfasdf;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::PackedTypeTooLarge);
    CHECK(diags[1].code == diag::PackedArrayNotIntegral);
    CHECK(diags[2].code == diag::PackedDimsRequireFullRange);
}

TEST_CASE("Unpacked struct/union errors") {
    auto tree = SyntaxTree::fromText(R"(
interface I; endinterface

module m;
    struct signed { int i; } s1;
    struct { int i; } [3:0] s2;
    union unsigned { int j; } u1;
    union { int i; } [3:0] u2;
    union { virtual interface I i; int j[]; } u3;
    struct tagged { int i; } s3;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::UnpackedSigned);
    CHECK(diags[1].code == diag::PackedDimsOnUnpacked);
    CHECK(diags[2].code == diag::UnpackedSigned);
    CHECK(diags[3].code == diag::PackedDimsOnUnpacked);
    CHECK(diags[4].code == diag::VirtualInterfaceUnionMember);
    CHECK(diags[5].code == diag::InvalidUnionMember);
    CHECK(diags[6].code == diag::TaggedStruct);
}

TEST_CASE("Array elements max size") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [2147483647:0] pa;
    logic ua [2147483647:0];
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::PackedTypeTooLarge);
    CHECK(diags[1].code == diag::ArrayDimTooLarge);
}

TEST_CASE("Unpacked array assignment") {
    auto tree = SyntaxTree::fromText(R"(
 module test;
     localparam int a [1:0] = {1, 2};
     localparam int b [0:2] = a;
     int A[10:1];
     int C[24:1];
     assign A = C;
 endmodule
 )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::BadAssignment);
    CHECK(diags[1].code == diag::BadAssignment);
}

TEST_CASE("Unpacked array/struct bit-streaming types") {
    auto tree = SyntaxTree::fromText(R"(
 module test;
     event a;
     localparam bits_a = $bits(a);
     event b [3:0];
     localparam bits_b = $bits(b);
     struct { event a; } c;
     localparam bits_c = $bits(c);
 endmodule
 )");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::BitsNotBitstream);
    CHECK(diags[1].code == diag::BitsNotBitstream);
    CHECK(diags[2].code == diag::BitsNotBitstream);
}

TEST_CASE("Enum value out of range") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum logic[1:0] { a=4, b=1/0} foo1;
    enum bit signed[0:1] { c=2, d=-3} foo2;
    localparam logic [99:0] p1 = 66'b10 << 64;
    localparam logic [99:0] p2 = 66'h3;
    localparam logic [99:0] p3 = 66'hx;
    localparam logic [65:0] p4 = 66'hx;
    localparam logic [9:0] p5 = 10'bz;
    enum logic signed[3:0] { e=p1, f=p2, g=p3, h=p4, i=p5} foo3;
    localparam logic [69:0] p6 = 70'h1;
    enum bit[64:0] {j=p6} foo4;
    enum logic[1:0] {k=0, l='hx, m='bz, n='bx01} foo5;
    enum logic[1:0] {o={30'bx, 2'b01}, p={30'b1x, 2'b01}, q={30'bxz, 2'b01}} foo6;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    const int numOfErrors = 7; // a, c, d, e, g, p, q
    REQUIRE(diags.size() == numOfErrors);
    for (int i = 0; i < numOfErrors; i++)
        CHECK(diags[i].code == diag::EnumValueOutOfRange);
}

TEST_CASE("Virtual interface compatibility regression") {
    auto tree = SyntaxTree::fromText(R"(
class uvm_resource_db #(type T);
  static function bit read_by_name(inout T val);
    return 1;
  endfunction
endclass

interface clk_gen_if(
    output bit       valid,
    output bit       clk,
    input      [7:0] out,
    output bit [7:0] in
);
endinterface: clk_gen_if

module env;
    virtual clk_gen_if m_if;
    function void connect_phase();
        assert(uvm_resource_db#(virtual clk_gen_if)::read_by_name(m_if));
    endfunction: connect_phase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum base error regress GH #414") {
    auto tree = SyntaxTree::fromText(R"(
enum DataWidth { CORE_STATUS, TEST_RESULT, WRITE_GPR } signature_type_t;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Tagged unions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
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
        chandle baz;
        int bar[];
    } Instr;

    typedef union tagged {
        void Invalid;
        int Valid;
    } VInt;

    typedef union tagged packed {
        struct packed {
            bit [4:0] reg1, reg2, regd;
        } Add;
        union tagged packed {
            bit [9:0] JmpU;
            struct packed {
                bit [1:0] cc;
                bit [9:0] addr;
            } JmpC;
        } Jmp;
    } InstrPacked;

    typedef union tagged packed {
        void Invalid;
        int Valid;
    } VIntPacked;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum used in uninstantiated module -- regress") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter foo);
    typedef enum logic[foo-1:0] { A, B } et;
    int i = A;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Virtual interfaces with clocking blocks") {
    auto tree = SyntaxTree::fromText(R"(
interface SyncBus( input logic clk );
    wire a, b, c;
    clocking sb @(posedge clk);
        input a;
        output b;
        inout c;
    endclocking
endinterface

typedef virtual SyncBus VI;

task do_it( VI v );
    if( v.sb.a == 1 )
        v.sb.b <= 0;
    else
        v.sb.c <= ##1 1;
endtask

module top;
    logic clk;
    SyncBus b1( clk );
    SyncBus b2( clk );

    initial begin
        static VI v[2] = '{ b1, b2 };
        repeat( 20 )
            do_it( v[ $urandom_range( 0, 1 ) ] );
    end
endmodule

interface A_Bus( input logic clk );
    wire req, gnt;
    wire [7:0] addr, data;

    clocking sb @(posedge clk);
        input gnt;
        output req, addr;
        inout data;
        property p1; gnt ##[1:3] data > 0; endproperty
    endclocking

    modport DUT ( input clk, req, addr,
                  output gnt,
                  inout data );

    modport STB ( clocking sb );

    modport TB ( input gnt,
                 output req, addr,
                 inout data );
endinterface

module dev1(A_Bus.DUT b);
endmodule

module dev2(A_Bus.DUT b);
endmodule

module top2;
    logic clk;
    A_Bus b1( clk );
    A_Bus b2( clk );

    dev1 d1( b1 );
    dev2 d2( b2 );

    T tb( b1, b2 );
endmodule

program T (A_Bus.STB b1, A_Bus.STB b2 );
    typedef virtual A_Bus.STB SYNCTB;

    task request( SYNCTB s );
        s.sb.req <= 1;
    endtask

    task wait_grant( SYNCTB s );
        wait( s.sb.gnt == 1 );
    endtask

    task drive(SYNCTB s, logic [7:0] adr, data );
        if( s.sb.gnt == 0 ) begin
            request(s);
            wait_grant(s);
        end

        s.sb.addr <= adr;
        s.sb.data <= data;

        repeat(2) @s.sb;
        s.sb.req <= 0;
    endtask

    typedef logic [7:0] addr_t;

    assert property (b1.sb.p1);
    initial begin
        drive( b1, addr_t'($random), addr_t'($random) );
        drive( b2, addr_t'($random), addr_t'($random) );
    end
endprogram
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Virtual interfaces with nested hierarchical names") {
    auto tree = SyntaxTree::fromText(R"(
interface clk_generator(output logic clk);
realtime period;
initial begin
    clk = 0;
    period = 0ns;
    forever begin
        if (period != 0ns) begin
            #(period/2) clk = 1;
            #(period/2) clk = 0;
        end else begin
            clk = 0;
            @(period);
        end
    end
end
endinterface

interface testbench(output logic clk_slow, output logic clk_fast);
    clk_generator bus_clk_slow(
        .clk(clk_slow)
    );
    clk_generator bus_clk_fast(
        .clk(clk_fast)
    );
endinterface

class TB;
    virtual testbench tb_intf;

    task run();
        tb_intf.bus_clk_slow.period = 10ns;
        #1us;
        tb_intf.bus_clk_fast.period = 2ns;
        #1us;
        tb_intf.bus_clk_slow.period = 0ns;
    endtask
endclass

module top;
    logic clk_100;
    logic clk_500;

    testbench testbench(
        .clk_slow (clk_100),
        .clk_fast (clk_500)
    );

    initial begin
        TB tb;
        tb = new();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Typedef + type param colon access regress GH #471") {
    auto tree = SyntaxTree::fromText(R"(
class C #(type T);
    typedef T obj_type;
    function obj_type create();
        return obj_type::type_id::create();
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("rand_mode on dynamic array regress GH #478") {
    auto tree = SyntaxTree::fromText(R"(
class r;
    rand bit v[];
    function void pre_randomize();
        v.rand_mode(0);
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("virtual interfaces in uninstantiated modules GH #481") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    virtual bus_intf _bus;
    function new(virtual bus_intf bus);
        _bus = bus;
    endfunction
    function void set_intf(virtual bus_intf bus);
        _bus = bus;
    endfunction
endclass

interface bus_intf;
endinterface

interface tb_intf(
    bus_intf bus
);
    C c;
    initial begin
        c = new(bus);
        c.set_intf(bus);
        c._bus = bus;
    end
endinterface

module top;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("virtual interfaces member access via nested member") {
    auto tree = SyntaxTree::fromText(R"(
interface clk_generator(output logic clk);
realtime period;
initial begin
    clk = 0;
    period = 0ns;
    forever begin
        if (period != 0ns) begin
            #(period/2) clk = 1;
            #(period/2) clk = 0;
        end else begin
            clk = 0;
            @(period);
        end
    end
end
endinterface

interface testbench(output logic clk_slow, output logic clk_fast);
    clk_generator bus_clk_slow(
        .clk(clk_slow)
    );
    clk_generator bus_clk_fast(
        .clk(clk_fast)
    );
endinterface

class TB;
    virtual testbench tb_intf[$];

    task run();
        foreach (tb_intf[i]) begin
            fork
                automatic int j = i;
                begin
                    tb_intf[j].bus_clk_slow.period = 10ns;
                    #1us;
                    tb_intf[j].bus_clk_fast.period = 2ns;
                    #1us;
                    tb_intf[j].bus_clk_slow.period = 0ns;
                end
             join_none
        end
        wait fork;
    endtask
endclass

module top;
    logic [1:0] clk_100;
    logic [1:0] clk_500;

    testbench testbench0(
        .clk_slow (clk_100[0]),
        .clk_fast (clk_500[0])
    );

    testbench testbench1(
        .clk_slow (clk_100[1]),
        .clk_fast (clk_500[1])
    );

    initial begin
        TB tb;
        tb = new();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Invalid enum base regress GH #472") {
    auto tree = SyntaxTree::fromText(R"(
package pkg;
    typedef enum node [3:0] {
        IDLE    = 4'h0,
        NOTIDLE
    } CXDB_SM_t;

    typedef enum node [15:0] {
        BP_IDLE    = 16'(1<<IDLE),
        BP_NOTIDLE = 16'(1<<NOTIDLE)
    } CXDB_BP_SM_t;
endpackage

module test
import pkg::*;
#(parameter bit A = 0) ();
localparam logic [3:0] SM_IDLE = A ? BP_IDLE : IDLE;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Intermittent enum label failure GH #487") {
    auto tree = SyntaxTree::fromText(R"(
`ifdef TWOSTATE
    typedef bit node;
`else
    typedef logic node;
`endif

typedef enum node [3:0] {
    IDLE = 4'h0,
    NOTIDLE
} sm_t;

typedef enum node [15:0] {
    BP_IDLE    = 16'(1<<IDLE),
    BP_NOTIDLE = 16'(1<<NOTIDLE)
} bp_sm_t;

module top;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Virtual interface assignment compatiblity error") {
    auto tree = SyntaxTree::fromText(R"(
interface A #(parameter A, B);
endinterface

module m;
    virtual A #(1,2) a1;
    virtual A #(3,4) a2;
    initial a1 = a2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("Hierarchical name in type reference") {
    auto tree = SyntaxTree::fromText(R"(
module n;
    logic [17:1] foo;
endmodule

module m;
    var type(n.foo) asdf = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::TypeRefHierarchical);
}

TEST_CASE("Type reference through an interface port") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic [17:1] foo;
endinterface

module m(I i);
    var type(i.foo) asdf = 1;
endmodule

module top;
    I i();
    m u(i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Virtual interface parameter resolution regress GH #510") {
    auto tree = SyntaxTree::fromText(R"(
interface I #(A=1);
endinterface

class C #(A=1);
   virtual I #(.A(A)) intf;
   function void f(virtual I #(.A(A)) ifc);
      intf = ifc;
   endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Virtual interface in extern func arg regress GH #511") {
    auto tree = SyntaxTree::fromText(R"(
interface I #(int unsigned WIDTH=32, int unsigned DELAY=4);
endinterface

class C;
    extern function void set_intf(virtual I #(.WIDTH(32), .DELAY(4)) intf);
endclass

function void C::set_intf(virtual I #(.WIDTH(32), .DELAY(4)) intf);
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Subroutine ref-arg type checking") {
    auto tree = SyntaxTree::fromText(R"(
package subroutines;
    task automatic put_data (input value, ref d[$]);
        d.push_back(value);
    endtask
endpackage

module stack (input clk, input int data);
    import subroutines::*;
    int data_q[$];
    always @(posedge clk)
        put_data(data[0], data_q);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RefTypeMismatch);
}

TEST_CASE("Struct enum member lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function int foo;
        struct { enum {A,B} i; } asdf;
        asdf.i = asdf.B;
        return asdf.i;
    endfunction

    localparam int bar = foo();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& bar = compilation.getRoot().lookupName<ParameterSymbol>("m.bar");
    CHECK(bar.getValue().integer() == 1);
}

TEST_CASE("Struct enum member is not a field") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct packed { enum logic [1:0] {A,B} i; logic j; } packed_t;
    typedef struct { enum {C,D} i; int j; } unpacked_t;
    typedef union { enum {E,F} i; int j; } union_t;

    localparam string name = $typename(packed_t);

    unpacked_t s;
    union_t u;
    int aa[unpacked_t];
    int r;
    initial begin
        $display("%u", s);
        $display("%u", u);
        r = {>>{u}};
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& name = compilation.getRoot().lookupName<ParameterSymbol>("m.name");
    CHECK(name.getValue().str() == "struct packed{enum{A=2'd0,B=2'd1}m.e$1 i;logic j;}m.packed_t");
}

TEST_CASE("Struct enum member in diagnostic type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct { enum {A,B} i; } asdf;
    int q[$];
    initial q = asdf;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:5:15: error: no implicit conversion from 'struct{enum{A, B} i}' to 'int$[$]'; explicit conversion exists, are you missing a cast?
    initial q = asdf;
            ~ ^ ~~~~
)");
}

TEST_CASE("Type compatibility not based on syntax node alone") {
    auto tree = SyntaxTree::fromText(R"(
module m #(type t);
    struct { t bar; } foo;
endmodule

module n;
    m #(int) m1();
    m #(real) m2();
    initial m1.foo = m2.foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("User-defined nettype resolution function errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    class C;
        function real func6(real r);
        endfunction
    endclass

    nettype baz nt1 with func1;
    nettype real nt2 with bar;
    nettype real nt3 with C;
    nettype real nt4 with func1;
    nettype real nt5 with func2;
    nettype real nt6 with func3;
    nettype real nt7 with func4;
    nettype real nt8 with func5;
    nettype real nt9 with C::func6;
    nettype real nt10 with func7;
    nettype real nt11 with func8;

    function real func1;
    endfunction

    function baz func2(real r);
    endfunction

    task func3(real r);
    endtask

    function int func4(real r);
    endfunction

    function real func5(real r);
    endfunction

    import "DPI-C" function real func7(real r);

    function real func8(real r[]);
        r[1] = 3.14;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 10);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::NotASubroutine);
    CHECK(diags[3].code == diag::NTResolveSingleArg);
    CHECK(diags[4].code == diag::NTResolveTask);
    CHECK(diags[5].code == diag::NTResolveReturn);
    CHECK(diags[6].code == diag::NTResolveSingleArg);
    CHECK(diags[7].code == diag::NTResolveClass);
    CHECK(diags[8].code == diag::NTResolveUserDef);
    CHECK(diags[9].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Self referential struct / union member types") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { int a; logic [$bits(a)-1:0] b; logic [$bits(a)-1:0] b; } s1;
    union packed { logic [3:0] a; logic [3:0] b[$bits(a)];logic [$bits(a)-1:0] b; } u1;

    struct { int a; logic [$bits(a)-1:0] b; logic [$bits(a)-1:0] b; } s2;
    union { int a; logic [$bits(a)-1:0] b; logic [$bits(a)-1:0] b; } u2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::Redefinition);
    CHECK(diags[1].code == diag::PackedMemberNotIntegral);
    CHECK(diags[2].code == diag::Redefinition);
    CHECK(diags[3].code == diag::Redefinition);
    CHECK(diags[4].code == diag::Redefinition);
}

TEST_CASE("DPI import open array types") {
    auto tree = SyntaxTree::fromText(R"(
typedef logic baz;

import "DPI-C" function void f1(logic[]);
import "DPI-C" function void f2(enum logic {A,B} [] a);
import "DPI-C" function void f3(logic a[]);
import "DPI-C" function void f4(baz [] a[][3][]);
import "DPI-C" function void f5(output baz [] a[][3][]);
import "DPI-C" function void f6(input int a[]);
import "DPI-C" function void f7(inout int a[]);

module m;
    int q[$];
    logic [3:0] a;
    logic b[2][1:-1][4];
    logic [2:0] c[][3][];
    initial begin
        f1(a);
        f2(a);
        f3(b[0][-1]);
        f4(b);
        f4(c);
        f5(b);
        f5(c);
        f6(q);
        f7(q);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("DPI open array type printing") {
    auto tree = SyntaxTree::fromText(R"(
import "DPI-C" function void f1(input logic [] i [][]);
import "DPI-C" function void f2(input bit [] i);
import "DPI-C" function void f3(input bit [] i [3]);
import "DPI-C" function void f4(input logic i [][]);
import "DPI-C" function void f5(input logic [3:0] i [][2]);
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& unit = *compilation.getRoot().compilationUnits[0];
    auto argType = [&](std::string_view name) {
        return unit.find<SubroutineSymbol>(name).getArguments()[0]->getType().toString();
    };

    CHECK(argType("f1") == "logic[]$[][]");
    CHECK(argType("f2") == "bit[]");
    CHECK(argType("f3") == "bit[]$[0:2]");
    CHECK(argType("f4") == "logic$[][]");
    CHECK(argType("f5") == "logic[3:0]$[][0:1]");
}

TEST_CASE("DPI import open array with untyped expressions") {
    auto tree = SyntaxTree::fromText(R"(
import "DPI-C" function int f1(input int a[] = '{1, 2});
import "DPI-C" function int f2(input byte a[]);
import "DPI-C" function int f3(input int a[1:2][]);
import "DPI-C" function int f4(input int a[][3:2]);

module m;
    int d[] = '{1};
    int f[3:1] = '{1, 2, 3};
    bit c = 1;
    int r1 = f1();
    int r2 = f1('{1, 2, 3});
    int r3 = f1({d, 4, f});
    int r4 = f1({});
    int r5 = f1({<<int{f}});
    int r6 = f1(c ? d : '{1, 2});
    int r7 = f1(f);
    int r8 = f2("hello");
    int r9 = f3('{'{1, 2}, '{3, 4}});
    int r10 = f4('{'{1, 2}, '{3, 4}, '{5, 6}});

    int g[][7:6] = '{'{1, 2}, '{3, 4}};
    int r11 = f3(g);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto argType = [&](std::string_view name) {
        auto& var = compilation.getRoot().lookupName<VariableSymbol>("m."s + std::string(name));
        const Expression* arg = var.getInitializer()->as<CallExpression>().arguments()[0];
        if (arg->kind == ExpressionKind::Conversion)
            arg = &arg->as<ConversionExpression>().operand();
        return arg->type->toString();
    };
    CHECK(argType("r1") == "int$[]");
    CHECK(argType("r2") == "int$[]");
    CHECK(argType("r7") == "int$[3:1]");
    CHECK(argType("r9") == "int$[1:2][]");
    CHECK(argType("r10") == "int$[][3:2]");
    CHECK(argType("r11") == "int$[][7:6]");
}

TEST_CASE("DPI import open array with untyped expressions errors") {
    auto tree = SyntaxTree::fromText(R"(
import "DPI-C" function void f1(input bit[] a[]);
import "DPI-C" function void f2(input bit[] a);
import "DPI-C" function void f3(inout int a[]);

module m;
    int x, y;
    initial begin
        f1('{1, 2});
        f2('{1, 2});
        f3('{x, y});
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::BadAssignmentPatternType);
    CHECK(diags[1].code == diag::BadAssignmentPatternType);
    CHECK(diags[2].code == diag::BadAssignmentPatternType);
}

TEST_CASE("DPI import open array errors") {
    auto tree = SyntaxTree::fromText(R"(
typedef string baz;

import "DPI-C" function void f1(baz[] a);
import "DPI-C" function void f2(bit[][1:3]);
import "DPI-C" function void f3(bit[3:0][]);
import "DPI-C" function void f4(bit[] a [][2][]);
import "DPI-C" function void f5(event a [][2][]);

module m;
    string a;
    int b[1][2][3];
    bit c[4][5][6];
    bit d[4];
    initial begin
        f4(a);
        f4(b);
        f4(c);
        f4(d);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::PackedArrayNotIntegral);
    CHECK(diags[1].code == diag::MultiplePackedOpenArrays);
    CHECK(diags[2].code == diag::MultiplePackedOpenArrays);
    CHECK(diags[3].code == diag::InvalidDPIArgType);
    CHECK(diags[4].code == diag::BadAssignment);
    CHECK(diags[5].code == diag::BadAssignment);
    CHECK(diags[6].code == diag::BadAssignment);
}

TEST_CASE("Virtual interface examples from 25.9") {
    auto tree = SyntaxTree::fromText(R"(
interface SBus;
    logic req, grant;
    logic [7:0] addr, data;
endinterface

class SBusTransactor;
    virtual SBus bus;

    function new( virtual SBus s );
        bus = s;
    endfunction

    task request();
        bus.req <= 1'b1;
    endtask

    task wait_for_bus();
        @(posedge bus.grant);
    endtask
endclass

module devA( SBus s ); endmodule
module devB( SBus s ); endmodule

module top;
    SBus s[1:4] ();
    devA a1( s[1] );
    devB b1( s[2] );
    devA a2( s[3] );
    devB b2( s[4] );

    initial begin
        SBusTransactor t[1:4];
        t[1] = new( s[1] );
        t[2] = new( s[2] );
        t[3] = new( s[3] );
        t[4] = new( s[4] );
    end
endmodule

interface PBus #(parameter WIDTH=8);
    logic req, grant;
    logic [WIDTH-1:0] addr, data;
    modport phy(input addr, ref data);
endinterface

module top2;
    PBus #(16) p16();
    PBus #(32) p32();
    virtual PBus v8;
    virtual PBus #(35) v35;
    virtual PBus #(16) v16;
    virtual PBus #(16).phy v16_phy;
    virtual PBus #(32) v32;
    virtual PBus #(32).phy v32_phy;
    initial begin
        v16 = p16;
        v32 = p32;
        v16 = p32; // illegal - parameter values don't match
        v16 = v32; // illegal - parameter values don't match
        v16_phy = v16;
        v16 = v16_phy; // illegal assignment from selected modport to
                       // no selected modport
        v32_phy = p32;
        v32 = p32.phy; // illegal assignment from selected modport to
                       // no selected modport
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::BadAssignment);
    CHECK(diags[1].code == diag::BadAssignment);
    CHECK(diags[2].code == diag::BadAssignment);
    CHECK(diags[3].code == diag::BadAssignment);
}

TEST_CASE("Virtual interface connected to interface port") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    int i;
    modport m(input i);
endinterface

module m(I.m a[3][4], I.m b, I c, I d);
    virtual I i = a;
    virtual I.m ii = a;

    virtual I arr1[3][4] = a;
    virtual I.m arr2[3][4] = a;
    virtual I.m arr3[][4] = a;

    virtual I j = a[0][1];
    virtual I.m k = a[0][1];
    virtual I.m l = a.foo;
    virtual I.m n = a[0];

    virtual I o = b;
    virtual I.m p = b;

    virtual I s = c;
    virtual I.m t = c;

    virtual I u = c.m;
    virtual I.m v = c.m;

    virtual I w = d;
    virtual I.m x = d;
endmodule

module top;
    I i [3][4]();
    m m1(i, i[0][0], i[0][0], i[0][0].m);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::BadAssignment);
    CHECK(diags[1].code == diag::BadAssignment);
    CHECK(diags[2].code == diag::BadAssignment);
    CHECK(diags[3].code == diag::BadAssignment);
    CHECK(diags[4].code == diag::InvalidModportAccess);
    CHECK(diags[5].code == diag::BadAssignment);
    CHECK(diags[6].code == diag::BadAssignment);
    CHECK(diags[7].code == diag::BadAssignment);
    CHECK(diags[8].code == diag::BadAssignment);
}

TEST_CASE("Virtual interface type restrictions") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

interface J;
  virtual I i;
endinterface

union { struct { virtual I i; } foo; } asdf;

module m(input struct { virtual I i; } foo);
  J j();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::VirtualInterfaceIfaceMember);
    CHECK(diags[1].code == diag::VirtualInterfaceUnionMember);
    CHECK(diags[2].code == diag::InvalidPortSubType);
}

TEST_CASE("Max object size tests") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [7:0] foo;
    logic [7:0] bar[];
    int baz[999999999];
    struct { logic a[2147483647]; logic [7:0] b[2147483647]; } biz;
    struct packed { logic [16777214:0] a; logic [16777214:0] b; } boz;

    initial begin
        $display(foo[2147483647:1]);
        $display(bar[-2147483647:2147483647]);
    end
endmodule

class C;
    logic a[2147483647];
    logic [7:0] b[2147483647];
endclass

class D;
    int foo[9999999];
endclass

module n;
    D d[1000];
    struct { int a; D d; } asdf [1000];
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::ObjectTooLarge);
    CHECK(diags[1].code == diag::ObjectTooLarge);
    CHECK(diags[2].code == diag::PackedTypeTooLarge);
    CHECK(diags[3].code == diag::RangeOOB);
    CHECK(diags[4].code == diag::PackedTypeTooLarge);
    CHECK(diags[5].code == diag::ObjectTooLarge);
    CHECK(diags[6].code == diag::ObjectTooLarge);
    CHECK(diags[7].code == diag::ObjectTooLarge);
    CHECK(diags[8].code == diag::ObjectTooLarge);
}

TEST_CASE("Giant string literal overflow") {
    std::string source = R"(
module m;
    parameter p = ")";

    source += std::string(2100000, 'A');
    source += R"(";
endmodule
)";

    auto tree = SyntaxTree::fromText(source);

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedTypeTooLarge);
}

TEST_CASE("Struct implicit conversion warning regress") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type t = struct packed { logic l; })(input t t1);
endmodule

module top;
    struct packed { logic signed l; } t;
    m m1(t);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImplicitConvert);
}

TEST_CASE("No implicit conv warning for identical structs") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic a; } s1;
    struct packed { logic a; } s2;
    struct packed { logic b; } s3;

    assign s1 = s2;
    assign s2 = s3;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImplicitConvert);
}

TEST_CASE("Implicit string conversion compat flag") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    string strValue;
    integer intValue;
    initial begin
        intValue = strValue;
    end
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::RelaxStringConversions;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Implicit string conversion for methods compat flag") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    reg [31:0] r;

    function void f(string s);
    endfunction

    task t(string s);
    endtask

    initial begin
        f(r);
        t(r);
        void'($fopen(r, "r"));
    end
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::RelaxStringConversions;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Forward typedef restriction regress") {
    auto tree = SyntaxTree::fromText(R"(
typedef struct s;

typedef int s;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ForwardTypedefDoesNotMatch);
}

TEST_CASE("Unbounded literals can only be converted to simple bit vector types") {
    auto tree = SyntaxTree::fromText(R"(
parameter real r = $;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("v1800-2023: Soft packed unions") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
function automatic logic[7:0] foo;
    union soft { logic [7:0] a; logic [5:0] b; } u;
    u.a = 8'hff;
    u.b = 6'd0;
    return u;
endfunction

module m;
    localparam p = foo();
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("v1800-2023: Soft unions with packed dimensions") {
    auto options = optionsFor(LanguageVersion::v1800_2023);
    auto tree = SyntaxTree::fromText(R"(
module m;
    union soft { bit [7:0] a; bit [3:0] b; } [1:0] u;
    localparam int w = $bits(u);
endmodule
)",
                                     options);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& w = compilation.getRoot().lookupName<ParameterSymbol>("m.w");
    CHECK(w.getValue().integer() == 16);
}

TEST_CASE("Type dimension overflow regress") {
    auto tree = SyntaxTree::fromText(R"(
logic [-2147483648:-2147483649] a;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::PackedTypeTooLarge);
    CHECK(diags[1].code == diag::SignedIntegerOverflow);
    CHECK(diags[2].code == diag::SignedIntegerOverflow);
}

TEST_CASE("Virtual interface element select of member") {
    auto tree = SyntaxTree::fromText(R"(
    interface iface;
        logic [255:0] data[2048];
        logic [255:0] data_3d[2048][128][128];
    endinterface

    class cls1;
        virtual iface vif;
    endclass

    class cls2;
        cls1 c;
        logic [255:0] data;
        function set(int idx);
            c.vif.data[idx] = data;
            c.vif.data_3d[idx][64][8] = data;
            c.vif.data_3d[idx][64][8][10:0] = data[10:0]; // index + range select
        endfunction
    endclass

    module top;
    endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Hierarchy-dependent type equivalence") {
    auto tree = SyntaxTree::fromText(R"(
    interface iface #(parameter int WIDTH = 1)();
        typedef struct packed {
            bit [3:0] op;
        } t;
        t [WIDTH-1:0] ready;
    endinterface

    module top();
        iface #(.WIDTH(1)) if1();
        iface #(.WIDTH(2)) if2();
    endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& type1 = root.lookupName<VariableSymbol>("top.if1.ready").getType();
    auto& type2 = root.lookupName<VariableSymbol>("top.if2.ready").getType();

    CHECK(!type1.isEquivalent(type2));
}

TEST_CASE("More enum member lookup cases") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter enum {Q,R} p1 = Q, int p2 = $bits(enum{S,T}));
    initial randsequence () enum {A,B} foo : { int i = A; }; endsequence
    initial for (enum {A,B} f = A; f != B; f = B) begin automatic int i = B; end
    localparam int q = $bits(enum{A,B}) + $bits(enum{C,D});
    localparam r = B;
    localparam type s = type(B);
    localparam t = R;
    localparam u = T;
endmodule

module n #(type T = enum {U,V}, parameter p = U)(input enum {A,B} i = A,
            output int o = $bits(enum {C,D}), q = C);
    int a[] = '{U, A, C};
endmodule

checker c (enum {A,B} test_sig = A);
    a1: assert property (B);
endchecker

property p(enum {A,B} a = A);
    B;
endproperty

module o;
    int i,j;
    initial i = $bits(enum{A,B});
    assign j = $bits(enum{C,D});

    localparam p = A;
    localparam q = C;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum mismatch corner cases") {
    auto tree = SyntaxTree::fromText(R"(
class A;
    extern function enum {B,C} f(enum {D,E} p, int i = $bits(enum {F}));
endclass

function enum {B,C} A::f(enum {D,E} p, int i = $bits(enum {F}));
    int j[] = '{B, D, F};
endfunction

interface I;
    modport m(import function enum{A,B} foo(enum{C,D} a = C,
              int i = $bits(enum{E,F}), int j = B));

    function automatic enum{A,B} foo(enum{C,D} a = C,
                                     int i = $bits(enum{E,F}),
                                     int j = B);
        int q[] = '{A, C, E};
    endfunction
endinterface
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MethodReturnMismatch);
    CHECK(diags[1].code == diag::MethodReturnMismatch);
}

TEST_CASE("Enum lookup location corner cases") {
    auto tree = SyntaxTree::fromText(R"(
localparam int A = 1;
module m(input int a = C, enum {C,D} c);
    localparam int q = A + $bits(enum{A=4,B});
    localparam int r = A;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);

    auto& root = compilation.getRoot();
    auto& q = root.lookupName<ParameterSymbol>("m.q");
    CHECK(q.getValue().integer() == 33);

    auto& r = root.lookupName<ParameterSymbol>("m.r");
    CHECK(r.getValue().integer() == 4);
}

TEST_CASE("Recursive typedef regress") {
    auto tree = SyntaxTree::fromText(R"(
module test;
 typedef T1;
 typedef T1 T2;
 typedef T2 T3;
 typedef T3 T1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RecursiveDefinition);
}

TEST_CASE("Multidimensional enum base type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum bit[1:0][2:0] { A } b;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidEnumBase);
}

TEST_CASE("Non-integral keyword enum base types don't crash") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum string { A } a;
    enum chandle { B } b;
    enum event { C } c;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::ExpectedEnumBase);
    CHECK(diags[1].code == diag::ExpectedEnumBase);
    CHECK(diags[2].code == diag::ExpectedEnumBase);
}

TEST_CASE("Enum can't be its own base type") {
    auto tree = SyntaxTree::fromText(R"(
module test;
  typedef T;
  typedef enum T {
    A, B
  } T;

  initial begin
    $display("FAILED");
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RecursiveDefinition);
}

TEST_CASE("getResolvedDimensions - no dims") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
endmodule
)");
    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& x = instance.find<VariableSymbol>("x");
    auto dims = x.getDeclaredType()->getResolvedDimensions();
    CHECK(dims.empty());
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("getResolvedDimensions - literal packed range") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    bit [7:0] data;
endmodule
)");
    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& data = instance.find<VariableSymbol>("data");
    auto dims = data.getDeclaredType()->getResolvedDimensions();
    REQUIRE(dims.size() == 1);
    CHECK(dims[0].kind == DimensionKind::Range);
    CHECK(dims[0].range.left == 7);
    CHECK(dims[0].range.right == 0);
    REQUIRE(dims[0].leftExpr != nullptr);
    REQUIRE(dims[0].rightExpr != nullptr);
    // Both are integer literal expressions
    CHECK(dims[0].leftExpr->kind == ExpressionKind::IntegerLiteral);
    CHECK(dims[0].rightExpr->kind == ExpressionKind::IntegerLiteral);
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("getResolvedDimensions - parameterized packed range") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int N = 4);
    localparam int W = N * 2;
    bit [W-1:0] data;
endmodule
)");
    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& data = instance.find<VariableSymbol>("data");
    auto dims = data.getDeclaredType()->getResolvedDimensions();
    REQUIRE(dims.size() == 1);
    CHECK(dims[0].kind == DimensionKind::Range);
    // N=4, W=8, so range is [7:0]
    CHECK(dims[0].range.left == 7);
    CHECK(dims[0].range.right == 0);
    // The original expression for W-1 should be a binary subtraction, not a literal
    REQUIRE(dims[0].leftExpr != nullptr);
    CHECK(dims[0].leftExpr->kind == ExpressionKind::BinaryOp);
    REQUIRE(dims[0].rightExpr != nullptr);
    CHECK(dims[0].rightExpr->kind == ExpressionKind::IntegerLiteral);
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("getResolvedDimensions - packed + unpacked") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3:0] arr [7:0];
endmodule
)");
    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& arr = instance.find<VariableSymbol>("arr");
    auto dims = arr.getDeclaredType()->getResolvedDimensions();
    // One packed dim [3:0], one unpacked dim [7:0]
    REQUIRE(dims.size() == 2);
    CHECK(dims[0].kind == DimensionKind::Range);
    CHECK(dims[0].range.left == 3);
    CHECK(dims[0].range.right == 0);
    CHECK(dims[1].kind == DimensionKind::Range);
    CHECK(dims[1].range.left == 7);
    CHECK(dims[1].range.right == 0);
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("getResolvedDimensions - packed struct") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { bit a; bit b; } [3:0] arr;
endmodule
)");
    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& arr = instance.find<VariableSymbol>("arr");
    auto dims = arr.getDeclaredType()->getResolvedDimensions();
    REQUIRE(dims.size() == 1);
    CHECK(dims[0].kind == DimensionKind::Range);
    CHECK(dims[0].range.left == 3);
    CHECK(dims[0].range.right == 0);
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("getResolvedDimensions - typedef does not expose inner dims") {
    // The variable's DeclaredType uses a named type (typedef), so it has no
    // inline packed dims. The typedef's own DeclaredType carries the dims.
    auto tree = SyntaxTree::fromText(R"(
module m;
    parameter int N = 4;
    typedef bit [N-1:0] mytype_t;
    mytype_t data;
endmodule
)");
    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& data = instance.find<VariableSymbol>("data");
    auto dims = data.getDeclaredType()->getResolvedDimensions();
    CHECK(dims.empty());

    const auto& td = instance.find<TypeAliasType>("mytype_t");
    auto tdDims = td.targetType.getResolvedDimensions();
    REQUIRE(tdDims.size() == 1);
    CHECK(tdDims[0].range.left == 3);
    CHECK(tdDims[0].range.right == 0);
    REQUIRE(tdDims[0].leftExpr != nullptr);
    CHECK(tdDims[0].leftExpr->kind == ExpressionKind::BinaryOp);
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("Using a non-type symbol as a type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int x;
    x y;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NotAType);
}

TEST_CASE("Packed struct member must be integral") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { real r; } s;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedMemberNotIntegral);
}

TEST_CASE("Packed struct member cannot have initializer") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { int x = 1; } s;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedMemberHasInitializer);
}

TEST_CASE("Packed union member cannot have initializer") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    union packed { int c = 1; int d; } v;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedMemberHasInitializer);
}

TEST_CASE("Unpacked struct member initializer must be constant") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int v = 3;
    struct { int x = v; } s;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalNonConstVariable);
}

TEST_CASE("Unpacked struct member initializer is its default value") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int x = 5; int y; } s_t;
    function automatic int f();
        s_t s;
        return s.x + s.y;
    endfunction
    localparam int P = f();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("m.P");
    CHECK(p.getValue().integer() == 5);
}

TEST_CASE("Packed union members must have the same width") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    union packed { byte a; int b; } u;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedUnionWidthMismatch);
}

TEST_CASE("Packed dimensions not allowed on predefined integer type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int [3:0] x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedDimsOnPredefinedType);
}

TEST_CASE("Dimension requires a constant range") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { int x; } s;
    logic [s] y;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DimensionRequiresConstRange);
}

TEST_CASE("Virtual interface with unknown interface name") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    virtual interface foo vif;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownInterface);
}

TEST_CASE("Virtual interface with unknown modport") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic x;
    modport mp(input x);
endinterface

module m;
    virtual interface I.bad vif;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NotAModport);
}

TEST_CASE("Virtual interface type comparison with params used by port types") {
    auto tree = SyntaxTree::fromText(R"(
interface channel_if #(
  parameter BASE_WIDTH = 4,
  parameter WIDTH = BASE_WIDTH
)(input [WIDTH-1:0] value);
endinterface

interface channel2_if #(
  parameter int BASE_WIDTH = 4,
  parameter int WIDTH = BASE_WIDTH
)(input [WIDTH-1:0] value);
endinterface

interface channel3_if #(type T = logic [3:0], type U = T)(input U value);
endinterface

interface parent_if;
  wire [3:0] value;
  channel_if child(value);
  channel2_if child2(value);
  channel3_if child3(value);
endinterface

function automatic void connect(virtual parent_if parent);
  virtual channel_if child = parent.child;
  virtual channel2_if child2 = parent.child2;
  virtual channel3_if child3 = parent.child3;
endfunction
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Packed union member must be integral") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    union packed { real r; bit [63:0] b; } u;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackedMemberNotIntegral);
}

TEST_CASE("Invalid dimension range with indexed part select") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3 +: 2] x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InvalidDimensionRange);
}

TEST_CASE("Invalid net delay on nettype declaration") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    nettype real nt;
    nt #(1, 2) w;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ExpectedNetDelay);
}

TEST_CASE("Inline enums used from nested scopes") {
    auto tree = SyntaxTree::fromText(R"(
class B #(type T = int);
    T t;
endclass

class E extends B #(enum { A, C });
    function automatic int get();
        t = C;
        return $bits(t);
    endfunction
endclass

module m;
    E e = new;
    int i = e.t;
    logic [$bits(e.t) - 1:0] v;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& v = root.lookupName<VariableSymbol>("m.v");
    CHECK(v.getType().getBitWidth() == 32);
}

TEST_CASE("Inline enums in loops with attributes") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int y;
    int a[2];
    initial begin
        (* x = $bits(enum { A }) *) for (int i = 0; i < 1; i++)
            y = $bits(enum { B = $bits(i) }) + int'(B);
        y = int'(A);

        (* x = $bits(enum { C }) *) foreach (a[i])
            y = $bits(enum { D = $bits(i) }) + int'(D);
        y = int'(C);
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Inline enums in generate loop headers") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 0; i < $bits(enum { A = $bits(i) }) - 30; i += int'(A) - 31) begin : g1
        logic x;
    end

    genvar j;
    for (j = 0; j < $bits(enum { B = $bits(j) }) - 30; j++) begin : g2
        logic x;
    end

    for (genvar k = $bits(enum { C }) - 32; k < int'(C) + 1; k++) begin : g3
        logic x;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName("m.g1[1].x") != nullptr);
    CHECK(root.lookupName("m.g2[1].x") != nullptr);
    CHECK(root.lookupName("m.g3[0].x") != nullptr);
}

TEST_CASE("Inline enums in generate loop headers can't escape") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 0; i < $bits(enum { A }); i += 32) begin : g
        logic x;
    end
    int j = A;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Inline enums in assertion items") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [7:0] a;
    logic b;
    logic clk;

    sequence s1;
        int v = 1, w = $bits(enum { A = $bits(v) });
        logic [int'(A) - 1:0] u;
        (a == 8'd32, v = int'(A) + w);
    endsequence

    sequence s2(x);
        int v = $bits(enum { B = $bits(x) });
        enum { C, D } e;
        (a == $bits(enum { E = $bits(v) }), e = D, v = int'(E) + int'(B));
    endsequence

    property p1(x);
        int v = $bits(enum { F = $bits(x) });
        @(posedge clk) (b, v = int'(F)) |-> a == $bits(enum { G = $bits(v) + $bits(x) });
    endproperty

    assert property (@(posedge clk) s1);
    assert property (@(posedge clk) s2(a));
    assert property (@(posedge clk) s2(b));
    assert property (p1(a));
    assert property (p1(b));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    INFO(report(diags));
    for (auto& diag : diags)
        CHECK(!diag.isError());
}

TEST_CASE("Inline enums in assertion items can't refer to later locals") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic clk;
    sequence s;
        int v = $bits(enum { A = $bits(w) }), w = 1;
        1;
    endsequence
    assert property (@(posedge clk) s);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Inline enums in constructs that aren't member declarations") {
    auto tree = SyntaxTree::fromText(R"(
class B #(int p = 1); endclass
interface class I #(type T = int); endclass

class C extends B #($bits(enum { C1 })) implements I #(enum { C2 });
    rand int x;
    int a[2];
    constraint c1 { x == $bits(enum { C3 }); }
    constraint c2 { x dist { $bits(enum { C4 }) := 1 }; }
    constraint c3 { if (x == $bits(enum { C5 })) x == 1; }
    constraint c4 { foreach (a[i]) a[i] == $bits(enum { C6 }); }
    constraint c5;
endclass

constraint C::c5 { x == $bits(enum { C7 }); }

module s #(int p = 1); endmodule

module top;
    localparam int p = 1;
    int x;
    logic clk, q;

    if (p == 2) begin : a end
    else if (p == $bits(enum { G1 }) - 31) begin : b
        localparam int ok = 1;
    end

    if (p == 1) $info($bits(enum { G2 }));

    case (p)
        2: begin : c end
        $bits(enum { G3 }) - 31: begin : d end
    endcase

    (* foo = $bits(enum { A1 }) *) wire w;
    s #($bits(enum { A2 })) i1();
    s i2[$bits(enum { A3 })]();

    struct packed { logic a; } [$bits(enum { D1 }) - 1:0] sp;
    union packed { logic a; bit b; } [$bits(enum { D2 }) - 1:0] up;

    covergroup cg;
        option.weight = $bits(enum { O1 });
        type_option.goal = $bits(enum { O2 });
        coverpoint x;
    endgroup

    clocking cb @(posedge clk);
        input #($bits(enum { K1 })) q;
    endclocking

    C o;
    initial begin
        randsequence(main)
            main : repeat($bits(enum { R1 })) a;
            a : if ($bits(enum { R2 })) b else b;
            b : case (x) $bits(enum { R3 }): d; default: d; endcase;
            d : e($bits(enum { R4 }));
            e(int i) : { x = i; };
        endsequence

        void'(o.randomize with { x == $bits(enum { R5 }); });

        if (x matches 1 &&& x > $bits(enum { M1 })) x = 1;
    end
endmodule

bind top s #($bits(enum { B1 })) i3();
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    INFO(report(diags));
    for (auto& diag : diags)
        CHECK(!diag.isError());

    auto& root = compilation.getRoot();
    CHECK(root.lookupName("top.b.ok") != nullptr);
    CHECK(root.lookupName("top.d") != nullptr);
    CHECK(root.lookupName<VariableSymbol>("top.sp").getType().getBitWidth() == 32);
}

TEST_CASE("Inline enums can't refer to later symbols in non-ANSI ports") {
    auto tree = SyntaxTree::fromText(R"(
module m(q, p);
    output int q = $bits(enum { X = $bits(p) }), p;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);
}

TEST_CASE("Inline enums in extern declarations") {
    auto tree = SyntaxTree::fromText(R"(
extern module m #(parameter int i = 1)(input logic a, enum { A = $bits(a) } b);

class C;
    extern function int f(logic a, enum { B = $bits(a) } b);
endclass

function int C::f(logic a, enum { B = $bits(a) } b);
    return 0;
endfunction

module top;
    import "DPI-C" function void g(int a, int b = $bits(enum { D = $bits(a) }));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    INFO(report(diags));
    for (auto& diag : diags) {
        if (diag.code != diag::MethodArgTypeMismatch)
            CHECK(!diag.isError());
    }
}

TEST_CASE("Inline enums in let declarations") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    let l1(x = $bits(enum { A = 1 })) = x;
    let l2(int x) = $bits(enum { B = $bits(x) });

    int i = l1() + l2(1);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Inline enums in rewritten syntax trees") {
    struct Rewriter : public SyntaxRewriter<Rewriter> {
        void handle(const ModuleDeclarationSyntax& syntax) {
            auto& newDecl = parse("enum { A, B } e = B;");
            insertAtBack(syntax.members, newDecl);
        }
    };

    auto tree = SyntaxTree::fromText(R"(
module m;
    int i = $bits(enum { C });
    int j = C;
endmodule
)");

    tree = Rewriter().transform(tree);

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    auto& diags = compilation.getAllDiagnostics();
    INFO(report(diags));
    for (auto& diag : diags)
        CHECK(!diag.isError());
}

TEST_CASE("Enum values declared in constructs with nested member lists") {
    auto tree = SyntaxTree::fromText(R"(
class B #(type T = int); endclass

module m;
    // Generate block condition
    if ($bits(enum {GA, GB}) == 32) begin : g int y; end
    localparam int x1 = GB;

    // Class extends clause
    class C extends B #(enum {CA, CB});
        int x;
    endclass
    localparam int x2 = CB;

    initial begin
        int z;

        // Statement expressions, with and without nested blocks
        z = $bits(enum {SA, SB});
        z = SA;
        if ($bits(enum {TA, TB}) == 32) begin int y; end
        z = TB;

        // Randsequence productions with ports and code blocks
        randsequence(main)
            main : first second third;
            enum {PA, PB} first(int x = 1) : { return PA; };
            enum {QA, QB} second : { int y; y = 1; return QA; };
            third : { int k = PB; int l = QB; };
        endsequence
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Inline enums can refer to prior symbols in all kinds of declarations") {
    auto tree = SyntaxTree::fromText(R"(
module a(input enum { A1, A2 } p, input int w = 4,
         input logic [$bits(enum { A3 = $bits(w) })-1:0] q,
         input int r = $bits(enum { A4 = $bits(p) }));
    enum { A5 = $bits(w) } e;
    if (int'(A3) != 32) $error("A3");
    if (int'(A5) != 32) $error("A5");
    if ($bits(q) != 32) $error("q");
endmodule

module b(p, q, r);
    parameter int W = 8;
    input enum { B1, B2 } p;
    enum { B3 = W } e;
    input int q;
    output int r = $bits(enum { B4 = $bits(q) + B3 });
    if (int'(B4) != 40) $error("B4");
endmodule

interface i;
    logic x;
endinterface

module c(i a, i b[$bits(enum { C1 })]);
endmodule

module d(a, b);
    i a;
    i b[$bits(enum { D1 })];
endmodule

nettype logic [3:0] nt;
module f;
    nt n1, n2 = $bits(enum { F1 = $bits(n1) });
    if (int'(F1) != 4) $error("F1");
endmodule

typedef int myint;
module g;
    myint a = 1, b = $bits(enum { G1 = $bits(a) });
    myint c = $bits(enum { G2 }), d = G2;
    if (int'(G1) != 32) $error("G1");
endmodule

module h;
    int a = 1, b = $bits(enum { H1 = $bits(a) });
    wire [3:0] w, v = $bits(enum { H2 = $bits(w) });
    if (int'(H1) != 32) $error("H1");
    if (int'(H2) != 4) $error("H2");
endmodule

module j;
    typedef struct packed {
        logic [2:0] a;
        logic [$bits(enum { J1 = $bits(a) }):0] b, c;
        enum logic { J2 } d, e;
    } s1;

    typedef union packed {
        logic [3:0] a;
        logic [$bits(enum { J3 = $bits(a) })-29:0] b;
    } u1;

    typedef struct {
        int a, b[$bits(enum { J4 = $bits(a) })];
        enum { J5, J6 } c, d;
    } s2;

    typedef union {
        int a, b[$bits(enum { J7 = $bits(a) })];
        enum { J8 } c;
    } u2;

    s1 w;
    u1 x;
    s2 y;
    u2 z;
endmodule

module l;
    int a[3];
    int y;
    initial begin
        foreach (a[i]) y = $bits(enum { L1 = $bits(i) });
        lbl: foreach (a[i]) y = $bits(enum { L2 = $bits(i) }) + L2;
        y = $bits(enum { L0 });
        y = L0;
        if (y) begin
            y = $bits(enum { L01 });
            for (int i = 0; i < 1; i++) y = L01;
        end
        if ($bits(enum { L3 })) for (int i = 0; i < 1; i++) y = L3 + $bits(enum { L4 = $bits(i) });
        for (y = $bits(enum { L5 }); y < 1; y++) y = L5;
        for (int i = 0, j = $bits(enum { L6 = $bits(i) }); i < $bits(enum { L7 = $bits(j) });
             i += $bits(enum { L8 }))
            y = L6 + L7 + L8;
    end
endmodule

checker ck;
    rand int x;
    rand int y = $bits(enum { M1 = $bits(x) });
endchecker

class k1;
    int x;
    int y = $bits(enum { K1 = $bits(x) });
    enum { K2 = $bits(x) } e;
endclass

module m;
    task automatic t;
        input int a;
        input int b[$bits(enum { N1 = $bits(a) })];
    endtask
endmodule

module top;
    i ifa();
    i ifb[32]();
    logic [31:0] v1;
    int v3, v4;

    a a1(.p(), .w(), .q(v1), .r());
    b b1(.p(), .q(v3), .r(v4));
    c c1(ifa, ifb);
    d d1(ifa, ifb);
    f f1();
    g g1();
    h h1();
    j j1();
    l l1();
    ck ck1();
    m m1();
    k1 k;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // There are some warnings here but those aren't what we're testing.
    for (auto& diag : compilation.getAllDiagnostics())
        CHECK(!diag.isError());
}

TEST_CASE("Inline enums can't refer to later symbols in a declaration") {
    auto tree = SyntaxTree::fromText(R"(
module a(input int p = $bits(enum { A1 = $bits(q) }), input int q);
endmodule

module b;
    int x = $bits(enum { B1 = $bits(y) }), y;
    int z = C1, w = $bits(enum { C1 });
endmodule

module top;
    a a1(.q(1));
    b b1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);
    CHECK(diags[1].code == diag::UsedBeforeDeclared);
    CHECK(diags[2].code == diag::UsedBeforeDeclared);
}

TEST_CASE("Inline enums can refer to iterators and pattern variables") {
    auto tree = SyntaxTree::fromText(R"(
typedef union tagged { int Valid; void Invalid; } maybe_t;

class C;
    rand int a[4];
    int b[3];
    constraint c1 {
        foreach (a[i])
            a[i] == b.sum() with (item + $bits(enum { A = $bits(i) + $bits(item) }) + A);
    }
endclass

module m;
    logic [3:0] x, y;
    covergroup cg @(x);
        cx: coverpoint x {
            bins b1[] = {[0:15]} with (item < $bits(enum logic [$bits(item):0] { B }));
            bins b2 = cx with (item > $bits(enum { E = $bits(item) }) - 32);
        }
        cy: coverpoint y;
        cr: cross cx, cy {
            bins c = binsof(cx) with (cx > $bits(enum { D = $bits(cy) }) - 32);
        }
    endgroup

    function automatic int f(maybe_t m1, maybe_t m2);
        int r;
        if (m1 matches tagged Valid .v &&& m2 matches tagged Valid .w &&&
            $bits(enum { G = $bits(v) + $bits(w) }) > 0)
            r = $bits(enum { H = $bits(v) }) + H;
        r += m1 matches tagged Valid .u &&& u > $bits(enum { I = $bits(u) }) - 40 ?
             $bits(enum { J = $bits(u) }) + J : 0;
        case (m1) matches
            tagged Valid .z &&& (z < $bits(enum { K = $bits(z) })): r += K;
            default:;
        endcase
        return r;
    endfunction
endmodule

module top;
    typedef union tagged { int Valid; void Invalid; } maybe_t;

    function automatic int f1();
        int q[$] = '{10, 20, 40, 50};
        int r[$];
        r = q.find(x) with (x > $bits(enum { C = $bits(x) }) + C - 34);
        return r.size();
    endfunction

    function automatic int f2(maybe_t m);
        if (m matches tagged Valid .v &&& v < $bits(enum logic [$bits(v):0] { E }))
            return v + E + 100;
        return 0;
    endfunction

    localparam int p1 = f1();
    localparam int p2 = f2(tagged Valid (5));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    // The arithmetic in this test gives some warnings, which don't matter here.
    auto& diags = compilation.getAllDiagnostics();
    if (std::ranges::any_of(diags, [](auto& diag) { return diag.isError(); }))
        FAIL_CHECK(report(diags));

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    CHECK(top.lookupName<ParameterSymbol>("p1").getValue().integer() == 2);
    CHECK(top.lookupName<ParameterSymbol>("p2").getValue().integer() == 105);
}

TEST_CASE("Inline enums can't refer to iterators and pattern variables outside their scope") {
    auto tree = SyntaxTree::fromText(R"(
typedef union tagged { int Valid; void Invalid; } maybe_t;
module m;
    int q[$];
    int r[$];
    function automatic int f(maybe_t m1);
        int x;
        // The right side of ?: can't see the pattern variable.
        x = m1 matches tagged Valid .v ? 1 : $bits(enum { A = $bits(v) });
        // Neither can the else branch of an if.
        if (m1 matches tagged Valid .w) x = 1;
        else x = $bits(enum { B = $bits(w) });
        // Values from a with clause don't leak out.
        r = q.find(it) with (it > $bits(enum { C = $bits(it) }));
        return x + C;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Inline enums can see the scope their expression is bound in") {
    auto tree = SyntaxTree::fromText(R"(
class A;
    rand int x;
    rand int arr[3];
    extern constraint c;
    constraint d { x < $bits(enum { D1 = $bits(x) }) + D1; }
endclass

constraint A::c { x < $bits(enum { C1 = $bits(x) }) + C1; }

module m;
    A a = new;
    int r, y;
    initial begin
        r = a.randomize() with { x < $bits(enum { R1 = $bits(x) }) + R1; };
        r = a.randomize() with (x) { x < $bits(enum { R2 = $bits(x) }) + R2; };
        r = std::randomize(y) with { y < $bits(enum { R3 = $bits(y) }) + R3; };
        randsequence (main)
            main : first(1);
            void first(int n = $bits(enum { S1 = $bits(n) })) :
                if (n > $bits(enum { S2 = $bits(n) })) second else second
                := ($bits(enum { S3 = $bits(n) }) + S3);
            second : { };
        endsequence
    end

    logic clk;

    // A port connection creates an implicit net at its first use.
    sub s($bits(enum { I1 = $bits(implicit_net) }));

    int v;
    covergroup cg;
        option.weight = $bits(enum logic [1:1] { O0 }) + O0;
        cp: coverpoint v {
            bins zero = {0};
            bins one = {$bits(enum { B1 = $bits(zero) })};
            option.weight = $bits(enum logic [1:1] { O1 }) + O1;
        }
        e: coverpoint v {
            option.weight = $bits(enum { O2 = $bits(option) });
        }
        cross cp, e iff (int'($bits(enum logic [1:1] { X1 })) + int'(X1)) {
            option.weight = $bits(enum logic [1:1] { O3 }) + O3;
        }
        cp2: coverpoint v + int'($bits(enum logic [1:1] { X2 })) + int'(X2)
                iff (int'($bits(enum logic [1:1] { X3 })) + int'(X3));
        logic [int'($bits(enum logic [1:1] { X4 })) + int'(X4):0] cp3: coverpoint v;
    endgroup

    covergroup cg2 @(posedge clk iff (int'($bits(enum logic [1:1] { X5 })) + int'(X5)));
    endgroup
endmodule

module sub(input int i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Referencing a coverage bin (which is not visible by name) or a built-in option
    // in a constant is an error, but each should be reported once, from the scope
    // that owns the enum.
    Diagnostics errors;
    for (auto& diag : compilation.getAllDiagnostics()) {
        if (diag.isError())
            errors.push_back(diag);
    }

    REQUIRE(errors.size() == 2);
    CHECK(errors[0].code == diag::UndeclaredIdentifier);
    CHECK(errors[1].code == diag::NonStaticClassProperty);
}

TEST_CASE("Inline enums don't see declarations that come after them") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    localparam int X = 5;
endpackage

class A;
    rand int x;
endclass

module m;
    localparam int a = $bits(enum { W1 = X });
    import p::*;

    A obj = new;
    int r, q;
    initial begin
        r = obj.randomize() with { x < $bits(enum { R1 = 1 }); };
        q = R1;
    end

    int v;
    covergroup cg;
        cp: coverpoint v {
            bins one = {$bits(enum { B1 = 1 })};
        }
        bad: coverpoint B1;
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Inline enums in cover cross items") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    logic [3:0] a, b;
    covergroup cg;
        cross a, b[$bits(enum logic [1:0] { X1 = 1 }):0] iff ($bits(enum { X2 = 1 }) > 0);
    endgroup
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::CoverCrossSelectNotAllowed);
}

TEST_CASE("Inline enums in attributes, port expressions, and modports") {
    auto tree = SyntaxTree::fromText(R"(
(* a1 = $bits(enum { A1 = 1 }) *) package p;
endpackage

(* a2 = $bits(enum { A2 = 1 }) *) interface I;
    typedef enum logic [1:0] { E0, E1 } e_t;
    logic [3:0] b, c;
    modport mp(output .R(b[E1:0]), output .S(c[$bits(enum logic [1:1] { M1 }) + int'(M1):0]));
endinterface

module m({a[1:0], a[3:$bits(enum logic [2:1] { N1 }) + int'(N1)]}, .x(d[$bits(enum logic [1:1] { N2 }) + int'(N2):0]));
    input [3:0] a;
    input [3:0] d;

    (* a3 = $bits(enum { A3 = 1 }) *) function void f; endfunction
    (* a4 = $bits(enum { A4 = 1 }) *) if (1) begin : g end
    (* a5 = $bits(enum { A5 = 1 }) *) covergroup cg; endgroup
endmodule

class C;
    logic [4:0] x;
    (* a6 = $bits(enum { A6 = 1 }) *) constraint c { 1; }
    function int f();
        return $bits(enum { T1 = $bits(this.x) }) + int'(T1);
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Inline enums in ANSI port expressions and covergroup sample arguments") {
    // These are declared along with the rest of their scope's members,
    // and must not also be declared again when their expressions are bound.
    auto tree = SyntaxTree::fromText(R"(
module m(input .a(b[$bits(enum logic [1:1] { P1 = 1'b1 }) + int'(P1):0]), input int c);
    logic [3:0] b;
    localparam int q = int'(P1);

    covergroup cg with function sample(enum logic [1:0] { S0, S1 } x);
        coverpoint x {
            bins b = {S1};
        }
    endgroup

    cg g = new;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& q = compilation.getRoot().lookupName<ParameterSymbol>("m.q");
    CHECK(q.getValue().integer() == 1);
}

TEST_CASE("Inline enum values referenced before their initializers are bound") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum { A = int'(B) + 1, B = 1, C = D, D = D } e;
    localparam int p = A;
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalParamCycle);

    auto& p = compilation.getRoot().lookupName<ParameterSymbol>("m.p");
    CHECK(p.getValue().integer() == 2);
}

TEST_CASE("Operators on enum operands use the enum base type") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    typedef enum {Red, Green, Blue} Colors;
    typedef enum logic [3:0] {A, B} E4;
    Colors C;
    E4 e;
    logic sel;

    initial begin
        C = Red | Green;
        C = C + C;
        C = -Green;
        e = ~e;
        C = Colors'(C + 1);
        C = sel ? Red : Green;
    end

    localparam Colors pcol = Blue;
    if (!(type(pcol + Green) == type(int))) $error("%s", $typename(pcol + Green));
    if (!(type(e & e) == type(logic [3:0]))) $error("%s", $typename(e & e));
    if (!(type(e << 1) == type(logic [3:0]))) $error("%s", $typename(e << 1));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 4);
    for (auto& diag : diags)
        CHECK(diag.code == diag::NoImplicitConversion);
}

TEST_CASE("Nettype alias chains and cycles") {
    auto tree = SyntaxTree::fromText(R"(
package p; nettype q::b a; endpackage
package q; nettype p::a b; endpackage

package r;
    nettype logic [3:0] n0;
    nettype n0 n1;
    nettype n1 n2;
endpackage

module c(input q::b x);
endmodule

module m;
    p::a w;
    c c1(w);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(!diags.empty());
    CHECK(diags[0].code == diag::RecursiveDefinition);

    auto getNt = [&](std::string_view pkg, std::string_view name) -> const NetType& {
        return compilation.getPackage(pkg)->find(name)->as<NetType>();
    };

    // Aliases that form a cycle aren't treated as aliases.
    auto& a = getNt("p", "a");
    auto& b = getNt("q", "b");
    CHECK(a.getAliasTarget() == nullptr);
    CHECK(b.getAliasTarget() == nullptr);
    CHECK(&a.getCanonicalNetType() == &a);
    CHECK(&b.getCanonicalNetType() == &b);

    auto& n0 = getNt("r", "n0");
    CHECK(&getNt("r", "n2").getCanonicalNetType() == &n0);
    CHECK(getNt("r", "n2").getAliasTarget() == &getNt("r", "n1"));
}

TEST_CASE("Nettype alias with a resolution function") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic logic res(input logic d[]);
        return d.or();
    endfunction

    nettype logic nt with res;
    nettype nt nt2 with res;
    nettype nt nt3;

    nt2 w2;
    nt3 w3;
    assign w2 = 1;
    assign w3 = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NetTypeAliasWithFunction);

    // The alias still resolves through the nettype it names.
    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    auto& nt = m.find("nt")->as<NetType>();
    auto& nt2 = m.find("nt2")->as<NetType>();
    CHECK(nt2.getAliasTarget() == &nt);
    CHECK(nt2.getResolutionFunction() == nt.getResolutionFunction());
}

TEST_CASE("Untagged union containing a tagged union with dynamic members") {
    // Dynamic types and chandles can only be members of tagged unions [7.3.2], and
    // the members of a nested tagged union are members of the outer union too.
    auto tree = SyntaxTree::fromText(R"(
module top;
    union { union tagged { int d[]; int x; } t; int a; } u1;
    union { union tagged { chandle h; int x; } t; int a; } u2;
    union tagged { union tagged { int d[]; int x; } t; int a; } u3;
    union { union { int x; byte b; } t; int a; } u4;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InvalidUnionMember);
    CHECK(diags[1].code == diag::InvalidUnionMember);
}

TEST_CASE("Untagged unions can't hold class handles or strings") {
    // Dynamic types and chandles can only be members of tagged unions [7.3, 7.3.2].
    auto tree = SyntaxTree::fromText(R"(
class C; endclass

module top;
    union { C c; int a; } u1;
    union { struct { C c; } s; int a; } u2;
    union { string s; int a; } u3;
    union tagged { C c; string s; int a; } u4;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    for (auto& d : diags)
        CHECK(d.code == diag::InvalidUnionMember);
}

TEST_CASE("Packed dimensions on predefined integer types through typedefs and type parameters") {
    // Packed dimensions can't be applied to a predefined-width integer type [7.4.1].
    auto tree = SyntaxTree::fromText(R"(
module top #(parameter type T = int);
    typedef int myint;
    typedef byte mybyte;
    typedef integer myinteger;
    typedef bit [31:0] myvec;
    myint [1:0] mi;
    mybyte [3:0] mb;
    myinteger [1:0] mg;
    T [1:0] mt;
    myvec [1:0] mv;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    for (auto& d : diags)
        CHECK(d.code == diag::PackedDimsOnPredefinedType);
}

TEST_CASE("Identical packed struct and union types must have the same signedness") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    typedef struct packed signed { logic [3:0] a; } s1_t;
    typedef struct packed { logic [3:0] a; } s2_t;
    typedef struct packed signed { logic [3:0] a; } s3_t;
    typedef union packed signed { logic [3:0] a; } u1_t;
    typedef union packed { logic [3:0] a; } u2_t;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    auto& s1 = top.find<TypeAliasType>("s1_t");
    auto& s2 = top.find<TypeAliasType>("s2_t");
    auto& s3 = top.find<TypeAliasType>("s3_t");
    auto& u1 = top.find<TypeAliasType>("u1_t");
    auto& u2 = top.find<TypeAliasType>("u2_t");
    CHECK(!s1.isIdenticalStructUnion(s2));
    CHECK(s1.isIdenticalStructUnion(s3));
    CHECK(!u1.isIdenticalStructUnion(u2));
}

TEST_CASE("Bounded queues with different bounds are not matching types") {
    auto tree = SyntaxTree::fromText(R"(
class box #(type T = int);
    typedef enum { empty, full } state_t;
endclass

class base;
    typedef int q5_t[$:5];
    virtual function void f(q5_t x); endfunction
endclass

class derived extends base;
    typedef int q10_t[$:10];
    virtual function void f(q10_t x); endfunction
endclass

class c;
    typedef int q5_t[$:5];
    typedef int q10_t[$:10];
    extern function void f(q5_t x);
endclass

function void c::f(q10_t x);
endfunction

module m #(parameter type T = int);
endmodule

module top;
    typedef int q5_t[$:5];
    typedef int q5b_t[$:5];
    typedef int q10_t[$:10];
    typedef int qu_t[$];

    localparam bit a = type(q5_t) == type(q10_t);
    localparam bit b = type(q5_t) == type(qu_t);
    localparam bit c = type(q5_t) == type(q5b_t);

    box#(q5_t)::state_t s1;
    box#(q5b_t)::state_t s2;
    initial s1 = s2;

    q5_t x;
    q10_t y;
    qu_t z;
    initial begin
        x = y;
        x = z;
    end

    m #(q5_t) m1();
    m #(q10_t) m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::VirtualArgTypeMismatch);
    CHECK(diags[1].code == diag::MethodArgTypeMismatch);

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    CHECK(top.find<ParameterSymbol>("a").getValue().integer() == 0);
    CHECK(top.find<ParameterSymbol>("b").getValue().integer() == 0);
    CHECK(top.find<ParameterSymbol>("c").getValue().integer() == 1);

    auto& m1 = top.find<InstanceSymbol>("m1");
    auto& m2 = top.find<InstanceSymbol>("m2");
    CHECK(&m1.body != &m2.body);
}

TEST_CASE("Relaxed array state conversions compat flag") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef struct { logic [3:0] a; } ls_t;
    typedef struct { bit [3:0] a; } bs_t;
    typedef enum logic [3:0] { E0, E1 } le_t;
    typedef logic [3:0] l4arr_t[2];

    task automatic read_counters(output logic [63:0] values[32]);
        foreach (values[i]) values[i] = '0;
    endtask
    task automatic take_in(input logic [3:0] v[2]); endtask
    task automatic take_ref(ref logic [3:0] v[2]); endtask
    function automatic l4arr_t get_arr; return '{4'h1, 4'h2}; endfunction

    bit [63:0] counters[32];
    logic [3:0] l4[2];
    bit [3:0] b4[2];
    bit [3:0] b4x3[3];
    bit [3:0] b4d[];
    bit [3:0] b4q[$];
    bit [3:0] b4_2d[2][2];
    logic [3:0] l4_2d[2][2];
    bit [3:0] aab[int];
    logic [3:0] aal[int];
    logic [3:0] aal_s[string];
    logic signed [3:0] ls4[2];
    int i2[2];
    logic [31:0] l32[2];
    bit [7:0] b8[1];
    logic [1:0] l2[4];
    bs_t bsa[2];
    ls_t lsa[2];
    le_t lea[2];
    logic [7:0] pk8;

    initial begin
        // These are allowed.
        read_counters(counters);
        b4 = l4;
        l4 = b4;
        take_in(b4);
        b4 = get_arr();
        b4d = l4;
        b4q = l4;
        b4_2d = l4_2d;
        aab = aal;

        // These are not.
        aab = aal_s;
        ls4 = b4;
        i2 = l32;
        b8 = l2;
        b4x3 = l4;
        bsa = lsa;
        lea = l4;
        b4 = pk8;
        take_ref(b4);
    end
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::RelaxArrayStateConversions;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 9);
    CHECK(diags[0].code == diag::BadAssignment);
    CHECK(diags[1].code == diag::NoImplicitConversion);
    CHECK(diags[2].code == diag::NoImplicitConversion);
    CHECK(diags[3].code == diag::NoImplicitConversion);
    CHECK(diags[4].code == diag::BadAssignment);
    CHECK(diags[5].code == diag::NoImplicitConversion);
    CHECK(diags[6].code == diag::NoImplicitConversion);
    CHECK(diags[7].code == diag::NoImplicitConversion);
    CHECK(diags[8].code == diag::RefTypeMismatch);
}

TEST_CASE("Relaxed array state conversions constant evaluation") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    function automatic bit [3:0] fixed_conv(int i);
        logic [3:0] l[2] = '{4'b1x01, 4'b0z11};
        bit [3:0] b[2];
        b = l;
        return b[i];
    endfunction

    function automatic bit [3:0] queue_conv(int i);
        logic [3:0] l[2] = '{4'b1x01, 4'b0z11};
        bit [3:0] q[$];
        q = l;
        return q[i];
    endfunction

    function automatic logic [3:0] to_four_state(int i);
        bit [3:0] b[] = '{4'h5, 4'ha};
        logic [3:0] l[2];
        l = b;
        return l[i];
    endfunction

    function automatic bit [3:0] nested_conv(int i, int j);
        logic [3:0] l[2][2] = '{'{4'hx, 4'h1}, '{4'b10z1, 4'h3}};
        bit [3:0] b[2][2];
        b = l;
        return b[i][j];
    endfunction

    function automatic bit [3:0] assoc_conv(int i);
        logic [3:0] l[int];
        bit [3:0] b[int];
        l[3] = 4'bx1x1;
        l[7] = 4'h7;
        b = l;
        return b[i];
    endfunction

    localparam bit [3:0] f0 = fixed_conv(0);
    localparam bit [3:0] f1 = fixed_conv(1);
    localparam bit [3:0] q0 = queue_conv(0);
    localparam bit [3:0] q1 = queue_conv(1);
    localparam logic [3:0] t1 = to_four_state(1);
    localparam bit [3:0] n00 = nested_conv(0, 0);
    localparam bit [3:0] n10 = nested_conv(1, 0);
    localparam bit [3:0] n11 = nested_conv(1, 1);
    localparam bit [3:0] a3 = assoc_conv(3);
    localparam bit [3:0] a7 = assoc_conv(7);
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::RelaxArrayStateConversions;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    auto val = [&](std::string_view name) {
        return m.find<ParameterSymbol>(name).getValue().integer().as<uint64_t>().value();
    };

    CHECK(val("f0") == 0b1001);
    CHECK(val("f1") == 0b0011);
    CHECK(val("q0") == 0b1001);
    CHECK(val("q1") == 0b0011);
    CHECK(val("t1") == 0xa);
    CHECK(val("n00") == 0);
    CHECK(val("n10") == 0b1001);
    CHECK(val("n11") == 3);
    CHECK(val("a3") == 0b0101);
    CHECK(val("a7") == 7);
}

TEST_CASE("Array state conversions disallowed without compat flag") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    task automatic read_counters(output logic [63:0] values[32]);
    endtask

    bit [63:0] counters[32];
    logic [3:0] la[2];
    bit [3:0] ba[2];
    initial begin
        read_counters(counters);
        ba = la;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::BadAssignment);
    CHECK(diags[1].code == diag::NoImplicitConversion);
}

TEST_CASE("Declarators of one anonymous struct or union declaration share a type") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int W = 1)(input struct packed { logic [W-1:0] a; } p1, p2);
    struct { int a; } s1[2], s2;
    union packed { int a; } u1, u2;
    struct { struct { int x; } f1, f2; } n;
    wire struct packed { logic b; } w1, w2;
    struct { int a; } s3;
endmodule

module top;
    m #(1) m1(.p1('0), .p2('0));
    m #(4) m2(.p1('0), .p2('0));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto type = [&](std::string_view path) -> const Type& {
        return root.lookupName<ValueSymbol>(path).getType();
    };

    CHECK(&type("top.m1.p1") == &type("top.m1.p2"));
    CHECK(&type("top.m1.s1").getArrayElementType()->getCanonicalType() ==
          &type("top.m1.s2").getCanonicalType());
    CHECK(&type("top.m1.u1") == &type("top.m1.u2"));
    CHECK(&type("top.m1.w1") == &type("top.m1.w2"));
    CHECK(&type("top.m1.s2") != &type("top.m1.s3"));
    CHECK(&type("top.m1.p1") != &type("top.m2.p1"));

    auto& nested = type("top.m1.n").getCanonicalType().as<Scope>();
    CHECK(&nested.find("f1")->as<FieldSymbol>().getType() ==
          &nested.find("f2")->as<FieldSymbol>().getType());

    CHECK(type("top.m1.s1").toString() == "struct{int a;}m.s$2$[0:1]");
    CHECK(type("top.m1.s2").toString() == "struct{int a;}m.s$2");
    CHECK(type("top.m1.u2").toString() == "union packed{int a;}m.u$1");
}
