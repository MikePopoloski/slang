// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/Lookup.h"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/Type.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/SourceManager.h"

TEST_CASE("Explicit import lookup") {
    auto tree = SyntaxTree::fromText(R"(
package Foo;
    parameter int x = 4;
endpackage

import Foo::x;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    const CompilationUnitSymbol* unit = compilation.getRoot().compilationUnits[0];

    LookupResult result;
    ASTContext context(*unit, LookupLocation::max);
    Lookup::name(compilation.parseName("x"), context, LookupFlags::None, result);

    CHECK(result.flags.has(LookupResultFlags::WasImported));
    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::Parameter);
    CHECK(result.found->as<ParameterSymbol>().getValue().integer() == 4);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Wildcard import lookup 1") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    parameter int x = 4;
endpackage

module top;
    import p::*;

    if (1) begin : gen_b
        // (2) A lookup here returns p::x
        parameter int x = 12;
        // (1) A lookup here returns local x
    end
    int x;  // If we do a lookup at (2), this becomes an error
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    const auto& top = *compilation.getRoot().topInstances[0];
    const auto& gen_b = top.body.memberAt<GenerateBlockSymbol>(1);
    const auto& param = gen_b.memberAt<ParameterSymbol>(0);
    CHECK(compilation.getSemanticDiagnostics().filter(DefaultIgnoreWarnings).empty());
    CHECK(param.getValue().integer() == 12);

    // Lookup at (1); should return the local parameter
    LookupResult result;
    ASTContext context(gen_b, LookupLocation::after(param));
    Lookup::name(compilation.parseName("x"), context, LookupFlags::None, result);

    const Symbol* symbol = result.found;
    CHECK(!result.flags.has(LookupResultFlags::WasImported));
    REQUIRE(symbol);
    CHECK(symbol->kind == SymbolKind::Parameter);
    CHECK(symbol == &param);
    CHECK(compilation.getSemanticDiagnostics().filter(DefaultIgnoreWarnings).empty());

    // Lookup at (2); should return the package parameter
    context.lookupIndex = LookupLocation::before(param).getIndex();
    Lookup::name(compilation.parseName("x"), context, LookupFlags::None, result);
    symbol = result.found;

    CHECK(result.flags.has(LookupResultFlags::WasImported));
    REQUIRE(symbol);
    REQUIRE(symbol->kind == SymbolKind::Parameter);
    CHECK(symbol->as<ParameterSymbol>().getValue().integer() == 4);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Wildcard imported name stays visible after a later conflicting wildcard import") {
    auto tree = SyntaxTree::fromText(R"(
package p; localparam int x = 1; endpackage
package q; localparam int x = 2; endpackage

module m1;
    import p::*;
    localparam int a = x;
    import q::*;
    localparam int b = x;
endmodule

module m2;
    import p::*;
    import q::*;
    localparam int c = x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AmbiguousWildcardImport);

    auto& b = compilation.getRoot().lookupName<ParameterSymbol>("m1.b");
    CHECK(b.getValue().integer() == 1);
}

TEST_CASE("Wildcard import lookup 2") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    parameter int x = 4;
endpackage

module top;
    import p::*;

    if (1) begin : gen_b
        parameter int foo = x;
        parameter int x = 12;
        parameter int bar = x;
    end
    int x;  // Should be an error here
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    const auto& top = *compilation.getRoot().topInstances[0];
    const auto& gen_b = top.body.memberAt<GenerateBlockSymbol>(1);

    CHECK(gen_b.find<ParameterSymbol>("foo").getValue().integer() == 4);
    CHECK(gen_b.find<ParameterSymbol>("bar").getValue().integer() == 12);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImportNameCollision);
    REQUIRE(diags[0].notes.size() == 3);
    CHECK(diags[0].notes[0].code == diag::NoteDeclarationHere);
    CHECK(diags[0].notes[1].code == diag::NoteImportedFrom);
    CHECK(diags[0].notes[2].code == diag::NoteDeclarationHere);
}

TEST_CASE("Wildcard import lookup 3") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int x;
endpackage

package p2;
    int x;
endpackage

module top;
    import p::*;
    if (1) begin : b
        initial x = 1; // Imports p::x, not p2::x
        import p2::*;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    const auto& top = *compilation.getRoot().topInstances[0];
    const auto& x = top.body.memberAt<GenerateBlockSymbol>(1)
                        .memberAt<ProceduralBlockSymbol>(0)
                        .getBody()
                        .as<ExpressionStatement>()
                        .expr.as<AssignmentExpression>()
                        .left()
                        .as<NamedValueExpression>()
                        .symbol;

    auto p_x = compilation.getPackage("p")->find("x");
    auto p2_x = compilation.getPackage("p2")->find("x");

    REQUIRE(p_x);
    REQUIRE(p2_x);
    CHECK(&x == p_x);
    CHECK(&x != p2_x);

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Wildcard import lookup 4") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    function int f();
        return 1;
    endfunction
endpackage

package p2;
    function int f();
        return 2;
    endfunction
endpackage

module top;
    import p2::*;
    int x;
    if (1) begin : b
        parameter int x = f();
    end
    import p1::*;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    const auto& top = *compilation.getRoot().topInstances[0];
    const auto& x = top.body.memberAt<GenerateBlockSymbol>(2).memberAt<ParameterSymbol>(0);

    CHECK(x.getValue().integer() == 2);

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Scoped name with a non-class type prefix") {
    auto tree = SyntaxTree::fromText(R"(
typedef int TI;
module m #(type T = int);
    int a = TI::x;
    int b = T::x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NotAClass);
    CHECK(diags[1].code == diag::NotAClass);
}

TEST_CASE("Import collision on a dotted name reported once") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    struct { logic [10:0] x; } s2;
endpackage
module m;
    import p::*;
    if (1) begin : s1
        initial s2.x = 1;
    end
    logic s2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImportNameCollision);
}

TEST_CASE("Package references") {
    auto tree = SyntaxTree::fromText(R"(
package ComplexPkg;
    typedef struct packed {shortint i, r;} Complex;

    typedef enum { FALSE, TRUE } bool_t;
endpackage

module top;
    parameter ComplexPkg::Complex blah1 = '0;

    parameter Complex blah2 = '0; // causes an error

    import ComplexPkg::Complex;
    parameter Complex blah3 = '0; // no error

    // Importing an enum type doesn't import the enumerands
    import ComplexPkg::bool_t;
    bool_t b;
    initial begin
        b = ComplexPkg::   FALSE; // ok
        b = FALSE; // error
    end

    initial begin
        import ComplexPkg::FALSE;
        import ComplexPkg::FALSE;
        b = FALSE;
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::DuplicateImport);
}

TEST_CASE("Package lookup with path") {
    auto tree = SyntaxTree::fromText(R"(
package pkg;
    parameter int x = 42;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    const CompilationUnitSymbol* unit = compilation.getRoot().compilationUnits[0];

    LookupResult result;
    ASTContext context(*unit, LookupLocation::max);
    Lookup::name(compilation.parseName("pkg::x"), context, LookupFlags::None, result);

    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::Parameter);
    CHECK(result.found->as<ParameterSymbol>().getValue().integer() == 42);

    // Verify that the package is in the result.path
    REQUIRE(result.path.size() == 1);
    CHECK(result.path[0].symbol->name == "pkg");
    CHECK(result.path[0].symbol->kind == SymbolKind::Package);
}

TEST_CASE("Package references 2") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef enum { FALSE, TRUE } BOOL;
    const BOOL c = FALSE;
endpackage

package q;
    const int c = 0;
endpackage

module m1;
    initial begin
        import p::*;
        import q::*;
    end

    initial begin
        import p::*;
        import q::*;
        automatic int x = c; // error
    end
endmodule

module m2;
    initial begin
        int c;
        import p::c; // error
    end

    initial begin
        import p::c;
        import q::c; // error
    end

    initial begin
        import q::*;
        automatic int x = c;
        import p::c; // makes line above error
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::AmbiguousWildcardImport);
    CHECK(diags[1].code == diag::Redefinition);
    CHECK(diags[2].code == diag::Redefinition);
    CHECK(diags[3].code == diag::ImportNameCollision);
}

TEST_CASE("Member access") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic a; logic b; } foo;

    initial begin
        foo.a = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Hierarchical reference in CE") {
    auto tree = SyntaxTree::fromText(R"(
module m1;

    if (1) begin : foo
        int i;
        parameter int j = 3;
    end

    localparam int j = foo.i;
    if (foo.i) begin : blk
        int j = asdf;
    end

    localparam int k = baz();

    function logic[foo.i-1:0] bar;
        foo.i = 1; // fine if not called from constant context, otherwise an error
    endfunction

    function automatic int baz;
        int k = foo.j;
    endfunction

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[1].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[2].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[3].code == diag::ConstEvalHierarchicalName);
}

TEST_CASE("Hierarchical reference in CE across modules") {
    auto tree = SyntaxTree::fromText(R"(
module m1;
    localparam int i = foo.bar;
endmodule

module foo;
    int bar;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalHierarchicalName);
}

TEST_CASE("Lookup location for constant function call") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef enum { SDF = 1 } asdf_t;
    parameter int i = foo();

    function int foo;
        return SDF;
    endfunction
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Useful error when lookup before declared in parent scope") {
    auto tree = SyntaxTree::fromText(R"(
module m1;

    int i;
    if (1) begin : blk
        always_comb i = foo;
        type_t something;
    end

    int foo;
    typedef logic type_t;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    auto it = diags.begin();
    CHECK((it++)->code == diag::UsedBeforeDeclared);
    CHECK((it++)->code == diag::UsedBeforeDeclared);
    CHECK(it == diags.end());
}

TEST_CASE("Subroutine lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m1;
    localparam int foo = 3;

    if (1) begin
        int a = foo;
        int b = foo();

        function int foo;
            return 4;
        endfunction
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& block = compilation.getRoot().topInstances[0]->body.memberAt<GenerateBlockSymbol>(1);
    EvalContext context(ASTContext(block, LookupLocation::max), EvalFlags::IsScript);
    CHECK(block.find<VariableSymbol>("a").getInitializer()->eval(context).integer() == 3);
    CHECK(block.find<VariableSymbol>("b").getInitializer()->eval(context).integer() == 4);
}

TEST_CASE("Enum method lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m1;
    typedef enum { FOO = 2, BAR = 6, BAZ } e;
    localparam e asdf = BAR;

    localparam e first = asdf.first;
    localparam e last = asdf.last();
    localparam int count1 = asdf.num;
    localparam int count2 = asdf.num();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& block = compilation.getRoot().topInstances[0]->body;
    CHECK(block.find<ParameterSymbol>("first").getValue().integer() == 2);
    CHECK(block.find<ParameterSymbol>("last").getValue().integer() == 7);
    CHECK(block.find<ParameterSymbol>("count1").getValue().integer() == 3);
    CHECK(block.find<ParameterSymbol>("count2").getValue().integer() == 3);
}

TEST_CASE("Enum value lookup with different source manager") {

    SourceManager sm;
    auto tree = SyntaxTree::fromText(R"(
module m1;
    typedef enum { FOO = 2, BAR = 6, BAZ = 7 } e;

endmodule
)",
                                     sm);

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& block = compilation.getRoot().topInstances[0]->body;

    // Causes `Assertion 'buffer.getId() < bufferEntries.size()' failed`
    auto value = block.lookupName("FOO");
    REQUIRE(value);
    CHECK(value->kind == SymbolKind::EnumValue);

    // Also causes `Assertion 'buffer.getId() < bufferEntries.size()' failed`
    LookupResult result;
    ASTContext context(block, LookupLocation::max);
    Lookup::name(compilation.parseName("FOO"), context, LookupFlags::None, result);
    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::EnumValue);
}

TEST_CASE("Instance array indexing") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic foo;
endinterface

module m;
    I array [4] ();

    always_comb array[0].foo = 1;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().lookupName("m.array[0].foo");
    REQUIRE(foo);
    CHECK(foo->kind == SymbolKind::Variable);
    CHECK(foo->as<VariableSymbol>().getType().isMatching(compilation.getLogicType()));
}

TEST_CASE("Interface array slicing") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module m(I i[3]);
endmodule

module n;
    I i[8] ();
    m m1(i[1:3]);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Instance array indexing errors") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic foo;
endinterface

module m;
    I array [-4:-1] ();

    I notArray ();

    always_comb array[0].foo = 1;
    always_comb array[].foo = 1;
    always_comb notArray[0].foo = 1;

    I arrayInv [-4:a] ();
    always_comb arrayInv[-4:-1][0].foo = 1;
    always_comb array[-4:-1][0].foo = 1;
    always_comb array[-4:a].foo = 1;

    always_comb array[-1:-4].foo = 1;
    always_comb array[-1+:-4].foo = 1;
    always_comb array[-1+:4].foo = 1;

    always_comb array[-2147483647-:3].foo = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    auto it = diags.begin();
    CHECK((it++)->code == diag::ScopeIndexOutOfRange);
    CHECK((it++)->code == diag::InvalidScopeIndexExpression);
    CHECK((it++)->code == diag::ScopeNotIndexable);
    CHECK((it++)->code == diag::UndeclaredIdentifier);
    CHECK((it++)->code == diag::SelectAfterRangeSelect);
    CHECK((it++)->code == diag::UndeclaredIdentifier);
    CHECK((it++)->code == diag::InstanceArrayOrderMismatch);
    CHECK((it++)->code == diag::ValueMustBePositive);
    CHECK((it++)->code == diag::BadInstanceArrayRange);
    CHECK((it++)->code == diag::RangeWidthOverflow);
    CHECK(it == diags.end());
}

TEST_CASE("Generate array indexing") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 1; i < 10; i *= 2) begin : array
        logic foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().lookupName("m.array[8].foo");
    REQUIRE(foo);
    CHECK(foo->kind == SymbolKind::Variable);
    CHECK(foo->as<VariableSymbol>().getType().isMatching(compilation.getLogicType()));
}

TEST_CASE("Unnamed generate array indexing") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 1; i < 10; i *= 2) begin
        logic foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().lookupName("m.genblk1[8].foo", LookupLocation::max,
                                                LookupFlags::AllowUnnamedGenerate);
    REQUIRE(foo);
    CHECK(foo->kind == SymbolKind::Variable);
    CHECK(foo->as<VariableSymbol>().getType().isMatching(compilation.getLogicType()));
}

TEST_CASE("Unnamed if generate lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    if (1) begin
        logic foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().lookupName("m.genblk1.foo", LookupLocation::max,
                                                LookupFlags::AllowUnnamedGenerate);
    REQUIRE(foo);
    CHECK(foo->kind == SymbolKind::Variable);
    CHECK(foo->as<VariableSymbol>().getType().isMatching(compilation.getLogicType()));
}

TEST_CASE("Unnamed else generate lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    if (0) begin
        bit foo;
    end else begin
        logic bar;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().lookupName("m.genblk1.bar", LookupLocation::max,
                                                LookupFlags::AllowUnnamedGenerate);
    REQUIRE(foo);
    CHECK(foo->kind == SymbolKind::Variable);
    CHECK(foo->as<VariableSymbol>().getType().isMatching(compilation.getLogicType()));
}

TEST_CASE("Unnamed case generate lookup") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int switch = 1;
    case (switch)
        1: begin
            logic foo;
        end
    endcase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().lookupName("m.genblk1.foo", LookupLocation::max,
                                                LookupFlags::AllowUnnamedGenerate);
    REQUIRE(foo);
    CHECK(foo->kind == SymbolKind::Variable);
    CHECK(foo->as<VariableSymbol>().getType().isMatching(compilation.getLogicType()));
}

TEST_CASE("Unnamed generate not allowed") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 1; i < 10; i *= 2) begin
        logic foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    LookupResult result;
    ASTContext context(compilation.getRoot(), LookupLocation::max);
    Lookup::name(compilation.parseName("m.genblk1[8].foo"), context, LookupFlags::None, result);
    REQUIRE(!result.found);
}

TEST_CASE("Unnamed generate first not allowed") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 1; i < 10; i *= 2) begin
        logic foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto foo = compilation.getRoot().topInstances[0]->body.lookupName("genblk1[8].foo");
    REQUIRE(!foo);
}

TEST_CASE("Generate array indexing errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 1; i < 10; i *= 2) begin : array
        logic foo;
    end

    always_comb array[7].foo = 1;
    always_comb array[3:7].foo = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    auto it = diags.begin();
    CHECK((it++)->code == diag::ScopeIndexOutOfRange);
    CHECK((it++)->code == diag::InvalidScopeIndexExpression);
    CHECK(it == diags.end());
}

TEST_CASE("Compilation scope vs instantiation scope") {
    auto file1 = SyntaxTree::fromText(R"(
parameter int foo = 42;

module m;
    N n();
endmodule
)");
    auto file2 = SyntaxTree::fromText(R"(
parameter int foo = 84;

module N;
    localparam int baz = foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(file1);
    compilation.addSyntaxTree(file2);
    NO_COMPILATION_ERRORS;

    auto baz = compilation.getRoot().lookupName("m.n.baz");
    REQUIRE(baz);
    CHECK(baz->kind == SymbolKind::Parameter);
    CHECK(baz->as<ParameterSymbol>().getValue().integer() == 84);
}

TEST_CASE("Unit scope disambiguation") {
    auto tree = SyntaxTree::fromText(R"(
parameter int foo = 42;

module m;
    localparam int foo = 19;

    localparam int bar = foo;
    localparam int baz = $unit::foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& bar = compilation.getRoot().lookupName<ParameterSymbol>("m.bar");
    CHECK(bar.getValue().integer() == 19);

    auto& baz = compilation.getRoot().lookupName<ParameterSymbol>("m.baz");
    CHECK(baz.getValue().integer() == 42);
}

TEST_CASE("Unit scope names declared after a definition") {
    auto tree = SyntaxTree::fromText(R"(
localparam int a = 1;

module m;
    localparam int p1 = a;
    localparam int p2 = b;
    localparam int p3 = $unit::b;
    initial f();
endmodule

interface I;
    localparam int p4 = c;
endinterface

program P;
    localparam int p5 = $unit::c;
endprogram

localparam int b = 2;
localparam int c = 3;

task f;
endtask
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);
    CHECK(diags[1].code == diag::UsedBeforeDeclared);
    CHECK(diags[2].code == diag::UsedBeforeDeclared);
    CHECK(diags[3].code == diag::UsedBeforeDeclared);
}

TEST_CASE("Nested definition lookup of preceding deferred members") {
    auto tree = SyntaxTree::fromText(R"(
module m(input wire clk);
    clocking cb @(posedge clk);
    endclocking

    module n;
        initial @(cb);
    endmodule

    n n1();
endmodule

module top;
    wire clk;
    m m1(clk);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Root scope disambiguation") {
    auto tree = SyntaxTree::fromText(R"(
module n;
    int f = 99;
    if (1) begin: n
        int f = 42;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& block = compilation.getRoot().lookupName<GenerateBlockSymbol>("n.n");
    auto& f1 = block.lookupName<VariableSymbol>("n.f");

    EvalContext ctx(ASTContext(block, LookupLocation::max));
    CHECK(f1.getInitializer()->eval(ctx).integer() == 42);

    auto& f2 = block.lookupName<VariableSymbol>("$root.n.f");
    CHECK(f2.getInitializer()->eval(ctx).integer() == 99);
}

TEST_CASE("Malformed name syntax") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    always_comb $unit;
    always_comb $root;
    always_comb local;
    always_comb this;
    always_comb super;
    always_comb unique;
    always_comb and;
    always_comb or;
    always_comb xor;
    always_comb new;

    always_comb asdf.$root.$unit;
    always_comb xor.xor;

    struct { logic a; logic b; } blah;
    always_comb blah.$unit;

endmodule
)");

    // This test just checks that nothing crashes.
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
}

TEST_CASE("Malformed name syntax 2") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    always_comb $unit.foo;
    always_comb $root::bar;
    always_comb foo.asdf::blah;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diagnostics = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diagnostics);
    CHECK(result == R"(
source:4:22: error: invalid access token; '.' should be '::'
    always_comb $unit.foo;
                     ^
source:4:23: error: use of undeclared identifier 'foo'
    always_comb $unit.foo;
                      ^~~
source:5:22: error: invalid access token; '::' should be '.'
    always_comb $root::bar;
                     ^
source:5:22: error: could not resolve hierarchical path name 'bar'
    always_comb $root::bar;
                     ^ ~~~
source:6:17: error: use of undeclared identifier 'foo'
    always_comb foo.asdf::blah;
                ^~~
source:6:25: error: invalid access token; '::' should be '.'
    always_comb foo.asdf::blah;
                        ^
)");
}

TEST_CASE("Upward name lookup") {
    auto tree = SyntaxTree::fromText(R"(
module a;
    integer i;
    b a_b1();
endmodule

module b;
    integer i;
    c b_c1(),
      b_c2();

    initial
        b_c1.i = 2;
endmodule

module c;
    integer i;
    initial begin
        i = 1;
        b.i = 1;
    end
endmodule

module d;
    integer i;
    b d_b1();
    initial begin
        a.i = 1;
        d.i = 5;
        a.a_b1.i = 2;
        d.d_b1.i = 6;
        a.a_b1.b_c1.i = 3;
        d.d_b1.b_c1.i = 7;
        a.a_b1.b_c2.i = 4;
        d.d_b1.b_c2.i = 8;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Upward lookup of simple subroutine and block names") {
    auto tree = SyntaxTree::fromText(R"(
module c;
    int z;
    initial begin
        pt;
        vf;
        disable blk;
        disable pt;
        z = v;
    end
endmodule

module b;
    int v;
    initial begin : blk
        #10;
    end
    task pt; endtask
    function void vf; endfunction
    c c1();
endmodule

module top;
    b b1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // The only error is for the variable; the rest are off-by-default
    // warnings about the upward names.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    size_t undeclared = 0, upward = 0;
    for (auto& diag : diags) {
        if (diag.code == diag::UndeclaredIdentifier)
            undeclared++;
        else if (diag.code == diag::UpwardHierarchicalName)
            upward++;
    }
    CHECK(undeclared == 1);
    CHECK(upward == 4);
}

TEST_CASE("Upward lookup of sequences, properties, and lets") {
    // Tasks, functions, and blocks are searched for upward [23.8]. Sequences
    // and properties are too when instantiated with arguments, as other tools
    // allow, but not let declarations or argument-less sequence references.
    auto tree = SyntaxTree::fromText(R"(
module c;
    logic clk, x;
    int r;
    initial r = plet(1);
    assert property (@(posedge clk) pseq(x));
    assert property (@(posedge clk) pprop(x));
    initial r = pf(1);
    assert property (@(posedge clk) pseq2);
endmodule

module b;
    let plet(a) = a + 1;
    sequence pseq(a); a ##1 a; endsequence
    property pprop(a); a |=> a; endproperty
    function int pf(int a); return a; endfunction
    logic y;
    sequence pseq2; y ##1 y; endsequence
    c c1();
endmodule

module top;
    b b1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    std::vector<int> lines;
    for (auto& diag : diags) {
        if (diag.code == diag::UndeclaredIdentifier)
            lines.push_back(int(compilation.getSourceManager()->getLineNumber(diag.location)));
        else
            CHECK(diag.code == diag::UpwardHierarchicalName);
    }
    CHECK(lines == std::vector<int>{5, 9});
}

TEST_CASE("Upward name unit scope") {
    auto file1 = SyntaxTree::fromText(R"(
module M;
    N n();

    function int foo;
        static logic f = 1;
        return 42;
    endfunction
endmodule
)");

    auto file2 = SyntaxTree::fromText(R"(
module N;
    logic f;
    always_comb f = foo.f;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(file1);
    compilation.addSyntaxTree(file2);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Name lookup from unit scope") {
    auto tree = SyntaxTree::fromText(R"(
int foo = a.baz.bar;

module a;
    if (1) begin : baz
        int bar = 0;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::StaticInitOrder);
}

TEST_CASE("Non-const name selector") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic foo;
endinterface

module M;
    I array1 [4] ();

    int i = 3;
    wire foo = array1[i].foo;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    auto it = diags.begin();
    CHECK((it++)->code == diag::ConstEvalNonConstVariable);
    CHECK(it == diags.end());
}

TEST_CASE("Upward / downward lookup corner cases") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    logic foo;
endpackage

package p2;
    function foo; logic bar; return 1; endfunction
    function func; logic bar; return 1; endfunction
endpackage

interface I;
    logic foo;
endinterface

module top;
    M m_inst();

    function func;
        logic baz;
        return 1;
    endfunction

    if (1) begin : alias_scope
        logic bar;
    end

    if (1) begin : gen2
        logic bar;
        logic [4:0] varArray;
    end

    if (1) begin : gen3
        logic bar;
    end

    I array1 [4] ();
    I array2 [4] ();
    I array3 [4] ();

endmodule

module M;
    import p1::*;
    import p2::*;

    if (1) begin : gen1
        logic baz;
    end

    if (1) begin : gen2
        logic baz;
    end

    if (1) begin : array1
    end

    I array3 [2] ();

    typedef struct { logic [1:0] a; } type_t;
    typedef type_t alias_scope;
    type_t gen3;

    wire blah1 = m_inst.gen3.a[0];             // ok
    localparam int blah2 = int'(m_inst.gen3.a[0]);

    wire a = foo.bar;           // import collision
    wire b = asdf.bar;          // unknown identifier
    wire c = p1::bar;           // unknown member
    wire d = gen1.bar;          // no member
    wire e = func.bar;          // ok
    wire f = func.baz;          // no upward lookup because of import
    wire g = type_t.a;          // can't dot into a typedef
    wire h = alias_scope.bar;   // ok, finds top.alias_scope by upward lookup
    wire i = p3::bar;           // unknown package
    wire j = $unit::bar;        // unknown unit member
    wire k = gen2.bar;          // ok, finds top.gen2.bar
    wire l = gen3.bar;          // doesn't find top.gen3.bar because of local variable
    wire m = gen3.a[1];         // ok
    wire n = array1[0].foo;     // no upward because indexing fails
    wire o = array2[0].foo;     // ok
    wire p = array3[3].foo;     // no upward because indexing fails
    wire q = array2[].foo;      // missing expr
    wire r = .asdf;             // only parser error
    wire s = gen2.varArray[1];  // ok

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
source:64:33: error: reference to 'gen3' by hierarchical name is not allowed in a constant expression
    localparam int blah2 = int'(m_inst.gen3.a[0]);
                                ^~~~~~~~~~~
source:66:14: error: multiple imports found for identifier 'foo'
    wire a = foo.bar;           // import collision
             ^~~
source:43:16: note: imported from here
    import p1::*;
               ^
source:3:11: note: declared here
    logic foo;
          ^
source:44:16: note: imported from here
    import p2::*;
               ^
source:7:14: note: declared here
    function foo; logic bar; return 1; endfunction
             ^
source:67:14: error: use of undeclared identifier 'asdf'
    wire b = asdf.bar;          // unknown identifier
             ^~~~
source:68:16: error: no member named 'bar' in package 'p1'
    wire c = p1::bar;           // unknown member
               ^ ~~~
source:69:18: error: could not resolve hierarchical path name 'bar'
    wire d = gen1.bar;          // no member
                 ^~~~
source:47:15: note: did you mean 'baz'?
        logic baz;
              ^
source:71:18: error: could not resolve hierarchical path name 'baz'
    wire f = func.baz;          // no upward lookup because of import
                 ^~~~
source:8:26: note: did you mean 'bar'?
    function func; logic bar; return 1; endfunction
                         ^
source:72:20: error: cannot use dot operator on a type name
    wire g = type_t.a;          // can't dot into a typedef
             ~~~~~~^~
source:59:39: note: declared here
    typedef struct { logic [1:0] a; } type_t;
                                      ^
source:74:14: error: unknown class or package 'p3'
    wire i = p3::bar;           // unknown package
             ^~
source:75:21: error: use of undeclared identifier 'bar'
    wire j = $unit::bar;        // unknown unit member
                    ^~~
source:77:19: error: no member named 'bar' in 'type_t'
    wire l = gen3.bar;          // doesn't find top.gen3.bar because of local variable
             ~~~~ ^~~
source:79:20: error: hierarchical scope 'array1' is not indexable
    wire n = array1[0].foo;     // no upward because indexing fails
                   ^~~
source:54:20: note: declared here
    if (1) begin : array1
                   ^
source:81:21: error: hierarchical index 3 is out of scope's declared range
    wire p = array3[3].foo;     // no upward because indexing fails
                    ^
source:57:7: note: declared here
    I array3 [2] ();
      ^
source:82:20: error: invalid hierarchical index expression
    wire q = array2[].foo;      // missing expr
                   ^~
source:83:13: error: expected identifier
    wire r = .asdf;             // only parser error
            ^
)");
}

TEST_CASE("Hierarchical names in constant functions") {
    auto tree = SyntaxTree::fromText(R"(
module M;
    localparam int asdf = 10;

    if (1) begin : gen1
    end

    function int foo1;
        return gen1.bar;
    endfunction

    function int foo2;
        return $root.M.asdf;
    endfunction

    localparam int bar = foo1();
    localparam int baz = foo2();

    if (bar == 10) begin : blk1
        localparam int i = 99;
    end

    if (baz == 10) begin : blk2
        localparam int j = 99;
    end

    int legit;
    always_comb legit = foo2();

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diagnostics = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diagnostics);
    CHECK(result == R"(
source:9:20: error: could not resolve hierarchical path name 'bar'
        return gen1.bar;
                   ^~~~
source:13:16: error: reference to 'asdf' by hierarchical name is not allowed in a constant expression
        return $root.M.asdf;
               ^~~~~~~~~~~~
source:17:26: note: in call to 'foo2()'
    localparam int baz = foo2();
                         ^
)");
}

TEST_CASE("Root in port connection") {
    auto tree = SyntaxTree::fromText(R"(
module M;
    N n1($root.M.n1.foo);
    N n2(M.n1.foo);
endmodule

module N(input logic f);
    logic foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Nested block statement lookup") {
    auto tree = SyntaxTree::fromText(R"(
module M;

    initial begin
        begin
            begin : a
                int foo;
            end
        end
        begin : b
            int bar;
        end
    end

    initial begin
        a.foo = 0;
        b.bar = 1;
    end

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnnecessaryBlock);
}

TEST_CASE("Interface array port indexing") {
    auto tree = SyntaxTree::fromText(R"(
interface I #(parameter int foo) ();
endinterface

module M(I i[4]);
    localparam int j = i[0].foo;
endmodule

module N;
    I #(.foo(9)) i[4] ();
    M m(.i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& j = compilation.getRoot().lookupName<ParameterSymbol>("N.m.j");
    CHECK(j.getValue().integer() == 9);
}

TEST_CASE("Package import in module header") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    localparam real foo = 3.14;
endpackage

package q;
    typedef enum { FOO, BAR } baz_t;
endpackage

module M import p::foo, q::*;
    #(parameter real blah = foo)
    (output baz_t b);

    always_comb b = BAR;

endmodule

module N;
    q::baz_t b;
    M m(.*);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& blah = compilation.getRoot().lookupName<ParameterSymbol>("N.m.blah");
    CHECK(blah.getValue().real() == 3.14);
}

TEST_CASE("Parameter override type lookup") {
    auto tree1 = SyntaxTree::fromText(R"(
parameter int blah = 42;
module foo #(parameter int width = 1, parameter logic[width - 1 : 0] bar, parameter int baz = blah);
endmodule
)");
    auto tree2 = SyntaxTree::fromText(R"(
parameter int bar = 255;
module top;
    foo #(.width(8), .bar(bar)) f();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree1);
    compilation.addSyntaxTree(tree2);
    NO_COMPILATION_ERRORS;

    auto& bar = compilation.getRoot().lookupName<ParameterSymbol>("top.f.bar");
    CHECK(bar.getValue().integer() == 255);

    auto& baz = compilation.getRoot().lookupName<ParameterSymbol>("top.f.baz");
    CHECK(baz.getValue().integer() == 42);
}

TEST_CASE("Enums dependent on param") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int stuff) ();
    typedef enum { SDF = stuff, BAZ, BAR[2] } e1;

    int j = BAZ;
    int k = BAR1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Lookup -- type parameter ordering in module header regression") {
    auto tree = SyntaxTree::fromText(R"(
module fifo #(
    parameter int unsigned DATA_WIDTH = 32,
    parameter type dtype = logic[DATA_WIDTH - 1:0]
    )(input dtype data_i);
endmodule

module top;
    fifo f(3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Invalid look up of definition instead of variable") {
    auto tree = SyntaxTree::fromText(R"(
module M;
endmodule

interface I;
endinterface

module N;
    int i = M + 1;
    function I asdf;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DefinitionUsedAsValue);
    CHECK(diags[1].code == diag::DefinitionUsedAsType);
}

TEST_CASE("Lookup in invalid generate block") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int count);
    for (genvar i = 0; i < count; i++) begin: asdf
        logic foo = 0;
    end

    wire i = asdf[0].foo;
endmodule

module n;
    m #(.count(2)) m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package lookup with other symbol of same name") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    logic x;
endpackage

module m;
    enum { p = 1 } sdf;
    wire i = p::x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Lookup with typo correction") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int someInt;
endpackage

module m;
    import p::*;
    int something;
    int foo = someIn;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diagnostics = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diagnostics);
    CHECK(result == R"(
source:9:15: error: use of undeclared identifier 'someIn'; did you mean 'someInt'?
    int foo = someIn;
              ^~~~~~
source:3:9: note: declared here
    int someInt;
        ^
)");
}

TEST_CASE("Typedef / struct member lookup bug") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    typedef logic[1:0] asdf;
    struct { asdf a; } blah;
    localparam int i = $bits(blah.a);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Error for hierarchical reference to automatic variable") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    initial begin : foo
        automatic int asdf = 1;
        asdf++;
    end
    int j = foo.asdf;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AutoVariableHierarchical);
}

TEST_CASE("Class member access") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    parameter int i = 4;
    enum { ASDF = 2 } asdf;

    int foo;
    function void bar();
        C::foo = 1;
    endfunction

    static int foo2;
    static function void bar2(); endfunction
endclass

package P;
    class D;
        typedef int bar;
    endclass
endpackage

module m #(parameter type t = P::D);
    localparam int i = C::i;
    localparam int j = C::ASDF;
    localparam P::D::bar k = 9;
    typedef t::bar tbar;
    localparam tbar l = 9;

    initial begin
        C::foo = 4;
        C::bar();

        C::foo2 = 4;
        C::bar2();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    CHECK(m.find<ParameterSymbol>("i").getValue().integer() == 4);
    CHECK(m.find<ParameterSymbol>("j").getValue().integer() == 2);
    CHECK(m.find<ParameterSymbol>("k").getValue().integer() == 9);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NonStaticClassProperty);
    CHECK(diags[1].code == diag::NonStaticClassMethod);
}

TEST_CASE("Lookup: various corner cases and error detection") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module m;
    struct { int asdf; } asdf;

    if (1) begin : block
        int foobar;
    end

    int foo = 4;
    int j = foo #(5).bar;
    int k = block.foobar #(5);
    int l = asdf.asdf #(5);

    genvar g;
    int m = g.foo;

    class C;
        int asdf;
    endclass

    int n = C[3]::foo::bar;
    int o = C::asdf::bar;
    int p = C #(5)::bar;
    int q = C::$bar;

    class G #(int i);
    endclass

    int r = G#()::foo;
    int s = $foo;

    import p::*;
    int t = unknown;

    localparam int u = $root.m.block.foobar;

    I iface();
    localparam int v = iface.bar;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 13);
    CHECK(diags[0].code == diag::NotAGenericClass);
    CHECK(diags[1].code == diag::NotAGenericClass);
    CHECK(diags[2].code == diag::NotAGenericClass);
    CHECK(diags[3].code == diag::NotAHierarchicalScope);
    CHECK(diags[4].code == diag::InvalidScopeIndexExpression);
    CHECK(diags[5].code == diag::NotAClass);
    CHECK(diags[6].code == diag::NotAGenericClass);
    CHECK(diags[7].code == diag::ExpectedIdentifier);
    CHECK(diags[8].code == diag::ParamHasNoValue);
    CHECK(diags[9].code == diag::UnknownSystemName);
    CHECK(diags[10].code == diag::UnknownPackage);
    CHECK(diags[11].code == diag::ConstEvalHierarchicalName);
    CHECK(diags[12].code == diag::CouldNotResolveHierarchicalPath);
}

TEST_CASE("Unqualified lookup for empty names") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Lookups of an empty name string should always return nullptr (not found).
    CHECK(Lookup::unqualified(compilation.getRoot(), "") == nullptr);
    CHECK(Lookup::unqualifiedAt(compilation.getRoot(), "", LookupLocation::max, {}) == nullptr);
}

TEST_CASE("Invalid array name lookups") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module m;
    I ia[1 / 0] ();
    int a = ia[3];

    for (genvar i = 0; i < 10; i /= 0) begin : arr
    end
    int b = arr[3];
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::DivisionByZero});
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ValueMustNotBeUnknown);
    CHECK(diags[1].code == diag::GenvarUnknownBits);
}

TEST_CASE("Modport lookup restrictions") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic f;
    logic g;
    parameter int foo = 1;
    typedef int type_t;
    modport m(input f, type_t);
endinterface

module m(I.m i);
    wire a = i.f;
    logic b = i.g;
    logic c = i.foo;
endmodule

module top;
    I i();
    m m1(i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::NotAllowedInModport);
    CHECK(diags[1].code == diag::InvalidModportAccess);
}

TEST_CASE("Lookup into uninstantiated module") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter p);
    UnknownMod #(3) um(1,2);
endmodule

module top;
    m #(1) m1();
    initial m1.um.foo.bar = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownModule);
}

TEST_CASE("Hierarchical name inside unused module") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter p);
    int i = $root.foo.baz;
    int j = foo.bar.baz;
endmodule

module top;
    initial $display("hello");
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Interface param with unknown module") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    an_interface #() u_an_interface ();
    some_module #() u_an_instance( .the_inteface (u_an_interface) );
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UnknownModule);
    CHECK(diags[1].code == diag::UnknownModule);
}

TEST_CASE("Lookup with unused selectors") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    logic i;
    modport m(input i);
endinterface

module N (I i);
endmodule

module M;
    I i();
    N n(i.m[3]);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ScopeNotIndexable);
}

TEST_CASE("Upward lookup with different resolutions") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i = foo.bar;
endmodule

module n;
    m m1();
    if (1) begin : foo
        int bar;
    end
endmodule

module o;
    m m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::StaticInitValue);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Upward call with different resolutions -- GH #1993") {
    // OneArg.f needs an argument, so the call under B is in error. B is written second
    // because that is the instance a shared body would hide.
    auto tree = SyntaxTree::fromText(R"(
module NoArg;
    function automatic int f();
        return 1;
    endfunction
endmodule

module OneArg;
    function automatic int f(int a);
        return a;
    endfunction
endmodule

module Caller;
    initial $display("%0d", cfg.f());
endmodule

module A;
    NoArg cfg();
    Caller c();
endmodule

module B;
    OneArg cfg();
    Caller c();
endmodule

module top;
    A a();
    B b();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::TooFewArguments);
}

TEST_CASE("Upward call by simple name with different resolutions -- GH #1993") {
    // The same as above, with the function found by its simple name in the
    // instantiating module.
    auto tree = SyntaxTree::fromText(R"(
module Caller;
    initial $display("%0d", f());
endmodule

module A;
    function automatic int f();
        return 1;
    endfunction
    Caller c();
endmodule

module B;
    function automatic int f(int a);
        return a;
    endfunction
    Caller c();
endmodule

module top;
    A a();
    B b();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::TooFewArguments);
}

TEST_CASE("Upward sequence and property with different resolutions -- GH #1993") {
    // NoSeq declares neither, so both assertions under B are in error.
    auto tree = SyntaxTree::fromText(R"(
module HasSeq;
    logic clk, x;
    sequence s;
        @(posedge clk) x;
    endsequence
    property p;
        @(posedge clk) x;
    endproperty
endmodule

module NoSeq;
endmodule

module User;
    assert property (cfg.s);
    assert property (cfg.p);
endmodule

module A;
    HasSeq cfg();
    User u();
endmodule

module B;
    NoSeq cfg();
    User u();
endmodule

module top;
    A a();
    B b();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::CouldNotResolveHierarchicalPath);
    CHECK(diags[1].code == diag::CouldNotResolveHierarchicalPath);
}

TEST_CASE("Package export lookup") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    int x, y;
endpackage

package p2;
    import p1::x;
    export p1::*; // exports p1::x as the name "x";
                  // p1::x and p2::x are the same declaration
endpackage

package p3;
    import p1::*;
    import p2::*;
    export p2::*;
    int q = x;
    // p1::x and q are made available from p3. Although p1::y
    // is a candidate for import, it is not actually imported
    // since it is not referenced. Since p1::y is not imported,
    // it is not made available by the export.
endpackage

package p4;
    import p1::*;
    export p1::*;

    function void foo;
        static int y = x; // p1::x is made available by the export
    endfunction
endpackage

package p5;
    import p4::*;
    import p1::*;
    export p1::x;
    export p4::x; // p4::x refers to the same declaration
                  // as p1::x so this is legal.
endpackage

package p6;
    import p1::*;
    export p1::x;
    int x; // Error. export p1::x is considered to
           // be a reference to "x" so a subsequent
           // declaration of x is illegal.
endpackage

package p7;
    int y;
endpackage

package p8;
    export *::*; // Exports both p7::y and p1::x.
    import p7::y;
    import p1::x;
endpackage

package p9;
    export foo::*;
    export p8::baz;
    import p1::x;
    export p1::x;
    export p6::x;
    export p1::x;
endpackage

package p10;
    import p1::*;
    export p1::x;
    int foo = x;
endpackage

package p11;
    import p1::*;
    int foo = x;
    export p6::x;
endpackage

package p12;
    int x;
endpackage

package p13;
    import p1::*;
    int foo = x;
    export p12::x;
endpackage

module top;
    import p2::*;
    import p4::*;
    int y = x; // x is p1::x
    int z = p5::x;
    int w = p8::y;
    int r = p3::y;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(
        {diag::StaticInitOrder, diag::StaticInitValue});
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::Redefinition);
    CHECK(diags[1].code == diag::UnknownPackage);
    CHECK(diags[2].code == diag::UnknownPackageMember);
    CHECK(diags[3].code == diag::PackageExportNotImported);
    CHECK(diags[4].code == diag::ImportNameCollision);
    CHECK(diags[5].code == diag::ImportNameCollision);
    CHECK(diags[6].code == diag::UnknownPackageMember);
}

TEST_CASE("Imported names not visible to importers without export -- GH #1877") {
    auto tree = SyntaxTree::fromText(R"(
package a_pkg;
   localparam A = 1;
endpackage

package b_pkg;
   import a_pkg::A;
endpackage

package a2_pkg;
   localparam A = 2;
endpackage

module m;
  import b_pkg::*;
  import a2_pkg::*;
  localparam MW = A; // a_pkg::A is not exported from b_pkg, so this is a2_pkg::A.
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    CHECK(m.find<ParameterSymbol>("MW").getValue().integer() == 2);
}

TEST_CASE("Imported names not visible via scoped access without export -- GH #1877") {
    auto tree = SyntaxTree::fromText(R"(
package a_pkg;
   localparam A = 1;
endpackage

package b_pkg;
   import a_pkg::A;
endpackage

module m;
  localparam MW = b_pkg::A; // Error: A is imported but not exported from b_pkg.
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownPackageMember);
}

TEST_CASE("Imported names visible to importers with explicit export -- GH #1877") {
    auto tree = SyntaxTree::fromText(R"(
package a_pkg;
   localparam A = 1;
endpackage

package b_pkg;
   import a_pkg::A;
   export a_pkg::A;
endpackage

package a2_pkg;
   localparam A = 2;
endpackage

module m;
  import b_pkg::*;
  import a2_pkg::*;
  localparam MW = A; // Ambiguous: b_pkg exports a_pkg::A and a2_pkg::A is imported.
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::AmbiguousWildcardImport);
}

TEST_CASE("Explicit package re-export of imported class") {
    auto tree = SyntaxTree::fromText(R"(
package base_pkg;
    virtual class BaseTxnT;
    endclass
endpackage

package model_pkg;
    import base_pkg::BaseTxnT;
    export base_pkg::BaseTxnT;

    virtual class RoutedTxnT extends BaseTxnT;
    endclass
endpackage

package export_pkg;
    import model_pkg::RoutedTxnT;
    export model_pkg::RoutedTxnT;
endpackage

package indirect_pkg;
    import export_pkg::RoutedTxnT;
    export export_pkg::RoutedTxnT;
endpackage

package user_pkg;
    import indirect_pkg::RoutedTxnT;

    class UserTxnT extends RoutedTxnT;
    endclass
endpackage

module top;
    import user_pkg::UserTxnT;
    UserTxnT t;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Explicit export of symbol not imported via a matching wildcard") {
    // The exported name exists in the target package but is neither explicitly
    // imported nor wildcard imported from that package into the exporting one, so
    // the export is invalid. The wildcard import of an unrelated package exercises
    // the package-name-mismatch skip in the import search.
    auto tree = SyntaxTree::fromText(R"(
package p;
    int x;
endpackage

package q;
    int z;
endpackage

package m;
    import q::*;
    export p::x;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackageExportNotImported);
}

TEST_CASE("Explicit exports of the same name from different packages collide") {
    auto tree = SyntaxTree::fromText(R"(
package a;
    int x;
endpackage

package b;
    int x;
endpackage

package m;
    import a::*;
    import b::*;
    export a::x;
    export b::x;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImportNameCollision);
}

TEST_CASE("Star export doesn't re-export names owned by an unexported package") {
    // p1::x is wildcard imported into m and referenced, but only p2 is star
    // exported, so importing m::x from another package must fail.
    auto tree = SyntaxTree::fromText(R"(
package p1;
    int x;
endpackage

package p2;
    int y;
endpackage

package m;
    import p1::*;
    import p2::*;
    export p2::*;
    int z = x;
endpackage

package user;
    import m::x;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::StaticInitValue});
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownPackageMember);
}

TEST_CASE("Star export re-exports a wildcard-imported enum value") {
    // The exported symbol (an enum value) is nested inside the enum type rather
    // than directly in the package, so resolving its owning package requires
    // walking up more than one scope.
    auto tree = SyntaxTree::fromText(R"(
package p1;
    enum { AVAL, BVAL } e1;
endpackage

package m;
    import p1::*;
    export p1::*;
    int z = AVAL;
endpackage

package user;
    import m::AVAL;
    int w = AVAL;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::StaticInitValue});
    REQUIRE(diags.empty());

    auto p1Aval = compilation.getPackage("p1")->find("AVAL");
    REQUIRE(p1Aval);
    CHECK(compilation.getPackage("m")->findForImport("AVAL") == p1Aval);
}

TEST_CASE("Mutually re-exporting packages resolve without crashing") {
    // a and b each import a symbol from the other and re-export it, forming a cycle
    // in the package dependency graph. Such a cycle has no valid separate-compilation
    // order and other tools reject it; slang doesn't currently diagnose it because it
    // elaborates the whole design at once. This test checks that we handle it without
    // crashing or reporting spurious errors, not that such cycles are legal.
    //
    // TODO: slang should detect package import/export cycles and report an error.
    auto tree = SyntaxTree::fromText(R"(
package a;
    import b::y;
    int x;
    export b::y;
endpackage

package b;
    import a::x;
    int y;
    export a::x;
endpackage

module top;
    import a::y;
    import b::x;
    int p = a::y + b::x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::StaticInitValue});
    REQUIRE(diags.empty());

    // The re-exported names resolve to the originating package's declarations.
    CHECK(compilation.getPackage("a")->findForImport("y") ==
          compilation.getPackage("b")->find("y"));
    CHECK(compilation.getPackage("b")->findForImport("x") ==
          compilation.getPackage("a")->find("x"));
}

TEST_CASE("Hierarchical lookup of type name") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    var type(n.foo) asdf = 1;
endmodule

module n;
    typedef int foo;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::TypeHierarchical);
}

TEST_CASE("$unit is not hierarchical") {
    auto tree = SyntaxTree::fromText(R"(
typedef int foo;

module m;
    var type($unit::foo) asdf = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("$unit does not allow forward references") {
    auto tree = SyntaxTree::fromText(R"(
task t;
    int x;
    x = 5 + b; // illegal - "b" is defined later
    x = 5 + $unit::b; // illegal - $unit adds no special forward referencing
endtask

bit b;
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UsedBeforeDeclared);
    CHECK(diags[1].code == diag::UsedBeforeDeclared);
}

TEST_CASE("Exporting an imported enum member regress") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    typedef enum { A, B } asdf_t;
endpackage

package p2;
    import p1::*;
    export p1::A;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Imported param referenced from const func") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int foo = bar();

    function int bar;
        return pkg::baz;
    endfunction
endmodule

package pkg;
    parameter int baz = 3;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Invalid name component lookup handling") {
    auto tree = SyntaxTree::fromText(R"(
class C;
endclass

module m;
    C c;
    int i = !new;
    int k;
    initial begin
        k = c.randomize with { local::unique; };
        k = c.randomize with { local::new; };
        k = c.randomize with { local::local; };
        k = new.foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 7);
    CHECK(diags[0].code == diag::UnexpectedNameToken);
    CHECK(diags[1].code == diag::UnexpectedNameToken);
    CHECK(diags[2].code == diag::MisplacedNew);
    CHECK(diags[3].code == diag::ExpectedIdentifier);
    CHECK(diags[4].code == diag::ExpectedToken);
    CHECK(diags[5].code == diag::UnexpectedNameToken);
    CHECK(diags[6].code == diag::NewKeywordQualified);
}

TEST_CASE("Port / attribute lookup location regress GH #676") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
endinterface

module m (
    clk,
    ram,
    iface
);
parameter S = "no_rw_check";

input logic clk;

(* ramstyle = S *)
output reg [31:0] ram [15:0];

(* ramstyle = S *)
I iface;

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Used-before-declared opt-in corner case of self-referential symbol") {
    auto tree = SyntaxTree::fromText(R"(
parameter int i = 1;

module m;
    parameter int i = i;
endmodule

int foo;
covergroup cg;
    foo: coverpoint foo;
endgroup
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Exception for accessing incomplete forward typedef") {
    auto tree = SyntaxTree::fromText(R"(
typedef C;
function void foo;
    C::T::bar();
endfunction

class D;
    static function void bar;
    endfunction
endclass

class C;
    typedef D T;
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package cannot refer to $unit or have hierarchical ref") {
    auto tree = SyntaxTree::fromText(R"(
int i = 0;

package p;
    int j = i;
    int k = $unit::i;
    int l = m.l;

    function foo;
        static int n = bar.n;
    endfunction

    function bar;
        int n;
    endfunction
endpackage

module m;
    int l = 0;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::CompilationUnitFromPackage);
    CHECK(diags[1].code == diag::CompilationUnitFromPackage);
    CHECK(diags[2].code == diag::StaticInitOrder);
    CHECK(diags[3].code == diag::HierarchicalFromPackage);
}

TEST_CASE("Package cannot refer to names imported into $unit") {
    auto tree = SyntaxTree::fromText(R"(
package q;
    int y, z;
    function int g; return 1; endfunction
endpackage

import q::*;
import q::y;

package p;
    function int f();
        return z + y + g();
    endfunction
endpackage

package p2;
    import q::*;
    function int f();
        return z + y + g();
    endfunction
endpackage

module top;
    initial $display(p::f(), p2::f(), z);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::CompilationUnitFromPackage);
    CHECK(diags[1].code == diag::CompilationUnitFromPackage);
    CHECK(diags[2].code == diag::CompilationUnitFromPackage);
}

TEST_CASE("Package can refer to std package items") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    function automatic void f();
        process proc = process::self();
        semaphore s = new;
        mailbox #(int) m = new;
    endfunction
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Virtual interface access is not necessarily hierarchical") {
    auto tree = SyntaxTree::fromText(R"(
interface Blah;
    int i;
endinterface

interface Bus;
    logic clk;
    logic a;
    clocking cb @(posedge clk);
        output a;
    endclocking

    Blah blah();
endinterface

package P;
    class BFM;
        virtual Bus intf;
        task drive_txn();
            forever begin
                @(intf.cb);
                intf.cb.a <= 1'b1;
                intf.blah.i = 1;
            end
        endtask
    endclass
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Selector of dotted interface array access") {
    auto tree = SyntaxTree::fromText(R"(
interface Iface;
endinterface

module m;
    localparam int foo = 3;
    if (1) begin : asdf
        Iface i[foo]();
    end
    n #(foo) n1(asdf.i[0]);
endmodule

module n #(parameter count)(Iface i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Error for dotting into instance array") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int i;
endmodule

module n;
    m m1[3] ();
    initial m1.i = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DotIntoInstArray);
}

TEST_CASE("Undeclared identifier -- package correction") {
    auto tree = SyntaxTree::fromText(R"(
package my_pkg;
endpackage

module m;
    int i = my_pkg;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredButFoundPackage);
}

TEST_CASE("Wildcard lookup doesn't import from packages") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int i;
endpackage

module n(input int i);
endmodule

module m;
    import p::*;
    n n1(.*);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ImplicitNamedPortNotFound);
}

TEST_CASE("Wildcard lookup uses existing imports") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int i;
endpackage

module n(input int i);
endmodule

module m;
    import p::*;
    n n1(.*);

    if (1) begin
        wire integer j = i;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package self-import loop") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    export m;
    import p::*;
    K[1] t;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Check no crash.
    compilation.getAllDiagnostics();
}

TEST_CASE("Bind instantiation can't see into $unit, can't import") {
    auto tree = SyntaxTree::fromText(R"(
`default_nettype none

module m;
    import p::*;
endmodule

logic foo;
logic x;
int j;

module n #(parameter int i)
          (input logic a, b, foo);
endmodule

checker c (logic t, bar);
endchecker

package p;
    logic bar;
endpackage

module top;
    bind m n #(.i(j)) n1(.a(x), .b(bar), .foo);
    bind m c c1(.t(x), .bar);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
    CHECK(diags[1].code == diag::UndeclaredIdentifier);
    CHECK(diags[2].code == diag::UndeclaredIdentifier);
    CHECK(diags[3].code == diag::ImplicitNamedPortNotFound);
    CHECK(diags[4].code == diag::UndeclaredIdentifier);
    CHECK(diags[5].code == diag::ImplicitNamedPortNotFound);
}

TEST_CASE("Bind type parameter overrides cannot trigger wildcard imports") {
    SECTION("Unused wildcard-imported type in target") {
        auto tree = SyntaxTree::fromText(R"(
package P;
    typedef int t_t;
endpackage

module target;
    import P::*;
endmodule

module probe #(parameter type T = bit);
endmodule

module top;
    target u();
    bind target probe #(.T(t_t)) p1();
    bind target probe #(.T(type(t_t))) p2();
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 2);
        CHECK(diags[0].code == diag::UndeclaredIdentifier);
        CHECK(diags[1].code == diag::UndeclaredIdentifier);
    }

    SECTION("Already-imported wildcard type in target and source") {
        auto tree = SyntaxTree::fromText(R"(
package P;
    typedef bit [3:0] t_t;
endpackage

module target;
    import P::*;
    t_t used_var;
endmodule

module probe #(parameter type T = bit);
endmodule

module top;
    import P::*;
    target u();
    bind target probe #(.T(t_t)) p1();
    bind target probe #(.T(type(t_t))) p2();
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);
        NO_COMPILATION_ERRORS;

        auto& root = compilation.getRoot();
        CHECK(root.lookupName<Type>("top.u.p1.T").getBitWidth() == 4);
        CHECK(root.lookupName<Type>("top.u.p2.T").getBitWidth() == 4);
    }

    SECTION("Already-imported wildcard type in target only") {
        auto tree = SyntaxTree::fromText(R"(
package P;
    typedef bit [3:0] t_t;
endpackage

module target;
    import P::*;
    t_t used_var;
endmodule

module probe #(parameter type T = bit);
endmodule

module top;
    target u();
    bind target probe #(.T(t_t)) p1();
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::BindTypeParamNotFound);
    }

    SECTION("Unit wildcard import disallowed while unit typedef remains valid") {
        auto tree = SyntaxTree::fromText(R"(
package P;
    typedef int pkg_t;
endpackage

import P::*;
typedef bit [3:0] unit_t;

module target;
endmodule

module probe #(parameter type T = bit);
endmodule

module top;
    target u();
    bind target probe #(.T(pkg_t)) p1();
    bind target probe #(.T(unit_t)) p2();
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::UndeclaredIdentifier);
        CHECK(compilation.getRoot().lookupName<Type>("top.u.p2.T").getBitWidth() == 4);
    }

    SECTION("Inline unpacked struct, union, and enum types in bind overrides") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    typedef int t_t;
    localparam int foo = 1;
endpackage

localparam int unit_p = 2;

module target;
    import P::*;
endmodule

module probe #(parameter type T = bit);
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe #(.T(struct { t_t f; })) p1();
    bind target probe #(.T(union { t_t f; })) p2();
    bind target probe #(.T(struct { int f = foo; int g = unit_p; })) p3();
    bind target probe #(.T(union { int f = foo; })) p4();
    bind target probe #(.T(enum t_t { A = foo, B = unit_p, C })) p5();
    bind target probe #(.T(t_t)) p6();
    bind target probe_val p7(.x(foo));
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 10);
        for (auto& d : diags)
            CHECK(d.code == diag::UndeclaredIdentifier);
    }

    SECTION("Forward-referenced enum value in bind override under AllowUseBeforeDeclare") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    localparam int foo = 4;
endpackage

localparam int unit_p = 4;

module target;
    import P::*;
endmodule

module probe #(parameter type T = bit);
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe #(.T(enum { A = B, B = foo })) p1();
    bind target probe #(.T(enum { C = $bits(logic [D-1:0]), D = foo })) p2();
    bind target probe #(.T(enum { E = $bits(logic [F-1:0]), F = unit_p })) p3();
    bind target probe_val p4(.x(foo));
endmodule
)");

        CompilationOptions options;
        options.flags |= CompilationFlags::AllowUseBeforeDeclare;
        Compilation compilation(options);
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 4);
        for (auto& d : diags)
            CHECK(d.code == diag::UndeclaredIdentifier);
    }

    SECTION("Valid inline unpacked struct, union, and enum types in bind overrides") {
        auto tree = SyntaxTree::fromText(R"(
package P;
    typedef bit [7:0] t_t;
    localparam int base_val = 3;
endpackage

module target;
    import P::*;
    t_t used_var = t_t'(base_val);
    localparam int local_val = 5;
endmodule

module probe #(parameter type T = bit);
endmodule

module top;
    import P::*;
    target u();
    bind target probe #(.T(struct { rand t_t a = t_t'(base_val); struct { int b = local_val; } s; })) p1();
    bind target probe #(.T(union { t_t a = t_t'(base_val); int b; })) p2();
    bind target probe #(.T(enum t_t { A = t_t'(base_val), B })) p3();
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);
        NO_COMPILATION_ERRORS;

        auto& root = compilation.getRoot();
        CHECK(root.lookupName<Type>("top.u.p1.T").isUnpackedStruct());
        CHECK(root.lookupName<Type>("top.u.p1.T").getBitstreamWidth() == 40);
        CHECK(root.lookupName<Type>("top.u.p2.T").isUnpackedUnion());
        CHECK(root.lookupName<Type>("top.u.p2.T").getBitstreamWidth() == 32);
        CHECK(root.lookupName<Type>("top.u.p3.T").getBitWidth() == 8);
        CHECK(root.lookupName<EnumValueSymbol>("top.u.B").getValue().integer() == 4);
    }

    SECTION("Enum in bind directive attribute resolves in source scope") {
        auto tree = SyntaxTree::fromText(R"(
package P;
    typedef bit [7:0] t_t;
    localparam int k = 3;
endpackage

module target;
    typedef enum { L0 = 1 } local_e_t;
    int y = L0;
endmodule

module probe;
endmodule

module top;
    import P::*;
    target u();
    (* my_attr = int'(enum t_t { A = k }'(0)) *) bind target probe p1();
    int x = A;
    bind top probe p_self();
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);
        NO_COMPILATION_ERRORS;

        auto& root = compilation.getRoot();
        CHECK(root.lookupName<EnumValueSymbol>("top.A").getValue().integer() == 3);
        CHECK(root.lookupName<EnumValueSymbol>("top.u.L0").getValue().integer() == 1);
    }

    SECTION("Inline enum inside array method with-clause in bind override") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    typedef int t_t;
    localparam int k = 1;
endpackage

module target;
    import P::*;
    int arr[2];
endmodule

module probe #(parameter type T = bit);
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe #(.T(type(arr.find(x) with (x == int'(enum t_t { A = k }'(0)))))) p1();
    bind target probe_val p2(.x(k));
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 3);
        for (auto& d : diags)
            CHECK(d.code == diag::UndeclaredIdentifier);
    }
}

TEST_CASE("Bind interface port connections cannot trigger wildcard imports or see $unit") {
    SECTION("Disallowed wildcard imports and $unit references") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    int foo = 1;
endpackage

int unit_var = 2;

interface my_if;
    logic sig;
    modport mp(input sig);
endinterface

module target;
    import P::*;
    function automatic int check_vif(virtual my_if v);
        return int'(v != null);
    endfunction
endmodule

module probe_if(my_if v);
endmodule

module probe_if_mp(my_if.mp v);
endmodule

module probe_if_named(my_if foo);
endmodule

module probe_if_unit(my_if unit_var);
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe_if p1(.v(foo));
    bind target probe_if_mp p2(.v(foo.mp));
    bind target probe_if_named p3(.foo);
    bind target probe_if_named p4(.*);
    bind target probe_val p5(.x(check_vif(foo)));
    bind target probe_val p6(.x(foo == 1));
    bind target probe_if p7(.v(unit_var));
    bind target probe_if_mp p8(.v(unit_var.mp));
    bind target probe_if_unit p9(.unit_var);
    bind target probe_if_unit p10(.*);
    bind target probe_val p11(.x(foo));
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 11);
        CHECK(diags[0].code == diag::UndeclaredIdentifier);
        CHECK(diags[1].code == diag::UndeclaredIdentifier);
        CHECK(diags[2].code == diag::ImplicitNamedPortNotFound);
        CHECK(diags[3].code == diag::ImplicitNamedPortNotFound);
        CHECK(diags[4].code == diag::UndeclaredIdentifier);
        CHECK(diags[5].code == diag::UndeclaredIdentifier);
        CHECK(diags[6].code == diag::UndeclaredIdentifier);
        CHECK(diags[7].code == diag::UndeclaredIdentifier);
        CHECK(diags[8].code == diag::ImplicitNamedPortNotFound);
        CHECK(diags[9].code == diag::ImplicitNamedPortNotFound);
        CHECK(diags[10].code == diag::UndeclaredIdentifier);
    }

    SECTION("Valid interface and virtual interface port connections in bind") {
        auto tree = SyntaxTree::fromText(R"(
interface my_if;
    logic sig;
    modport mp(input sig);
endinterface

module target;
    my_if if1();
    my_if if_arr[2]();
    function automatic int check_vif(virtual my_if v);
        return int'(v != null);
    endfunction
endmodule

module probe_if(my_if v);
endmodule

module probe_if_arr(my_if.mp v[2]);
endmodule

module probe_if_named(my_if if1);
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe_if p1(.v(if1));
    bind target probe_if_arr p2(.v(if_arr.mp));
    bind target probe_if_named p3(.if1);
    bind target probe_if_named p4(.*);
    bind target probe_val p5(.x(check_vif(if1)));
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);
        NO_COMPILATION_ERRORS;
    }
}

TEST_CASE("Bind array bounds, pattern keys, and class/scope lookups disallow wildcard imports") {
    SECTION("Disallowed wildcard imports and $unit array bounds") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    typedef int t_t;
    localparam int foo = 2;
    class C;
    endclass
endpackage

localparam int unit_p = 2;

typedef int unit_t;

typedef struct {
    int a;
} s_t;

module target;
    import P::*;
endmodule

module probe_mod(input int x);
endmodule

module probe_type #(parameter type T = bit);
endmodule

module probe_pat(input s_t s);
endmodule

checker chk;
endchecker

module top;
    target u();
    bind target probe_mod p1[foo-1:0](.x(0));
    bind target probe_mod p2[unit_p-1:0](.x(0));
    bind target chk c1[foo-1:0]();
    bind target probe_pat p3(.s('{t_t: 1, default: 0}));
    bind target probe_pat p4(.s('{unit_t: 1}));
    bind target probe_mod p5(.x(C::new()));
    bind target probe_type #(.T(t_t)) p6();
    bind target probe_type #(.T(C)) p7();
    bind target probe_mod p8(.x(foo));
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 9);
        CHECK(diags[0].code == diag::UndeclaredIdentifier);
        CHECK(diags[1].code == diag::UndeclaredIdentifier);
        CHECK(diags[2].code == diag::UndeclaredIdentifier);
        CHECK(diags[3].code == diag::UnknownMember);
        CHECK(diags[4].code == diag::MisplacedNew);
        CHECK(diags[5].code == diag::UndeclaredIdentifier);
        CHECK(diags[6].code == diag::UndeclaredIdentifier);
        CHECK(diags[7].code == diag::UndeclaredIdentifier);
        CHECK(diags[8].code == diag::UndeclaredIdentifier);
    }

    SECTION("Scope and coverage system functions in bind port under 1800-2023") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    int foo = 1;
endpackage

int unit_var = 2;
string unit_str = "hi";

module target;
    import P::*;
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe_val p1(.x($timeunit(foo)));
    bind target probe_val p2(.x($timeunit(unit_var)));
    bind target probe_val p3(.x($coverage_get(1, 1, unit_str)));
    bind target probe_val p4(.x($timeunit($unit)));
    bind target probe_val p5(.x(foo));
endmodule
)");

        CompilationOptions options;
        options.languageVersion = LanguageVersion::v1800_2023;
        Compilation compilation(options);
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 4);
        for (auto& d : diags)
            CHECK(d.code == diag::UndeclaredIdentifier);
    }

    SECTION("Randomize constraint shadow check in bind disallows wildcard imports") {
        auto tree = SyntaxTree::fromText(R"(
`default_nettype none

package P;
    int y = 1;
endpackage

class C;
    rand int y;
endclass

module target;
    import P::*;
    C obj;
endmodule

module probe #(parameter type T = bit);
endmodule

module probe_val(input int x);
endmodule

module top;
    target u();
    bind target probe #(.T(type(obj.randomize() with { y == 1; }))) p1();
    bind target probe_val p2(.x(y));
endmodule
)");

        Compilation compilation;
        compilation.addSyntaxTree(tree);

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::UndeclaredIdentifier);
    }
}

TEST_CASE("Enum in inherited class lookup regress -- GH #1177") {
    auto tree = SyntaxTree::fromText(R"(
package P;
    typedef class C1;

    class C2 extends C1;
        constraint c {
            if (e == A) {
            }
        }

        function f();
            enum {X, Y} z;
            z = X;
        endfunction
    endclass

    class C1;
        rand enum {A, B} e;
    endclass
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Enum initializer cycle") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    enum { A = 1, B = A, C = D, D = D, E = foo(), F = bar() } e;
    function foo;
        return A;
    endfunction
    function int bar;
        return F;
    endfunction
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::EnumValueDuplicate);
    CHECK(diags[1].code == diag::UsedBeforeDeclared);
    CHECK(diags[2].code == diag::ConstEvalParamCycle);
    CHECK(diags[3].code == diag::EnumValueDuplicate);
    CHECK(diags[4].code == diag::ConstEvalParamCycle);
    CHECK(diags[5].code == diag::ConstEvalIdUsedInCEBeforeDecl);
}

TEST_CASE("Enum base type cycles") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    enum logic [$bits(p::A):0] { A } a;
endpackage

class C;
    typedef enum logic [$bits(C::B):0] { B } t;
endclass

module m;
    enum logic [$bits(m.D):0] { D } d;
    typedef enum logic [$bits(type(m.E)):0] { E } e_t;
    enum logic [$bits(m.f2):0] { F } f1, f2;
    enum logic [$bits(m.G):0] { H } g;
    enum logic [$bits(m.g):0] { G } h;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 6);
    CHECK(diags[0].code == diag::RecursiveDefinition);
    CHECK(diags[1].code == diag::RecursiveDefinition);
    CHECK(diags[2].code == diag::RecursiveDefinition);
    CHECK(diags[3].code == diag::RecursiveDefinition);
    CHECK(diags[4].code == diag::RecursiveEnum);
    CHECK(diags[5].code == diag::RecursiveDefinition);
}

TEST_CASE("Instance range select lookup") {
    auto tree = SyntaxTree::fromText(R"(
module n;
endmodule

module m;
    n n1[2:1][3:5] ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto sym = compilation.getRoot().lookupName("m.n1[1][3:4]");
    REQUIRE(sym);

    auto& arr = sym->as<InstanceArraySymbol>();
    CHECK(arr.elements[0]->getHierarchicalPath() == "m.n1[1][3]");
    CHECK(arr.elements[1]->getHierarchicalPath() == "m.n1[1][4]");

    sym = compilation.getRoot().lookupName("m.n1[2][5-:2]");
    REQUIRE(sym);

    auto& arr2 = sym->as<InstanceArraySymbol>();
    CHECK(arr2.elements[0]->getHierarchicalPath() == "m.n1[2][4]");
    CHECK(arr2.elements[1]->getHierarchicalPath() == "m.n1[2][5]");
}

TEST_CASE("Instance array select lookup path includes selected array once") {
    auto tree = SyntaxTree::fromText(R"(
module n;
endmodule

module m;
    n n1[2] ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    ASTContext context(m, LookupLocation::max);

    LookupResult result;
    Lookup::name(compilation.parseName("n1[1]"), context, LookupFlags::None, result);

    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::Instance);
    CHECK(!result.flags.has(LookupResultFlags::IsHierarchical));

    REQUIRE(result.path.size() == 2);
    CHECK(result.path[0].symbol->kind == SymbolKind::InstanceArray);
    CHECK(result.path[0].symbol->name == "n1");
    CHECK(result.path[1].symbol->kind == SymbolKind::Instance);

    result.clear();
    ASTContext rootContext(compilation.getRoot(), LookupLocation::max);
    Lookup::name(compilation.parseName("m.n1[1]"), rootContext, LookupFlags::None, result);

    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::Instance);
    CHECK(result.flags.has(LookupResultFlags::IsHierarchical));

    REQUIRE(result.path.size() == 3);
    CHECK(result.path[0].symbol->kind == SymbolKind::Instance);
    CHECK(result.path[0].symbol->name == "m");
    CHECK(result.path[1].symbol->kind == SymbolKind::InstanceArray);
    CHECK(result.path[1].symbol->name == "n1");
    CHECK(result.path[2].symbol->kind == SymbolKind::Instance);
}

TEST_CASE("Generate block array select lookup path includes selected array once") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    for (genvar i = 0; i < 2; i++) begin : g
        logic foo;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& m = compilation.getRoot().lookupName<InstanceSymbol>("m").body;
    ASTContext context(m, LookupLocation::max);

    LookupResult result;
    Lookup::name(compilation.parseName("g[1]"), context, LookupFlags::None, result);

    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::GenerateBlock);
    REQUIRE(result.path.size() == 2);
    CHECK(result.path[0].symbol->kind == SymbolKind::GenerateBlockArray);
    CHECK(result.path[0].symbol->name == "g");
    CHECK(result.path[1].symbol->kind == SymbolKind::GenerateBlock);

    result.clear();
    ASTContext rootContext(compilation.getRoot(), LookupLocation::max);
    Lookup::name(compilation.parseName("m.g[1].foo"), rootContext, LookupFlags::None, result);

    REQUIRE(result.found);
    CHECK(result.found->kind == SymbolKind::Variable);
    CHECK(result.flags.has(LookupResultFlags::IsHierarchical));
    REQUIRE(result.path.size() == 4);
    CHECK(result.path[0].symbol->kind == SymbolKind::Instance);
    CHECK(result.path[0].symbol->name == "m");
    CHECK(result.path[1].symbol->kind == SymbolKind::GenerateBlockArray);
    CHECK(result.path[1].symbol->name == "g");
    CHECK(result.path[2].symbol->kind == SymbolKind::GenerateBlock);
    CHECK(result.path[3].symbol->kind == SymbolKind::Variable);
    CHECK(result.path[3].symbol->name == "foo");
}

TEST_CASE("Package export without corresponding candidate for import") {
    auto tree = SyntaxTree::fromText(R"(
package P1;
  integer x;
  integer y;
endpackage

package P2;
  import P1::x;
  export P1::y; // Should fail, P1::y has not been imported.
endpackage

module test;
  initial begin
    $display("FAILED");
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::PackageExportNotImported);
}

TEST_CASE("Package export must name the package the declaration was imported from") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    localparam int a = 1, b = 2;
endpackage

package p2;
    import p1::a;
    import p1::b;
    export p1::a;
    export p1::b;
endpackage

package p3;
    import p1::a;
    export p2::a; // Error, imported from p1, not p2
endpackage

package p4;
    import p1::*;
    localparam int q = a;
    export p2::a; // Error, there is no import from p2
endpackage

package p5;
    import p1::a;
    import p2::*;
    export p2::a; // Fine, p2::a is the same declaration and is a candidate for import
endpackage

package p6;
    import p1::*;
    import p2::*;
    localparam int q = a;
    export p1::a;
    export p2::a;
    export p2::b;
endpackage

module m;
    import p6::*;
    localparam int r = a + b;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::PackageExportNotImported);
    CHECK(diags[1].code == diag::PackageExportNotImported);
}

TEST_CASE("Upwards genblk collision") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam int a = 0;
endmodule

module top;
    m genblk1();
    n n1();
endmodule

module n;
    if (1) begin
        wire a = 1;
    end

    int b = genblk1.a;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Unqualified genblk collision") {
    auto tree = SyntaxTree::fromText(R"(
struct { int a; } genblk1;

module m;
    if (1) begin end

    int b;
    always_comb b = genblk1.a;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Genblk access not allowed") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    if (1) begin
        logic foo;
    end

    initial $display(genblk1.foo);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    auto it = diags.begin();
    CHECK(compilation.getSourceManager()->getLineNumber(it->location) == 7);
    CHECK((it++)->code == diag::UnnamedGenerateReference);
    CHECK(it == diags.end());
}

TEST_CASE("Allow genblk access") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    if (1) begin
        logic foo;
    end

    initial $display(genblk1.foo);
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUnnamedGenerate;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Class scope lookup in package regress") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    class C #(parameter int i = 1);
        typedef int T;
    endclass
endpackage

module m;
    p::C c;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Recursive package import regress") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    import p2::*;
    typedef T T2;
endpackage

package p2;
    import p1::*;
    typedef T2 T;
endpackage

module m;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::RecursiveDefinition);
}

TEST_CASE("Scoped references to a symbol from within its own type") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    localparam logic [$bits(p::a):0] a = 1;
endpackage

class C;
    static logic [$bits(C::b):0] b;
    class D; static logic [$bits(C::D::c):0] c; endclass
endclass

class E #(int N = 1);
    static logic [$bits(E#(1)::d):0] d;
endclass

typedef struct { int i; } s_t;
class F;
    static F h;
    static logic [$bits(h.e):0] e;
    static s_t s;
    static logic [$bits(s.i):0] ok;
endclass

module m;
    E #(1) e;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    for (auto& d : diags)
        CHECK(d.code == diag::RecursiveDefinition);
}

TEST_CASE("Used-before-declared flag with parameters") {
    auto tree = SyntaxTree::fromText(R"(
module m(
  input wire clk,
  output wire [WIDTH-1:0] rd, // use before declaration
  input wire we,
  input wire [1:0] delta,
  input wire [WIDTH-1:0] wd // use before declaration
);

  parameter DEPTH = 16;
  parameter WIDTH = 16;
  localparam BITS = (WIDTH * DEPTH) - 1;
endmodule

module DFFRAM_4K
(
    CLK,
    WE,
    EN,
    Di,
    Do,
    A
);
    input           CLK;
    input   [3:0]   WE;
    input           EN;
    input   [31:0]  Di;
    output  [31:0]  Do;
    input   [7+$clog2(COLS):0]   A;

    //WBD
    localparam COLS=4;
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Pick correct variable with use before declaration over local var") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam K = 4;

    function automatic int f;
        bit [K:0] width; // Should use localparam K
        int K;
        f = 12;
    endfunction
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Pick correct variable with use before declaration over param") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    localparam K = 4;

    function automatic bit[K:0] f;
        input bit [K:0] width; // Should use localparam K
        input int K;
        f = 12;
    endfunction
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Method lookup within parent modules") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    child ch();

    function automatic int f;
        return 12;
    endfunction

    task t;
    endtask
endmodule

module child;
    grandchild gc();

    initial $display(f());
endmodule

module grandchild;
    initial begin
        $display(f());
        t();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Upward hierarchical name warning") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    logic flag;
    child ch();

    function int foo;
        return 1;
    endfunction
endmodule

module child;
    wire w = top.flag;
    int i = foo();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::UpwardHierarchicalName);
    CHECK(diags[1].code == diag::UpwardHierarchicalName);
}

TEST_CASE("Did-you-mean for struct member") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic foo; logic bar; } s;
    initial begin
        s.foi = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownMember);
    REQUIRE(diags[0].notes.size() == 1);
    CHECK(diags[0].notes[0].code == diag::NoteDidYouMean);
}

TEST_CASE("Did-you-mean for class member") {
    auto tree = SyntaxTree::fromText(R"(
class C;
    int foobar;
    function void test();
        int x = this.fobar;
    endfunction
endclass
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownMember);
    REQUIRE(diags[0].notes.size() == 1);
    CHECK(diags[0].notes[0].code == diag::NoteDidYouMean);
}

TEST_CASE("Did-you-mean for package member") {
    auto tree = SyntaxTree::fromText(R"(
package pkg;
    int myValue = 42;
endpackage

module m;
    int x = pkg::myValu;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownPackageMember);
    REQUIRE(diags[0].notes.size() == 1);
    CHECK(diags[0].notes[0].code == diag::NoteDidYouMean);
}

TEST_CASE("Did-you-mean for hierarchical path member") {
    auto tree = SyntaxTree::fromText(R"(
module child;
    logic mySignal;
endmodule

module top;
    child c();
    initial begin
        c.mySignal_ = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::CouldNotResolveHierarchicalPath);
    REQUIRE(diags[0].notes.size() == 1);
    CHECK(diags[0].notes[0].code == diag::NoteDidYouMean);
}

TEST_CASE("No did-you-mean for completely wrong member name") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    struct packed { logic foo; } s;
    initial begin
        s.xyz = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownMember);
    CHECK(diags[0].notes.size() == 0);
}

TEST_CASE("Redefinition -- first definition wins") {
    auto tree = SyntaxTree::fromText(R"(
module m;
  int i = 5;
  int i = 99;
  bit [3:0] j;
  bit [3:0] j = 4'b1010;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::Redefinition);
    CHECK(diags[1].code == diag::Redefinition);

    auto& body = compilation.getRoot().topInstances[0]->body;

    // 'i' resolves to 'int' (first definition), not the second 'int i = 99'
    auto& iSym = body.find<VariableSymbol>("i");
    CHECK(iSym.getType().getBitWidth() == 32);
    CHECK(iSym.getType().isSigned());

    // 'j' resolves to the first 'bit [3:0] j' which has no initializer
    auto& jSym = body.find<VariableSymbol>("j");
    CHECK(jSym.getInitializer() == nullptr);
}

TEST_CASE("Duplicate wildcard import is redundant") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int x;
endpackage

module m;
    import p::*;
    import p::*;
    int y = x;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DuplicateImport);
    CHECK(diags[1].code == diag::StaticInitValue);
}

TEST_CASE("Wildcard export of names wildcard-imported through a re-exporting package") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    int x;
endpackage

package p2;
    import p1::x;
    export p1::*;
endpackage

package p3;
    import p2::*;
    export p2::*;
    function int q; return x; endfunction
endpackage

package p4;
    import p1::*;
    import p2::*;
    export p2::*;
    function int q; return x; endfunction
endpackage

module t;
    import p3::*;
    initial x = 1;
endmodule

module u;
    initial begin
        p3::x = 1;
        p4::x = 2;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package variable declared after use is not hidden by top-level instance") {
    auto tree = SyntaxTree::fromText(R"(
package p;
  class catcher;
    static function void summarize();
      top.info(1);
      top.info();
    endfunction
  endclass
  class root;
    function void info(int i = 0); endfunction
  endclass
  const root top = new;

  checker chk;
    function automatic void f(); top.info(1); endfunction
    root top = new;
  endchecker
endpackage

module top;
  initial p::catcher::summarize();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Module variable declared after use is not hidden by top-level instance") {
    auto tree = SyntaxTree::fromText(R"(
class root;
  function void info(int i); endfunction
endclass

module m;
  function void f(); top.info(1); endfunction
  root top = new;
endmodule

module n;
  function void f(); other.info(1); endfunction
  root other = new;
endmodule

module top;
  m m1();
endmodule

module other;
  function void info(string s, int j); endfunction
  n n1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Dotted names prefer a nearer instance over a top-level module of the same name") {
    // Every name below should resolve to x.top; the top-level module 'top'
    // has members of the same names that would fail to bind if chosen.
    auto tree = SyntaxTree::fromText(R"(
module y;
    int v;
    event e;
    function void f0(); endfunction
    function void f1(int i); endfunction
    task t1(int i); endtask
    leaf u();
endmodule

module leaf;
endmodule

module child;
    initial begin
        top.v = 1;
        top.f0();
        top.f1(1);
        top.t1(1);
        -> top.e;
        $printtimescale(top.u);
        $asserton(0, top.u);
        $dumpvars(0, top.u);
    end
endmodule

module x;
    y top();
    child c();
endmodule

module top;
    string v;
    int e;
    int u;
    function void f0(int i, int j); endfunction
    function void f1(int i, int j); endfunction
    task t1(int i, int j); endtask
    x x();
endmodule
)");

    for (bool useBeforeDeclare : {false, true}) {
        CompilationOptions options;
        if (useBeforeDeclare)
            options.flags |= CompilationFlags::AllowUseBeforeDeclare;

        Compilation compilation(options);
        compilation.addSyntaxTree(tree);
        NO_COMPILATION_ERRORS;
    }
}

TEST_CASE("A module naming itself is not an upward reference") {
    auto tree = SyntaxTree::fromText(R"(
module k;
    int n;
    initial begin : blk
        k.n = 1;
        disable k.blk;
    end
endmodule

module m;
    int n;
    k k1();
    initial begin : blk
        m.n = 1;
        m.k1.n = 2;
        disable m.blk;
    end
endmodule

module chk;
endmodule

bind m.k1 chk c();
)");

    CompilationOptions options;
    options.topModules.emplace("m");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK(diags.empty());
}

TEST_CASE("Coverpoint expression with allow-use-before-declare prefers earlier sample arg") {
    auto tree = SyntaxTree::fromText(R"(
module top;
  covergroup cg with function sample(bit [2:0] clear, bit [1:0] state);
    clear_cp: coverpoint clear;
    clear_x_state: cross clear, state;
  endgroup
  cg c = new;
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowUseBeforeDeclare;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}
