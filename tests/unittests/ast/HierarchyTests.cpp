// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/text/SourceManager.h"

// Walks up from a generate block to the enclosing if/case/loop-generate node.
// Needed because if-else and case arms sit under an intermediate
// ElseClause / StandardCaseItem / DefaultCaseItem syntax node.
static const SyntaxNode* constructOf(const GenerateBlockSymbol& block) {
    auto s = block.getSyntax();
    const SyntaxNode* p = s ? s->parent : nullptr;
    while (p && p->kind != SyntaxKind::IfGenerate && p->kind != SyntaxKind::CaseGenerate &&
           p->kind != SyntaxKind::LoopGenerate) {
        p = p->parent;
    }
    return p;
}

TEST_CASE("Finding top level") {
    auto file1 = SyntaxTree::fromText(
        "module A; endmodule\nmodule B; A a(); endmodule\nmodule C; endmodule");
    auto file2 = SyntaxTree::fromText(
        "module D; B b(); E e(); endmodule\nmodule E; module C; endmodule C c(); endmodule");

    Compilation compilation;
    compilation.addSyntaxTree(file1);
    compilation.addSyntaxTree(file2);

    const RootSymbol& root = compilation.getRoot();
    REQUIRE(root.topInstances.size() == 2);
    CHECK(root.topInstances[0]->name == "C");
    CHECK(root.topInstances[1]->name == "D");
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Finding top level - 2") {
    auto tree1 = SyntaxTree::fromText(R"(
module top;
endmodule

module nottop;
endmodule
)");
    auto tree2 = SyntaxTree::fromText(R"(
module foo #(parameter int f = 2) ();
    if (f != 2) begin
        nottop nt();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree2);
    compilation.addSyntaxTree(tree1);
    NO_COMPILATION_ERRORS;

    const RootSymbol& root = compilation.getRoot();
    REQUIRE(root.topInstances.size() == 2);
    CHECK(root.topInstances[0]->name == "foo");
    CHECK(root.topInstances[1]->name == "top");
}

TEST_CASE("Duplicate module") {
    auto tree = SyntaxTree::fromText(R"(
module top #(parameter int foo = 3) ();
endmodule

module top #(parameter real r, int i) ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateDefinition);
}

TEST_CASE("Duplicate module as auto-top -- only one instance created") {
    // When duplicate module definitions both qualify as top modules,
    // only one top-level instance should be created.
    auto tree = SyntaxTree::fromText(R"(
module foo;
endmodule

module foo;
endmodule

module bar;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateDefinition);

    auto& root = compilation.getRoot();
    REQUIRE(root.topInstances.size() == 2);
    CHECK(root.topInstances[0]->name == "bar");
    CHECK(root.topInstances[1]->name == "foo");
}

TEST_CASE("Duplicate package") {
    auto tree = SyntaxTree::fromText(R"(
package pack;
endpackage

package pack;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateDefinition);
}

TEST_CASE("Instance missing name") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule

module n;
    m();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InstanceNameRequired);
}

TEST_CASE("Module children (simple)") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    Child child();
endmodule

module Child;
    Leaf leaf();
endmodule

module Leaf #(parameter int foo = 4)();
    parameter localp = foo;
endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body;
    const auto& leaf = instance.memberAt<InstanceSymbol>(0).body.memberAt<InstanceSymbol>(0).body;
    const auto& foo = leaf.find<ParameterSymbol>("foo");
    CHECK(foo.getValue().integer() == 4);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Module children (conditional generate)") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    Child child();
endmodule

module Child #(parameter foo = 4)();
    if (foo == 4) begin
        Leaf #(1) leaf();
    end
    else begin
        if (1) always_comb blaz = blob;
        Leaf #(2) leaf();
    end
endmodule

module Leaf #(parameter int foo = 4)();
    parameter localp = foo;
endmodule
)");

    Compilation compilation;
    auto& instance = evalModule(tree, compilation).body;
    auto& child = instance.memberAt<InstanceSymbol>(0).body;
    CHECK(!child.memberAt<GenerateBlockSymbol>(1).isUninstantiated);
    CHECK(child.memberAt<GenerateBlockSymbol>(2).isUninstantiated);

    auto& leaf = child.memberAt<GenerateBlockSymbol>(1).memberAt<InstanceSymbol>(0).body;
    const auto& foo = leaf.find<ParameterSymbol>("foo");
    CHECK(foo.getValue().integer() == 1);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Module children (loop generate)") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int limit = 10)();
    for (genvar i = 0; i < limit; i += 1) begin
        Leaf #(i) leaf();
    end
endmodule

module Leaf #(parameter int foo)();
endmodule
)");

    Compilation compilation;
    const auto& instance = evalModule(tree, compilation).body.memberAt<GenerateBlockArraySymbol>(1);

    REQUIRE(std::ranges::distance(instance.members()) == 11);

    for (uint32_t i = 0; i < 10; i++) {
        auto& leaf = instance.memberAt<GenerateBlockSymbol>(i + 1).memberAt<InstanceSymbol>(1).body;
        auto& foo = leaf.find<ParameterSymbol>("foo");
        CHECK(foo.getValue().integer() == i);
    }
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Module children (case generate)") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int val = 10)();
    case (val)
        2,3: begin : u1 end
        10: u2: begin end
    endcase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    compilation.getRoot().lookupName<GenerateBlockSymbol>("Top.u2");
}

TEST_CASE("Generate construct provenance is preserved") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int MODE = 1, parameter int N = 3)();
    // if-generate
    if (MODE == 1) begin : if_true
        int a;
    end
    else begin : if_false
        int b;
    end

    // case-generate
    case (MODE)
        1, 2: begin : case_item_lo
            int c;
        end
        default: begin : case_default
            int d;
        end
    endcase

    // loop-generate with external genvar
    genvar g;
    for (g = 0; g < N; g = g + 1) begin : loop_arr
        int e;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();

    // if-generate
    auto& ifTrue = root.lookupName<GenerateBlockSymbol>("Top.if_true");
    auto& ifFalse = root.lookupName<GenerateBlockSymbol>("Top.if_false");
    CHECK(ifTrue.branchKind == GenerateBranchKind::IfTrue);
    CHECK(ifFalse.branchKind == GenerateBranchKind::IfFalse);
    CHECK(!ifTrue.isUninstantiated);
    CHECK(ifFalse.isUninstantiated);
    REQUIRE(ifTrue.getConditionExpression() != nullptr);
    CHECK(ifTrue.getConditionExpression() == ifFalse.getConditionExpression());
    CHECK(ifTrue.caseItemExpressions.empty());
    CHECK(ifTrue.getArrayIndex() == nullptr);
    REQUIRE(constructOf(ifTrue) != nullptr);
    CHECK(constructOf(ifTrue)->kind == SyntaxKind::IfGenerate);
    CHECK(constructOf(ifTrue) == constructOf(ifFalse));

    // case-generate
    auto& caseItem = root.lookupName<GenerateBlockSymbol>("Top.case_item_lo");
    auto& caseDefault = root.lookupName<GenerateBlockSymbol>("Top.case_default");
    CHECK(caseItem.branchKind == GenerateBranchKind::CaseItem);
    CHECK(caseDefault.branchKind == GenerateBranchKind::CaseDefault);
    REQUIRE(caseItem.getConditionExpression() != nullptr);
    CHECK(caseItem.getConditionExpression() == caseDefault.getConditionExpression());
    CHECK(caseItem.caseItemExpressions.size() == 2);
    CHECK(caseDefault.caseItemExpressions.empty());
    CHECK(caseItem.getArrayIndex() == nullptr);
    REQUIRE(constructOf(caseItem) != nullptr);
    CHECK(constructOf(caseItem)->kind == SyntaxKind::CaseGenerate);
    CHECK(constructOf(caseItem) == constructOf(caseDefault));

    // loop-generate: the array's getSyntax() returns the LoopGenerateSyntax
    // directly; each entry block's getSyntax()->parent walks up to that same
    // construct.
    auto& loopArr = root.lookupName<GenerateBlockArraySymbol>("Top.loop_arr");
    CHECK(loopArr.initialExpression != nullptr);
    CHECK(loopArr.stopExpression != nullptr);
    CHECK(loopArr.iterExpression != nullptr);
    REQUIRE(loopArr.loopVariable != nullptr);
    CHECK(loopArr.loopVariable->kind == SymbolKind::Variable);
    CHECK(loopArr.loopVariable->name == "g");
    REQUIRE(loopArr.loopVariable->getSyntax() != nullptr);
    CHECK(loopArr.loopVariable->getSyntax()->kind == SyntaxKind::IdentifierName);
    REQUIRE(loopArr.loopVariable->getSyntax()->parent != nullptr);
    CHECK(loopArr.loopVariable->getSyntax()->parent->kind == SyntaxKind::GenvarDeclaration);
    REQUIRE(loopArr.getSyntax() != nullptr);
    CHECK(loopArr.getSyntax()->kind == SyntaxKind::LoopGenerate);
    CHECK(loopArr.entries.size() == 3);
    for (auto entry : loopArr.entries) {
        CHECK(entry->branchKind == GenerateBranchKind::LoopIteration);
        CHECK(constructOf(*entry) == loopArr.getSyntax());
        CHECK(entry->getArrayIndex() != nullptr);
        CHECK(entry->getConditionExpression() == nullptr);
    }
}

TEST_CASE("Generate provenance for nested if-in-if with begin/end") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int A = 1, parameter int B = 1)();
    if (A == 1) begin : outer
        if (B == 1) begin : inner
            int x;
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& outer = root.lookupName<GenerateBlockSymbol>("Top.outer");
    auto& inner = root.lookupName<GenerateBlockSymbol>("Top.outer.inner");

    auto outerConstruct = constructOf(outer);
    auto innerConstruct = constructOf(inner);
    REQUIRE(outerConstruct != nullptr);
    REQUIRE(innerConstruct != nullptr);
    CHECK(outerConstruct->kind == SyntaxKind::IfGenerate);
    CHECK(innerConstruct->kind == SyntaxKind::IfGenerate);
    CHECK(outerConstruct != innerConstruct);

    CHECK(outer.branchKind == GenerateBranchKind::IfTrue);
    CHECK(inner.branchKind == GenerateBranchKind::IfTrue);
    REQUIRE(outer.getConditionExpression() != nullptr);
    REQUIRE(inner.getConditionExpression() != nullptr);
    CHECK(outer.getConditionExpression() != inner.getConditionExpression());
}

TEST_CASE("Generate provenance for directly-nested if-in-if") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int A = 1, parameter int B = 1)();
    if (A == 1)
        if (B == 1) begin : t
            int x;
        end
        else begin : f
            int y;
        end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& t = root.lookupName<GenerateBlockSymbol>("Top.t");
    auto& f = root.lookupName<GenerateBlockSymbol>("Top.f");

    auto innerIf = constructOf(t);
    REQUIRE(innerIf != nullptr);
    CHECK(innerIf->kind == SyntaxKind::IfGenerate);
    CHECK(innerIf == constructOf(f));

    CHECK(t.branchKind == GenerateBranchKind::IfTrue);
    CHECK(f.branchKind == GenerateBranchKind::IfFalse);
    REQUIRE(t.getConditionExpression() != nullptr);
    CHECK(t.getConditionExpression() == f.getConditionExpression());

    // The directly-nested outer construct is reachable by continuing the walk.
    const SyntaxNode* outerIf = innerIf->parent;
    while (outerIf && outerIf->kind != SyntaxKind::IfGenerate)
        outerIf = outerIf->parent;
    REQUIRE(outerIf != nullptr);
    CHECK(outerIf != innerIf);
}

TEST_CASE("Generate provenance for case inside if") {
    auto tree = SyntaxTree::fromText(R"(
module Top #(parameter int A = 1, parameter int MODE = 1)();
    if (A == 1) begin : wrapper
        case (MODE)
            1, 2: begin : m1 end
            default: begin : md end
        endcase
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& wrapper = root.lookupName<GenerateBlockSymbol>("Top.wrapper");
    auto& m1 = root.lookupName<GenerateBlockSymbol>("Top.wrapper.m1");
    auto& md = root.lookupName<GenerateBlockSymbol>("Top.wrapper.md");

    CHECK(wrapper.branchKind == GenerateBranchKind::IfTrue);
    auto wrapperConstruct = constructOf(wrapper);
    REQUIRE(wrapperConstruct != nullptr);
    CHECK(wrapperConstruct->kind == SyntaxKind::IfGenerate);

    CHECK(m1.branchKind == GenerateBranchKind::CaseItem);
    CHECK(md.branchKind == GenerateBranchKind::CaseDefault);
    auto m1Construct = constructOf(m1);
    REQUIRE(m1Construct != nullptr);
    CHECK(m1Construct->kind == SyntaxKind::CaseGenerate);
    CHECK(m1Construct == constructOf(md));

    // Walk up from the inner case-generate to the enclosing if-generate.
    const SyntaxNode* cur = m1Construct->parent;
    while (cur && cur->kind != SyntaxKind::IfGenerate)
        cur = cur->parent;
    REQUIRE(cur != nullptr);
    CHECK(cur == wrapperConstruct);
}

TEST_CASE("Generate provenance with inline genvar") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    for (genvar i = 0; i < 2; i = i + 1) begin : arr
        int x;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& arr = compilation.getRoot().lookupName<GenerateBlockArraySymbol>("Top.arr");
    REQUIRE(arr.loopVariable != nullptr);
    CHECK(arr.loopVariable->kind == SymbolKind::Variable);
    CHECK(arr.loopVariable->name == "i");
    REQUIRE(arr.loopVariable->getSyntax() != nullptr);
    CHECK(arr.loopVariable->getSyntax()->kind == SyntaxKind::IdentifierName);
    // Inline form: fabricated IdentifierNameSyntax has no parent linkage.
    CHECK(arr.loopVariable->getSyntax()->parent == nullptr);
    // Source location matches the LoopGenerate identifier token.
    REQUIRE(arr.getSyntax() != nullptr);
    auto& loop = arr.getSyntax()->as<LoopGenerateSyntax>();
    auto& idSyntax = arr.loopVariable->getSyntax()->as<IdentifierNameSyntax>();
    CHECK(idSyntax.identifier.location() == loop.identifier.location());
    CHECK(arr.entries.size() == 2);
}

TEST_CASE("Loop-generate stop/iter expressions reference loopVariable") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    genvar g;
    for (g = 0; g < 3; g = g + 1) begin : arr
        int e;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& arr = compilation.getRoot().lookupName<GenerateBlockArraySymbol>("Top.arr");
    REQUIRE(arr.loopVariable != nullptr);
    REQUIRE(arr.stopExpression != nullptr);
    REQUIRE(arr.iterExpression != nullptr);

    auto& stopSym =
        arr.stopExpression->as<BinaryExpression>().left().as<NamedValueExpression>().symbol;
    CHECK(&stopSym == arr.loopVariable);

    auto& iterSym =
        arr.iterExpression->as<AssignmentExpression>().left().as<NamedValueExpression>().symbol;
    CHECK(&iterSym == arr.loopVariable);
}

TEST_CASE("Program instantiation") {
    auto tree = SyntaxTree::fromText(R"(
program p1 #(parameter int foo)
            (input wire clk,
             input wire rst);
    int i;
    initial begin
        i = foo;
    end
endprogram

module m;
    logic clk;
    logic rst;

    p1 #(1) bus(.*);
endmodule
)");

    Compilation compilation;
    evalModule(tree, compilation);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package declaration") {
    auto tree = SyntaxTree::fromText(R"(
module Top;
    parameter int blah = Foo::x;
endmodule

package Foo;
    parameter int x = 4;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    auto& cv = compilation.getRoot().topInstances[0]->body.memberAt<ParameterSymbol>(0).getValue();
    CHECK(cv.integer() == 4);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Name conflict bug") {
    auto tree = SyntaxTree::fromText(R"(
module m(logic stuff);
    logic foo;
    logic[$bits(stuff)-1:0] foo;
endmodule

module n;
    m m1(.stuff(1));
endmodule
)");

    // This just tests that we don't crash.
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
}

TEST_CASE("Loop generate errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    if (1) begin : blah
        int foo;
    end

    genvar i, j;
    localparam int l = 0;
    struct { logic l; } us;
    logic arr[2];

    for (i = i; i + 1 != 0; i + 1) begin end            // iter expr doesn't change genvar
    for (i = 0; i != 0; --i) begin end                  // not an error
    for (i = 0; i != 0; i++) begin end                  // not an error
    for ( = 0; i != 0; i++) begin end                   // missing genvar
    for (i = 0; i != 0; j++) begin end                  // different name in init and incr
    for (k = 0; k != 0; k++) begin end                  // missing genvar
    for (l = 0; l != 0; l++) begin end                  // l is not a genvar
    for (i = 0; i < blah.foo; i++) begin end            // non-constant stop expr
    for (i = 0; i != 0; i += blah.foo) begin end        // non-constant iter expr
    for (i = 0; us; i++) begin end                      // stop expr is not boolean
    for (i = 'x; i != 0; i++) begin end                 // unknown in init
    for (i = 0; i < 10; i += 'x) begin end              // unknown in iter
    for (i = 0; i < 10; i += 0) begin end               // repeated val
    for (i = 0; i < 10; i += integer'(arr[i+4])) name: begin end  // bad iter expr

    for (i = 0; i != 0; --i) foo: begin : baz end       // name and label

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    auto it = diags.begin();
    CHECK((it++)->code == diag::NotAValue);
    CHECK((it++)->code == diag::InvalidGenvarIterExpression);
    CHECK((it++)->code == diag::ExpectedIdentifier);
    CHECK((it++)->code == diag::ExpectedGenvarIterVar);
    CHECK((it++)->code == diag::UndeclaredIdentifier);
    CHECK((it++)->code == diag::NotAGenvar);
    CHECK((it++)->code == diag::ConstEvalHierarchicalName);
    CHECK((it++)->code == diag::ConstEvalHierarchicalName);
    CHECK((it++)->code == diag::NotBooleanConvertible);
    CHECK((it++)->code == diag::GenvarUnknownBits);
    CHECK((it++)->code == diag::GenvarUnknownBits);
    CHECK((it++)->code == diag::GenvarDuplicate);
    CHECK((it++)->code == diag::ConstEvalNonConstVariable);
    CHECK((it++)->code == diag::LabelAndName);
    CHECK(it == diags.end());
}

TEST_CASE("Case generate corner cases") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    int i;
    case (i) endcase
    case (j) 0: begin end endcase

    case (1)
        1: begin end
        1: begin end
    endcase

    case (1)
        0: begin end
    endcase

    case (1)
        default: begin end
        default: begin end
    endcase

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    auto it = diags.begin();
    CHECK((it++)->code == diag::CaseGenerateEmpty);
    CHECK((it++)->code == diag::ConstEvalNonConstVariable);
    CHECK((it++)->code == diag::UndeclaredIdentifier);
    CHECK((it++)->code == diag::CaseGenerateDup);
    CHECK((it++)->code == diag::CaseGenerateNoBlock);
    CHECK((it++)->code == diag::MultipleGenerateDefaultCases);
    CHECK(it == diags.end());
}

TEST_CASE("Case generate item lint warnings") {
    auto tree = SyntaxTree::fromText(R"(
typedef enum logic [1:0] {A, B, C} e_t;
module m #(parameter e_t P = A, parameter logic [3:0] Q = 2, parameter type T = int);
    case (Q)
        4'd1, 4'd1: begin : g1 end
        4'd2: begin : g2 end
        4'd2: begin : g3 end
        4'd3, 4'd3: begin : g4 end
        4'b1x00: begin : g5 end
        5'd17: begin : g6 end
        default: begin : g7 end
    endcase

    case (P)
        A: begin : h1 end
    endcase

    case (P)
        A: begin : i1 end
        default: begin : i2 end
    endcase

    case (P)
        A, B, C: begin : j1 end
    endcase

    case (type(T))
        type(int): begin : k1 end
        type(real): begin : k2 end
    endcase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    auto it = diags.begin();
    CHECK((it++)->code == diag::CaseDup);
    CHECK((it++)->code == diag::CaseGenerateDup);
    CHECK((it++)->code == diag::CaseDup);
    CHECK((it++)->code == diag::CaseItemUnknown);
    CHECK((it++)->code == diag::CaseOutsideRange);
    CHECK((it++)->code == diag::CaseEnum);
    CHECK((it++)->code == diag::CaseEnumExplicit);
    CHECK(it == diags.end());
}

TEST_CASE("Case generate type reference diagnostics") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter type T = int);
    case (type(T)) type(int): begin : a end type(int): begin : b end endcase
    case (type(T)) type(real): begin : c end endcase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK("\n" + report(diags) == R"(
source:3:45: warning: more than one case generate block matches the type 'T' (aka 'int') [-Wcase-gen-dup]
    case (type(T)) type(int): begin : a end type(int): begin : b end endcase
                                            ^~~~~~~~~
source:3:20: note: previous match here
    case (type(T)) type(int): begin : a end type(int): begin : b end endcase
                   ^~~~~~~~~
source:4:11: warning: no case generate expression matches the type 'T' (aka 'int') [-Wcase-gen-none]
    case (type(T)) type(real): begin : c end endcase
          ^~~~~~~
)");
}

TEST_CASE("Case generate type reference to undeclared type") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    case (type(undeclared_t))
        type(int): begin : a end
    endcase
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Conditional generate same name") {
    auto tree = SyntaxTree::fromText(R"(
module m;

    localparam p = 2, q = 1;

    if (p == 1)
        if (q == 0) begin : u1 localparam int foo = 1; end
        else if (q == 2) begin : u1 localparam int foo = 2; end
        else ;
    else if (p == 2)
        case (q)
            0, 1, 2: begin : u1 localparam int foo = 3; end
            default: begin : u1 localparam int foo = 4; end
        endcase

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& foo = compilation.getRoot().lookupName<ParameterSymbol>("m.u1.foo");
    CHECK(foo.getValue().integer() == 3);
}

TEST_CASE("Cross-CU definition lookup") {
    auto tree1 = SyntaxTree::fromText(R"(
module m #(parameter int count = 0);

    Iface ifaces[count] ();
    Blah blah(.ifaces(ifaces));

endmodule

module Blah(Iface ifaces[3]);
endmodule
)");
    auto tree2 = SyntaxTree::fromText(R"(
interface Iface;
endinterface
)");
    auto tree3 = SyntaxTree::fromText(R"(
module top;
    m #(3) inst ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree1);
    compilation.addSyntaxTree(tree2);
    compilation.addSyntaxTree(tree3);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Cross-CU package import") {
    auto tree1 = SyntaxTree::fromText(R"(
module m import pkg::*; #(parameter foo_t count = 0);
endmodule
)");
    auto tree2 = SyntaxTree::fromText(R"(
package pkg;
    typedef int foo_t;
endpackage
)");
    auto tree3 = SyntaxTree::fromText(R"(
module top;
    m #(3) inst ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree1);
    compilation.addSyntaxTree(tree2);
    compilation.addSyntaxTree(tree3);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Module/instance paths in errors") {
    auto tree = SyntaxTree::fromText(R"(
module foo;
    if (1) begin : gen
        bar b();
    end
endmodule

module bar;
    baz #(1) z1();
    baz #(2) z2();
    baz #(3) z3();
endmodule

module baz #(parameter int i)();
    if (i == 1 || i == 3) begin : blk
        always asdf = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diagnostics = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diagnostics);
    CHECK(result == R"(
  in 2 instances, e.g. foo.gen.b.z3
source:16:16: error: use of undeclared identifier 'asdf'
        always asdf = 1;
               ^~~~
)");
}

TEST_CASE("Instance paths in errors for instances in the same statement") {
    auto tree = SyntaxTree::fromText(R"(
module leaf;
    parameter p = 0;
    localparam string s = p;
endmodule

module top;
    leaf a (), b ();
    defparam a.p = "abc";

    leaf c [2] ();
    defparam c[0].p = "abc";
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diagnostics = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diagnostics);
    CHECK(result == R"(
  in 2 instances, e.g. top.b
source:4:25: error: no implicit conversion from 'logic signed[31:0]' to 'string'; explicit conversion exists, are you missing a cast?
    localparam string s = p;
                        ^ ~
)");
}

TEST_CASE("Instance paths in errors with cached instance bodies") {
    auto tree = SyntaxTree::fromText(R"(
module leaf #(parameter p = 0);
    localparam string s = p;
endmodule

module top;
    leaf a ();
    leaf b ();
    leaf #("abc") c ();
    leaf d ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diagnostics = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diagnostics);
    CHECK(result == R"(
  in 3 instances, e.g. top.a
source:3:25: error: no implicit conversion from 'logic signed[31:0]' to 'string'; explicit conversion exists, are you missing a cast?
    localparam string s = p;
                        ^ ~
)");

    auto tree2 = SyntaxTree::fromText(R"(
module leaf #(parameter p = 0);
    localparam string s = p;
endmodule

module top;
    leaf a ();
    leaf b ();
endmodule
)");

    Compilation compilation2;
    compilation2.addSyntaxTree(tree2);

    auto& diagnostics2 = compilation2.getAllDiagnostics();
    std::string result2 = "\n" + report(diagnostics2);
    CHECK(result2 == R"(
source:3:25: error: no implicit conversion from 'logic signed[31:0]' to 'string'; explicit conversion exists, are you missing a cast?
    localparam string s = p;
                        ^ ~
)");
}

TEST_CASE("Recursive modules -- if generate") {
    auto tree = SyntaxTree::fromText(R"(
module bar #(parameter int c) ();
    if (c == 99) bar #(99) b();
endmodule

module foo #(parameter int count = 2) ();
    if (count == 2) begin end
    else begin
        bar #(99) asdf();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Recursive modules -- invalid") {
    auto tree = SyntaxTree::fromText(R"(
module bar;
    foo f();
endmodule

module foo #(parameter int count = 2) ();
    foo #(count + 1) f();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MaxInstanceDepthExceeded);
}

TEST_CASE("Generate loops -- too many iterations") {
    auto tree = SyntaxTree::fromText(R"(
module bar;
    for (genvar i = 0; i < 1024; i++) begin : blk1
        for (genvar j = 0; j < 1024; j++) begin : blk2
        end
    end
endmodule
)");

    // Reduce this a bit just to make the tests faster.
    CompilationOptions co;
    co.maxGenerateSteps = 1024;

    Bag options;
    options.set(co);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::MaxGenerateStepsExceeded);
}

TEST_CASE("Single-unit multi-file") {
    SourceManager& sourceManager = SyntaxTree::getDefaultSourceManager();
    std::array<SourceBuffer, 2> buffers;
    buffers[0] = sourceManager.assignText("", R"(
localparam int foo = 2;

module m;
endmodule
)");

    buffers[1] = sourceManager.assignText("", R"(
module n;
    int i = foo;
endmodule
)");

    auto tree = SyntaxTree::fromBuffers(buffers, sourceManager);

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    const RootSymbol& root = compilation.getRoot();
    REQUIRE(root.topInstances.size() == 2);
}

TEST_CASE("Generate block external names") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    parameter genblk2 = 0;
    genvar i;

    // The following generate block is implicitly named genblk1
    if (genblk2) logic a; // top.genblk1.a
    else logic b; // top.genblk1.b

    // The following generate block is implicitly named genblk02
    // as genblk2 is already a declared identifier
    if (genblk2) logic a; // top.genblk02.a
    else logic b; // top.genblk02.b

    // The following generate block would have been named genblk3
    // but is explicitly named g1
    for (i = 0; i < 1; i = i + 1) begin : g1 // block name
        // The following generate block is implicitly named genblk1
        // as the first nested scope inside g1
        if (1) logic a; // top.g1[0].genblk1.a
    end

    // The following generate block is implicitly named genblk4 since
    // it belongs to the fourth generate construct in scope "top".
    // The previous generate block would have been
    // named genblk3 if it had not been explicitly named g1
    for (i = 0; i < 1; i = i + 1)
        // The following generate block is implicitly named genblk1
        // as the first nested generate block in genblk4
        if (1) logic a; // top.genblk4[0].genblk1.a

    // The following generate block is implicitly named genblk5
    if (1) logic a; // top.genblk5.a
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    auto range = top.membersOfType<GenerateBlockSymbol>();
    auto it = range.begin();
    CHECK((it++)->getExternalName() == "genblk1");
    CHECK((it++)->getExternalName() == "genblk1");
    CHECK((it++)->getExternalName() == "genblk02");
    CHECK((it++)->getExternalName() == "genblk02");
    CHECK((it++)->getExternalName() == "genblk5");

    auto& g1 = top.find<GenerateBlockArraySymbol>("g1");
    CHECK(g1.getExternalName() == "g1");
}

TEST_CASE("Generate block external names collide with imports and forward typedefs") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int genblk1;
endpackage

module top;
    import p::genblk1;
    typedef genblk2;

    if (1) logic a;
    if (1) logic b;

    typedef int genblk2;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    auto range = top.membersOfType<GenerateBlockSymbol>();
    auto it = range.begin();
    CHECK((it++)->getExternalName() == "genblk01");
    CHECK((it++)->getExternalName() == "genblk02");
}

TEST_CASE("Wildcard imports of names matching unnamed generate blocks") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    int genblk1 = 7;
endpackage

module top;
    import p::*;
    if (1) begin
        logic a;
    end
    int v;
    initial v = genblk1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    auto& block = *top.membersOfType<GenerateBlockSymbol>().begin();
    CHECK(block.getExternalName() == "genblk1");

    auto& init = *top.membersOfType<ProceduralBlockSymbol>().begin();
    auto& assign = init.getBody().as<ExpressionStatement>().expr.as<AssignmentExpression>();
    CHECK(assign.right().as<NamedValueExpression>().symbol.getParentScope()->asSymbol().name ==
          "p");
}

TEST_CASE("Error checking in uninstantiated modules") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    int i;
    modport m (input i);
endinterface

module bar #(parameter int foo);
    wire l;
    localparam int bar = foo;
    int j = int'(bar[foo]);
    if (j != 10) begin : blk
        int k = j[3.4];
    end
    int k = {};

    UnknownMod #(3, 4) m(j + 1, l, {});

    I qux1();
    I qux2[3] ();
    OtherUnknown #(.a(2)) o(qux1.m, qux2);
endmodule

module top;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ConstEvalNonConstVariable);
    CHECK(diags[1].code == diag::EmptyConcatNotAllowed);
}

TEST_CASE("Manually specify top modules") {
    auto tree = SyntaxTree::fromText(R"(
module nottop;
endmodule

module invalid #(parameter int i);
endmodule

module top;
endmodule
)");

    CompilationOptions options;
    options.topModules.emplace("invalid"sv);
    options.topModules.emplace("unknown"sv);
    options.topModules.emplace("top"sv);

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InvalidTopModule);
    CHECK(diags[1].code == diag::InvalidTopModule);

    auto unusedDefs = compilation.getUnreferencedDefinitions();
    REQUIRE(unusedDefs.size() == 2);
    CHECK(unusedDefs[0]->name == "invalid");
    CHECK(unusedDefs[1]->name == "nottop");
}

TEST_CASE("Allow invalid top module parameters") {
    auto text = R"(
module top #(parameter int p, parameter type t);
endmodule
)";

    // Without the flag the explicitly requested top is rejected for having
    // non-defaulted parameters.
    {
        CompilationOptions options;
        options.topModules.emplace("top"sv);

        Compilation compilation(options);
        compilation.addSyntaxTree(SyntaxTree::fromText(text));

        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == diag::InvalidTopModule);
    }

    // With the flag it elaborates anyway; the missing parameters get error types
    // rather than producing errors.
    {
        CompilationOptions options;
        options.flags |= CompilationFlags::AllowInvalidTop;
        options.topModules.emplace("top"sv);

        Compilation compilation(options);
        compilation.addSyntaxTree(SyntaxTree::fromText(text));
        NO_COMPILATION_ERRORS;

        auto& top = *compilation.getRoot().topInstances[0];
        CHECK(top.body.find<ParameterSymbol>("p").getValue().bad());
        CHECK(top.body.find<TypeParameterSymbol>("t").targetType.getType().isError());
    }
}

TEST_CASE("No top warning") {
    auto tree = SyntaxTree::fromText(R"(
)");

    CompilationOptions options;
    options.flags = CompilationFlags::None;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NoTopModules);
}

TEST_CASE("Upward name by definition name -- design tree") {
    auto tree = SyntaxTree::fromText(R"(
module B();
    parameter w = 10;
    C c1();
endmodule

module C();
    int i = B.w;
endmodule

module top();
    B #(7) b1();
    B #(11) b2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Invalid instance parents") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule

module n;
    I i();
endmodule

primitive foo(output a, input b);
    table 0 : 0;
    endtable
endprimitive

interface I;
    wire a, b;
    if (1) begin : blk
        m m1();
    end
    foo (a, b);
endinterface
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InvalidInstanceForParent);
    CHECK(diags[1].code == diag::InvalidPrimInstanceForParent);
}

TEST_CASE("Regression test for assigning lookup indices to generate blocks") {
    auto tree = SyntaxTree::fromText(R"(
interface I; endinterface
module n (I i); endmodule

module m;
    for (genvar i = 0; i < 5; i++) begin : loop
        I iface();
        if (i == 0) begin : a
            n n1(iface);
        end
        else if (i == 1) begin : b
            n n2(iface);
        end
        else if (i == 2) begin : c
            n n3(iface);
        end
        else if (i == 3) begin : d
            n n4(iface);
        end
        else begin : e
            n n5(iface);
        end
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package with net assign regress GH #415") {
    auto tree = SyntaxTree::fromText(R"(
package p2;
wire varwidth = FIVE;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Assertion expressions in hierarchical instance") {
    auto tree = SyntaxTree::fromText(R"(
interface I; endinterface

module m(I i, input int j);
endmodule

module n;
    wire a, b;
    m m1(a |-> b, a [*3]);
    m m2(a throughout b, 4);
    m m3(a [*3], 4);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::InvalidArgumentExpr);
    CHECK(diags[1].code == diag::InvalidArgumentExpr);
    CHECK(diags[2].code == diag::InvalidArgumentExpr);
    CHECK(diags[3].code == diag::InvalidArgumentExpr);
}

TEST_CASE("Upward name regression GH #461") {
    auto tree = SyntaxTree::fromText(R"(
module Top();
    dut_0 inst_0();
    dut_1 inst_1();
endmodule

module dut_0();
    dut inst_dut();
    dummy_1 inst_dummy();
endmodule

module dut_1();
    dut inst_dut();
    dummy_2 inst_dummy();
endmodule

module dummy_1();
    reg[1:0] data;
endmodule

module dummy_2();
    reg[7:0] data;
endmodule

module dut();
    sub inst();
endmodule

module sub();
    reg[1:0] data;
    initial begin
        data = inst_dummy.data;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::WidthTruncate);
}

TEST_CASE("Hierarchical names in constexpr option") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    n #(4) n1();
    o o1();
endmodule

module n #(int i);
endmodule

module o;
    p p1();
endmodule

module p;
    parameter int foo = n1.i;
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowHierarchicalConst;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& foo = compilation.getRoot().lookupName<ParameterSymbol>("m.o1.p1.foo");
    CHECK(foo.getValue().integer() == 4);
}

TEST_CASE("Hierarchical names in constexpr errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    n #(o1.p1.foo) n1();
    o o1();
endmodule

module n #(int i);
endmodule

module o;
    p p1();
endmodule

module p;
    parameter int foo = n1.i;
    specparam bar = baz();

    function baz;
        return p.bar;
    endfunction

    /*localparam enum { A = 1, B = func2(), C } asdf = C;
    localparam asdf2 = B;

    function int func2;
        return B;
    endfunction*/
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowHierarchicalConst;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ConstEvalParamCycle);
    CHECK(diags[1].code == diag::ConstEvalParamCycle);
}

TEST_CASE("Hierarchical in const missing error regress") {
    auto tree = SyntaxTree::fromText(R"(
module top;
  parameter WIDTH = dut.WIDTH;

  test dut();
endmodule

module test;
  parameter WIDTH = 8;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ConstEvalHierarchicalName);
}

TEST_CASE("Nested modules") {
    auto tree = SyntaxTree::fromText(R"(
module ff2;
endmodule

module ff3 #(parameter int foo);
endmodule

module top(input d, ck, pr, clr, output q, nq);
    wire q1, nq1, nq2;
    module ff1;
        nand g1b (nq1, d, clr, q1);
        nand g1a (q1, ck, nq2, nq1);
    endmodule
    ff1 i1();

    module ff2;
        wire q2;
        nand g2b (nq2, ck, clr, q2);
        nand g2a (q2, nq1, pr, nq2);
    endmodule

    module ff3;
        int b;
        nand g3a (q, nq2, clr, nq);
        nand g3b (nq, q1, pr, q);
    endmodule
    ff3 i3();

    wire i = ff2.q2;
    wire signed [31:0] j = i3.b;

    module ff1; endmodule
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateDefinition);

    auto& top = compilation.getRoot().lookupName<InstanceSymbol>("top").body;
    auto instances = top.membersOfType<InstanceSymbol>();
    REQUIRE(std::ranges::equal(instances, std::array{"i1", "i3", "ff2"}, {}, &Symbol::name));
}

TEST_CASE("Instance array size limits") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule

module n;
    m m1[999999999] ();
    and a1[999999999] ();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MaxInstanceArrayExceeded);
    CHECK(diags[1].code == diag::MaxInstanceArrayExceeded);
}

TEST_CASE("defparam fork bomb mitigation") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    defparam;

    module top;
        if (1) begin : blk
            top t1();
            top t2();
        end
    endmodule
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ExpectedVariableAssignment);
    CHECK(diags[1].code == diag::InfinitelyRecursiveHierarchy);
}

TEST_CASE("Top level program") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule

program p(input i);
endprogram
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    REQUIRE(compilation.getRoot().topInstances.size() == 2);
    CHECK(compilation.getRoot().topInstances[1]->name == "p");
}

TEST_CASE("Accessing program objects from modules is disallowed") {
    auto tree = SyntaxTree::fromText(R"(
program p(input i);
    wire j = i;
endprogram

module m;
    wire k = p.j;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::IllegalReferenceToProgramItem);
}

TEST_CASE("Program items cannot be referenced from modules, except by defparams") {
    auto tree = SyntaxTree::fromText(R"(
program worker #(parameter int LIMIT = 2) ();
    localparam int L = LIMIT * 2;
    int v;
    wire w;
    if (1) begin : blk
        logic q;
        localparam int K = 3;
    end
    function int f; return 5; endfunction
    task t; endtask
    initial $display("%0d", LIMIT);
endprogram

program reader;
    int r = top.w.LIMIT + top.w.f();
endprogram

module top;
    worker w();
    reader r();
    defparam w.LIMIT = 7;
    int x = w.LIMIT;
    int y = w.L;
    int z = w.blk.K;
    wire signed [31:0] a = w.v;
    wire b = w.w;
    wire c = w.blk.q;
    initial begin
        $display("%0d", w.f());
        w.t();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 8);
    for (auto& diag : diags)
        CHECK(diag.code == diag::IllegalReferenceToProgramItem);

    auto& w = compilation.getRoot().lookupName<InstanceSymbol>("top.w").body;
    CHECK(w.find<ParameterSymbol>("LIMIT").getValue().integer() == 7);
    CHECK(w.find<ParameterSymbol>("L").getValue().integer() == 14);
}

TEST_CASE("Anonymous programs") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    program;
        int i;
        function int foo; return 0; endfunction
        function int bar; return 0; endfunction
    endprogram

    real foo;
endpackage

program;
    class C;
        extern function new(int r);
    endclass

    function C::new(int r);
        q.foo = p::bar();
    endfunction
endprogram

program q;
    int foo;
    C c = new(3);
endprogram

module m;
    if (1) begin : blk
        C c = new(3);
        int j = p::bar();
    end

    import p::*;
    int j = bar();
endmodule

module n;
    import p::bar;
    int j = bar();

    $unit::C c = new(3);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::NotAllowedInAnonymousProgram);
    CHECK(diags[1].code == diag::Redefinition);
    CHECK(diags[2].code == diag::AnonProgramHierarchicalRef);
    CHECK(diags[3].code == diag::IllegalReferenceToProgramItem);
    CHECK(diags[4].code == diag::IllegalReferenceToProgramItem);
    CHECK(diags[5].code == diag::IllegalReferenceToProgramItem);
    CHECK(diags[6].code == diag::IllegalReferenceToProgramItem);
    CHECK(diags[7].code == diag::IllegalReferenceToProgramItem);
}

TEST_CASE("Anonymous programs cannot hierarchically reference other programs") {
    auto tree = SyntaxTree::fromText(R"(
program;
    function int f; return top.pi.v; endfunction
    task t2; top.pi.t(); endtask
    function int g; return top.pi.LIMIT; endfunction
    function int h; return 1; endfunction
endprogram

program p #(parameter int LIMIT = 2);
    int v;
    task t; endtask
    initial $display(top.pi2.v);
endprogram

module top;
    p pi();
    p pi2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 3);
    CHECK(diags[0].code == diag::AnonProgramHierarchicalRef);
    CHECK(diags[1].code == diag::AnonProgramHierarchicalRef);
    CHECK(diags[2].code == diag::AnonProgramHierarchicalRef);
}

TEST_CASE("Untaken generate block instantiation") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int i);
    $static_assert(i < 10);
endmodule

module p #(parameter int i)(input logic foo []);
    q q1(foo);
endmodule

module q(logic foo []);
endmodule

module n;
    if (1) begin
        m #(4) m1();
    end
    else begin
        m #(20) m1();
    end
endmodule

module unused #(parameter int baz);
    $static_assert(baz < 10);
    $info("%d", baz);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Check uninstantiated reports bindable errors") {
    auto text = R"(
module child(input logic a);
endmodule

module top;
    if (0) begin
        child child(.missing(1'b1));
        missing missing();
        string s;
        initial s.foobar();
    end
endmodule
)";

    auto hasCode = [](auto& diags, DiagCode code) {
        return std::ranges::any_of(diags, [&](auto& diag) { return diag.code == code; });
    };

    // By default the contents of an untaken generate branch are not elaborated, so
    // none of these problems are reported.
    {
        Compilation compilation;
        compilation.addSyntaxTree(SyntaxTree::fromText(text));
        NO_COMPILATION_ERRORS;
    }

    // With the flag the branch is elaborated and structural / lookup errors surface.
    {
        CompilationOptions options;
        options.flags |= CompilationFlags::ElaborateUninstantiated;

        Compilation compilation(options);
        compilation.addSyntaxTree(SyntaxTree::fromText(text));

        auto& diags = compilation.getAllDiagnostics();
        CHECK(hasCode(diags, diag::PortDoesNotExist));
        CHECK(hasCode(diags, diag::UnknownModule));
        CHECK(hasCode(diags, diag::UnknownSystemMethod));
    }
}

TEST_CASE("Check uninstantiated still suppresses dead-code-only diagnostics") {
    // Diagnostics that would be false positives in never-taken code (e.g. an out
    // of bounds index that is only reachable in the untaken branch) stay
    // suppressed even when ElaborateUninstantiated is enabled.
    auto text = R"(
module top;
    logic [3:0] arr;
    if (0) begin
        wire w = arr[7];
    end
endmodule
)";

    auto hasCode = [](auto& diags, DiagCode code) {
        return std::ranges::any_of(diags, [&](auto& diag) { return diag.code == code; });
    };

    {
        CompilationOptions options;
        options.flags |= CompilationFlags::ElaborateUninstantiated;

        Compilation compilation(options);
        compilation.addSyntaxTree(SyntaxTree::fromText(text));

        auto& diags = compilation.getAllDiagnostics();
        CHECK_FALSE(hasCode(diags, diag::IndexOOB));
    }
}

TEST_CASE("Bind directives") {
    auto tree = SyntaxTree::fromText(R"(
module baz(input q);
endmodule

module foo #(parameter int bar) (input a);
    logic b;
endmodule

module n #(parameter int f);
    wire b;
    logic thing;
endmodule

module m;
    localparam int j = 42;
    n #(j + 5) n1();

    initial m.n1.foo2.b <= 1;

    bind m.n1 foo #(f * 2) foo1(thing), foo2(thing);

    bind n baz bz(.q(b));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Bind directive errors") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule

module n;
endmodule

interface I;
endinterface

primitive prim(output a, input b);
    table 0 : 0;
    endtable
endprimitive

module top;
    if (1) begin: asdf
    end

    m m1();
    n n1();
    I i1();

    bind top.asdf m m1();
    bind m: top.asdf, top.m1 n n1();
    bind n: top.m1 n n1();
    bind q: top.m1 n n2();
    bind foobar n n3();
    bind n1 prim p(a, b);
    bind i1 n n1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter({diag::ImplicitNet});
    REQUIRE(diags.size() == 8);
    CHECK(diags[0].code == diag::InvalidBindTarget);
    CHECK(diags[1].code == diag::InvalidBindTarget);
    CHECK(diags[2].code == diag::WrongBindTargetDef);
    CHECK(diags[3].code == diag::Redefinition);
    CHECK(diags[4].code == diag::UnknownModule);
    CHECK(diags[5].code == diag::UnknownModule);
    CHECK(diags[6].code == diag::BindTargetPrimitive);
    CHECK(diags[7].code == diag::InvalidInstanceForParent);
}

TEST_CASE("Bind targets must be modules or interfaces; programs cannot be bound into interfaces") {
    auto tree = SyntaxTree::fromText(R"(
program p(input logic a); endprogram
program pg; endprogram
checker ck(logic a); endchecker
interface tif; logic a = 0; endinterface
interface other; endinterface

module top;
    tif t1();
    pg pi();
endmodule

bind tif p bp1(a);
bind top.t1 p bp2(a);
bind tif: top.t1 p bp3(a);
bind pg ck c1(1'b0);

bind tif ck bc(a);
bind tif other o();
bind top p bp4(1'b0);
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::BindIntoInterface);
    CHECK(diags[1].code == diag::BindIntoInterface);
    CHECK(diags[2].code == diag::BindIntoInterface);
    CHECK(diags[3].code == diag::InvalidBindTarget);
}

TEST_CASE("Bind underneath another bind") {
    auto tree = SyntaxTree::fromText(R"(
module m;
endmodule

module n;
    m m1();
endmodule

module o;
endmodule

module top;
    bind top n n1();
    bind top.n1.m1 o o1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BindUnderBind);
}

TEST_CASE("More bind examples") {
    auto tree = SyntaxTree::fromText(R"(
module Top();
    Child child1();
    Child child2();
    bind Child Sub #(1)instFoo();
endmodule

module Child();
endmodule

module Sub();
    parameter P = 0;
endmodule

module Top2();
    Child child1();
    Child child2();
    bind Top2.child1 Sub #(1)inst();
    bind Top2.child2 Sub #(2)inst();
endmodule

module unit;
endmodule

module dut;
    for (genvar i = 0; i < 16; i++) begin: units
        unit unit();
    end
endmodule

interface tb;
    wire w;
endinterface

module top;
    dut dut();
    for (genvar i = 0; i < 16; i++) begin
        bind dut.units[i].unit tb tb();
    end

    assign dut.units[2].unit.tb.w = 1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Binds with qualified type params") {
    std::string text = R"(
package P;
    typedef bit [3:0] word_t;
endpackage

class C;
    typedef P::word_t word_t;
endclass

module Probe #(parameter type T = bit)(input T a);
endmodule

module Dut(input P::word_t a);
endmodule

module top(input P::word_t a);
    Dut dut(.a(a));
endmodule
)";

    SECTION("Package-qualified type") {
        text += "bind Dut Probe #(.T(P::word_t)) dut_probe(.a(a));";
    }

    SECTION("Package-qualified type with an unrelated unqualified type") {
        text += R"(
typedef int word_t;
bind Dut Probe #(.T(P::word_t)) dut_probe(.a(a));
)";
    }

    SECTION("Class-qualified type") {
        text += R"(
typedef int word_t;
bind top.dut Probe #(C::word_t) dut_probe(.a(a));
)";
    }

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(text));
    NO_COMPILATION_ERRORS;

    auto type = compilation.getRoot().lookupName("top.dut.dut_probe.T");
    REQUIRE(type);
    CHECK(type->as<Type>().getBitWidth() == 4);
}

TEST_CASE("Binds with type reference params") {
    auto tree = SyntaxTree::fromText(R"(
module Probe #(parameter type T = bit)(input T a);
endmodule

module Dut #(parameter type T = bit[3:0])(input T a);
endmodule

module top(input bit[3:0] a);
    Dut #(.T(bit[3:0])) dut(.a(a));
    Dut #(.T(bit[7:0])) wide_dut(.a(8'b0));
endmodule

bind Dut Probe #(.T(type(a))) dut_probe(.a(a));
bind top.dut Probe #(type(a)) instance_probe(.a(a));
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    for (auto name : {"top.dut.dut_probe.T", "top.dut.instance_probe.T"}) {
        auto type = root.lookupName(name);
        REQUIRE(type);
        CHECK(type->as<Type>().getBitWidth() == 4);
    }

    auto wideType = root.lookupName("top.wide_dut.dut_probe.T");
    REQUIRE(wideType);
    CHECK(wideType->as<Type>().getBitWidth() == 8);
}

TEST_CASE("Binds check explicit type names in overrides") {
    std::string sourceDeclarations = "typedef int local_t;";
    std::string targetDeclarations = "typedef bit [3:0] local_t;";
    std::string overrideType = "type(local_t)";
    std::optional<DiagCode> expectedDiag;

    SECTION("Type name is missing in the source scope") {
        sourceDeclarations.clear();
        expectedDiag = diag::BindTypeParamNotFound;
    }

    SECTION("Type name differs between source and target scopes") {
        expectedDiag = diag::BindTypeParamMismatch;
    }

    SECTION("Type name matches in both scopes") {
        sourceDeclarations = "typedef P::local_t local_t;";
        targetDeclarations = "typedef P::local_t local_t;";
    }

    SECTION("Qualified type name") {
        overrideType = "type(P::local_t)";
    }

    SECTION("A value name does not refer to the type of the same name in the source scope") {
        targetDeclarations = "bit [3:0] local_t;";
    }

    SECTION("Nested type reference") {
        sourceDeclarations.clear();
        overrideType = "type(type(local_t))";
        expectedDiag = diag::BindTypeParamNotFound;
    }

    SECTION("Cast type inside a type reference") {
        sourceDeclarations.clear();
        overrideType = "type(local_t'(a))";
        expectedDiag = diag::BindTypeParamNotFound;
    }

    SECTION("Named type with packed dimensions") {
        sourceDeclarations.clear();
        overrideType = "local_t[1:0]";
        expectedDiag = diag::BindTypeParamNotFound;
    }

    SECTION("Named member type inside a struct") {
        sourceDeclarations.clear();
        overrideType = "struct packed { local_t value; }";
        expectedDiag = diag::BindTypeParamNotFound;
    }

    SECTION("Named member type inside an unpacked struct") {
        sourceDeclarations.clear();
        overrideType = "struct { local_t value; }";
        expectedDiag = diag::BindTypeParamNotFound;
    }

    SECTION("An enum value shadows an outer type name") {
        sourceDeclarations.clear();
        overrideType = "struct packed { enum int { local_t = 1 } field; type(local_t) value; }";
    }

    auto text = fmt::format(R"(
package P;
    typedef bit [3:0] local_t;
endpackage

module Probe #(parameter type T = bit);
endmodule

module Dut(input bit [3:0] a);
    {}
endmodule

module top(input bit [3:0] a);
    {}
    Dut dut(.a(a));
    bind dut Probe #(.T({})) dut_probe();
endmodule
)",
                            targetDeclarations, sourceDeclarations, overrideType);

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(text));
    if (expectedDiag) {
        auto& diags = compilation.getAllDiagnostics();
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == *expectedDiag);
    }
    else {
        NO_COMPILATION_ERRORS;
    }
}

TEST_CASE("Binds check cloned generic class type arguments") {
    std::string sourceDeclaration = "typedef bit [3:0] local_t;";
    size_t expectedDiags = 0;

    SECTION("Matching type argument") {
    }

    SECTION("Type argument differs between source and target scopes") {
        sourceDeclaration = "typedef int local_t;";
        expectedDiags = 1;
    }

    auto text = fmt::format(R"(
class C #(parameter type U = int);
endclass

module Probe #(parameter type T = bit);
endmodule

module Dut;
    typedef bit [3:0] local_t;
endmodule

module top;
    {}
    Dut dut();
    bind dut Probe #(.T(C#(local_t))) dut_probe();
endmodule
)",
                            sourceDeclaration);

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(text));
    auto& diags = compilation.getAllDiagnostics();
    INFO(report(diags));
    REQUIRE(diags.size() == expectedDiags);
    for (auto& diag : diags)
        CHECK(diag.code == diag::BindTypeParamMismatch);
}

TEST_CASE("Binds exclude type references from generic class defaults") {
    auto tree = SyntaxTree::fromText(R"(
package P;
    typedef bit [3:0] hidden_t;
    class C #(parameter type U = hidden_t);
    endclass
endpackage

module Probe #(parameter type T = bit);
endmodule

module Dut;
endmodule

module top;
    Dut dut();
    bind dut Probe #(.T(P::C#())) dut_probe();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Resolve the override before full elaboration visits the generic class.
    auto type = compilation.getRoot().lookupName("top.dut.dut_probe.T");
    REQUIRE(type);
    CHECK(type->as<Type>().isClass());
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Bind type references are collected through every resolution entry point") {
    auto tree = SyntaxTree::fromText(R"(
module Probe #(parameter type T = bit);
endmodule

module Dut;
    typedef bit [3:0] local_t;
endmodule

module top;
    Dut dut();
    bind dut Probe #(.T(local_t)) dut_probe();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto symbol = compilation.getRoot().lookupName("top.dut.dut_probe");
    REQUIRE(symbol);
    auto& instance = symbol->as<InstanceSymbol>();
    auto& targetType = instance.body.find<TypeParameterSymbol>("T").targetType;
    ASTContext context(*instance.getParentScope(), LookupLocation::before(instance),
                       ASTFlags::BindInstantiation);

    SECTION("getType") {
        targetType.getType();
    }

    SECTION("forceResolveAt") {
        targetType.forceResolveAt(context);
    }

    SECTION("resolveAt") {
        targetType.resolveAt(context);
    }

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BindTypeParamNotFound);
}

TEST_CASE("Bind type param that only resolves in the target scope") {
    auto tree = SyntaxTree::fromText(R"(
package types;
  typedef struct packed {int value;} data_t;
endpackage

module dut #(parameter type T = types::data_t)();
endmodule

module monitor #(parameter type T = logic)();
endmodule

module top;
  dut u_dut();
  bind dut monitor #(.T(T)) u_monitor();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BindTypeParamNotFound);

    auto type = compilation.getRoot().lookupName("top.u_dut.u_monitor.T");
    REQUIRE(type);
    CHECK(type->as<Type>().getBitWidth() == 32);
}

TEST_CASE("Binds with invalid qualified type params") {
    auto tree = SyntaxTree::fromText(R"(
typedef bit word_t;

class C;
    typedef int word_t;
endclass

module Probe #(parameter type T = bit);
endmodule

module Dut;
    class C;
        typedef bit word_t;
    endclass
    class D;
        typedef bit word_t;
    endclass
endmodule

module top;
    Dut dut();
endmodule

bind Dut Probe #(.T(C::word_t)) mismatch();
bind top.dut Probe #(D::word_t) missing();
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::BindTypeParamMismatch);
    CHECK(diags[1].code == diag::BindTypeParamNotFound);
}

TEST_CASE("Binds skip type name checks for defaults and invalid overrides") {
    std::string override;
    std::optional<DiagCode> expectedDiag;

    SECTION("Default type parameter") {
    }

    SECTION("Override is not a type") {
        override = "#(.T(1 + 1))";
        expectedDiag = diag::BadTypeParamExpr;
    }

    SECTION("Override type cannot be resolved") {
        override = "#(.T(missing_t))";
        expectedDiag = diag::UndeclaredIdentifier;
    }

    auto text = fmt::format(R"(
module Probe #(parameter type T = bit);
endmodule

module Dut;
endmodule

module top;
    Dut dut();
    bind dut Probe {} dut_probe();
endmodule
)",
                            override);

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(text));
    auto& diags = compilation.getAllDiagnostics();
    INFO(report(diags));
    if (expectedDiag) {
        REQUIRE(diags.size() == 1);
        CHECK(diags[0].code == *expectedDiag);
    }
    else {
        CHECK(diags.empty());
    }
}

TEST_CASE("Binds with invalid type params") {
    auto tree = SyntaxTree::fromText(R"(
typedef enum { A, B } baz;

module m;
    typedef struct { real r; } asdf;
    typedef struct { int a; } bar;
endmodule

module n #(parameter type t, parameter type u, parameter type v);
endmodule

module top;
    m m1();

    typedef struct { int a; } asdf;
    bind top.m1 n #(asdf, bar, baz) n1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK("\n" + report(diags) == R"(
source:16:21: error: bind type parameter 't' resolves to 'top.asdf' in source scope but 'm.asdf' in target scope
    bind top.m1 n #(asdf, bar, baz) n1();
                    ^~~~
source:16:27: warning: bind type parameter 'u' resolves to 'bar' which cannot be found in source scope [-Wbind-type-not-found]
    bind top.m1 n #(asdf, bar, baz) n1();
                          ^~~
)");
}

TEST_CASE("Complex binds and defparams example") {
    auto tree = SyntaxTree::fromText(R"(
module n;
endmodule

module o;
    parameter bar = 0;
    p #(bar) p1();
endmodule

module p #(parameter bar);
    if (bar == 1) begin : blk
        bind top q q1();
    end

    defparam o.bar = 1;
endmodule

module q;
    wire w;
    $info("Hello");
endmodule

module r;
    parameter p = 0;
    if (p == 1) begin : blk
        $info("World");
    end
endmodule

module top;
    parameter a = 0;
    if (a == 1) begin: foo
        n n1();
    end

    defparam top.a = 1;
    bind top.foo.n1 o o1();

    assign q1.w = 1;

    if (1) begin : blk
        r r1();
        defparam r1.p = 1;
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::InfoTask);
    CHECK(diags[1].code == diag::InfoTask);
}

TEST_CASE("Instance targeted bind reaches otherwise unreachable subtree") {
    auto tree = SyntaxTree::fromText(R"(
module leaf #(parameter int p = 0);
    if (p) begin : blk
        $info("Hello");
    end
endmodule

module bound;
    leaf l();
    defparam l.p = 1;
endmodule

module b;
endmodule

module a;
    b b1();
endmodule

module top;
    a a1();
    bind top.a1.b1 bound bound1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("Extern module missing impl errors") {
    auto tree = SyntaxTree::fromText(R"(
extern module mod1 #(parameter int i) (input real r);
extern module mod2 #(parameter int i) (input real r);
extern interface intf;

extern primitive p1 (a, b);
extern primitive p2 (a, b);

module n; endmodule

module m;
    virtual intf i;

    mod1 #(3) m1(3.14);

    bind mod2 n n1();

    p1 p(1, 2);
    p2 #3 q(1, 2);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::MissingExternModuleImpl);
    CHECK(diags[1].code == diag::MissingExternModuleImpl);
    CHECK(diags[2].code == diag::MissingExternModuleImpl);
    CHECK(diags[3].code == diag::MissingExternModuleImpl);
    CHECK(diags[4].code == diag::MissingExternModuleImpl);
}

TEST_CASE("Extern module/primitive mismatch errors") {
    auto tree = SyntaxTree::fromText(R"(
package pack; endpackage

extern module m1;
extern interface m1;

module m1();
endmodule

extern module m2 #(parameter int i = 1)(input a, interface b);
extern module m2 #(parameter int i = 2)(input a, interface b);

module automatic m2 import pack::*; #(parameter int i = 1)(input a, interface b);
endmodule

extern primitive p1(a, b);
extern primitive p1(a, b, c);

primitive p1(output a, input b);
    table 0:0; endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 5);
    CHECK(diags[0].code == diag::ExternDeclMismatchImpl);
    CHECK(diags[1].code == diag::ExternDeclMismatchPrev);
    CHECK(diags[2].code == diag::ExternDeclMismatchPrev);
    CHECK(diags[3].code == diag::ExternDeclMismatchImpl);
    CHECK(diags[4].code == diag::ExternDeclMismatchPrev);
}

TEST_CASE("Extern module/primitive redefinition errors") {
    auto tree = SyntaxTree::fromText(R"(
extern module m1;
extern primitive m1(a, b);

extern primitive p1(a, b);
extern module p1;

module p1; endmodule

primitive m1(output a, input b);
    table 0:0; endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::Redefinition);
    CHECK(diags[1].code == diag::Redefinition);
    CHECK(diags[2].code == diag::Redefinition);
    CHECK(diags[3].code == diag::Redefinition);
}

TEST_CASE("Wildcard module port list") {
    auto tree = SyntaxTree::fromText(R"(
extern module m2 #(parameter int i = 1)(input a, int b);

module m2(.*);
endmodule

extern primitive p1(a, b);

primitive p1(.*);
    output a;
    input b;
    table 0:0; endtable
endprimitive

module m;
    logic a;
    int b;
    m2 #(3) inst(a, b);
    p1 p(a, b[0]);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Wildcard port list errors") {
    auto tree = SyntaxTree::fromText(R"(
extern module q(.*);
extern primitive r(.*);

module m(.*);
endmodule

primitive p(.*);
    table 0:0; endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 4);
    CHECK(diags[0].code == diag::ExternWildcardPortList);
    CHECK(diags[1].code == diag::ExternWildcardPortList);
    CHECK(diags[2].code == diag::MissingExternWildcardPorts);
    CHECK(diags[3].code == diag::MissingExternWildcardPorts);
}

TEST_CASE("Driver in uninstantiated generate block regress") {
    auto tree = SyntaxTree::fromText(R"(
interface I;
    int q;
    function automatic void foo(int r);
        q = r;
    endfunction
endinterface

module m #(parameter int i)(I intf);
    if (i == 1) always_comb intf.foo(1);
    else always_comb intf.foo(2);
endmodule

module top;
    I intf();
    m #(1) m1(intf);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Streaming op in uninstantiated module regress") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter int i);
    wire a;
    foo f(.a({<< {a}}));
endmodule

module top; endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Compilation def / package retrieval API") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    module n;
    endmodule
endmodule

package p;
endpackage

primitive p2 (output reg a = 1'bx, input b, input c);
    table 00:0:0; endtable
endprimitive
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto defs = compilation.getDefinitions();
    REQUIRE(defs.size() == 3);
    CHECK(defs[0]->name == "m");
    CHECK(defs[1]->name == "n");
    CHECK(defs[2]->name == "p2");

    auto pkgs = compilation.getPackages();
    REQUIRE(pkgs.size() == 2);
    CHECK(pkgs[0]->name == "p");
    CHECK(pkgs[1]->name == "std");

    auto cus = compilation.getCompilationUnits();
    REQUIRE(cus.size() == 1);
    CHECK(cus[0]->members().front().name == "p");
}

TEST_CASE("Nested modules multi-driven regress") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    int foo;
    module n;
        assign foo = 1;
    endmodule
endmodule

module top;
    m m1();
    m m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Nested modules with infinite recursion regress") {
    auto tree = SyntaxTree::fromText(R"(
 interface I;
     I d;
     module n;
        g g;
     endmodule
 endinterface

 module top;
     I i();
 endmodule

module a a,b b.a,c,c
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Check that it doesn't crash.
    compilation.getAllDiagnostics();
}

TEST_CASE("Bind corner case crash regress 1") {
    auto tree = SyntaxTree::fromText(R"(
module AL i,bind d,i AL,i
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Check that it doesn't crash.
    compilation.getAllDiagnostics();
}

TEST_CASE("Bind corner case crash regress 2") {
    auto tree = SyntaxTree::fromFileInMemory(R"(
begin
program p(a,endprogram bind p
)",
                                             SyntaxTree::getDefaultSourceManager());

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Check that it doesn't crash.
    compilation.getAllDiagnostics();
}

TEST_CASE("Bind corner case crash regress 3") {
    auto tree = SyntaxTree::fromText(R"(
module n begin
bind p program p(s
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    // Check that it doesn't crash.
    compilation.getAllDiagnostics();
}

TEST_CASE("Bind corner case crash regress 4") {
    auto tree = SyntaxTree::fromText(R"(
module m3;
    module m2;
        bind m2 m2 mc();
    endmodule
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::DuplicateBind);
}

TEST_CASE("Nested modules with binds, parameterized, info task") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter P);
  module n;
    int i;
  endmodule
  if (P == 2) begin : blk
  	bind n foo f();
  end
endmodule

module foo;
  $info("%m");
endmodule

module top;
  m #(1) m1();
  m #(2) m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfoTask);
}

TEST_CASE("Nested modules with binds, parameterized, explicit instantiation") {
    auto tree = SyntaxTree::fromText(R"(
module m #(parameter P);
  module n;
    int i;
  endmodule
  if (P == 2) begin : blk
    bind n foo f();
  end
  n n1();
endmodule

module foo;
  $info("%m");
endmodule

module top;
  m #(1) m1();
  m #(2) m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    CHECK("\n" + report(diags) == R"(
source:13:3: note: $info encountered: top.m2.n1.f
  $info("%m");
  ^
)");
}

TEST_CASE("Virtual interface invalid due to defaram to target instance") {
    auto tree = SyntaxTree::fromText(R"(
interface J;
    parameter q = 1;
endinterface

interface I;
    J j();
endinterface

interface K;
endinterface

module m;
    I i1();
    I i2();

    virtual I vi1 = i1;
    virtual I vi2 = i2;

    defparam i1.j.q = 2;
    bind i2.j K k();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::VirtualIfaceDefparam);
    CHECK(diags[1].code == diag::VirtualIfaceDefparam);
}

TEST_CASE("AllowVirtualIfaceWithOverride flag") {
    auto tree = SyntaxTree::fromText(R"(
interface J;
    parameter q = 1;
endinterface

interface I;
    J j();
endinterface

interface K;
endinterface

module m;
    I i1();
    I i2();

    virtual I vi1 = i1;
    virtual I vi2 = i2;

    defparam i1.j.q = 2;
    bind i2.j K k();
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::AllowVirtualIfaceWithOverride;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Spurious errors in uninstantiated blocks, GH #1028") {
    auto tree = SyntaxTree::fromText(R"(
typedef struct packed {
  logic [7:0] r;
  logic [7:0] g;
  logic [7:0] b;
} RGB;

typedef struct packed {
  logic [7:0] c;
  logic [7:0] m;
  logic [7:0] y;
  logic [7:0] k;
} CMYK;

typedef logic [7:0] GrayScale;


virtual class ColorFunctions #(
  parameter type T_RGB  = RGB,
  parameter type T_CMYK = CMYK
);
  static function GrayScale rgb_to_grayscale(input T_RGB color);
    return (color.r * 3 + color.g * 6 + color.b * 1) / 10;
  endfunction

  static function GrayScale cmyk_to_grayscale(input T_CMYK color);
    return ((8'hFF - color.c) + (8'hFF - color.m) + (8'hFF - color.y)) / 3 * (8'hFF - color.k) / 8'hFF;
  endfunction
endclass


module GrayScaleModule #(
  parameter COLOR_SPACE = "RGB",
  type T = RGB
) (
  input T color,
  output GrayScale grayscale
);

  if (COLOR_SPACE == "RGB") begin
    assign grayscale = ColorFunctions#(.T_RGB(T))::rgb_to_grayscale(color);
  end
  else if (COLOR_SPACE == "CMYK") begin
    assign grayscale = ColorFunctions#(.T_CMYK(T))::cmyk_to_grayscale(color);
  end

endmodule


module Top (
  input RGB rgb,
  input CMYK cmyk,
  output GrayScale grayscale_rgb,
  output GrayScale grayscale_cmyk
);

  GrayScaleModule #(
    .COLOR_SPACE("RGB"),
    .T(RGB)
  ) rgb_module (
    .color(rgb),
    .grayscale(grayscale_rgb)
  );

  GrayScaleModule #(
    .COLOR_SPACE("CMYK"),
    .T(CMYK)
  ) cmyk_module (
    .color(cmyk),
    .grayscale(grayscale_cmyk)
  );

endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Interface instance array to virtual interface in uninstantiated module -- GH #1766") {
    auto tree = SyntaxTree::fromText(R"(
interface intf #(
  parameter int WIDTH = 8
)(
  input logic clk_i
);
  logic [WIDTH-1:0] data;
endinterface

class cls #(
  parameter int W = 8,
  parameter int N = 2
);
  virtual intf #(.WIDTH(W)) vif [N];

  function new(virtual intf #(.WIDTH(W)) my_intf [N]);
    this.vif = my_intf;
  endfunction
endclass

module other_top;
endmodule

module bug_top #(
  parameter int NumPorts = 2,
  parameter int Width    = 16
);
  logic clk;
  intf #(.WIDTH(Width)) i_array [NumPorts] (clk);

  initial begin : proc
    static cls #(.W(Width), .N(NumPorts)) c = new(i_array);
  end
endmodule
)");

    CompilationOptions options;
    options.topModules.emplace("other_top");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Instance caching for bound modules") {
    auto tree = SyntaxTree::fromText(R"(
module monitor #(parameter int Width = 1)(input logic [Width-1:0] value);
    wire active = |value;
endmodule

module target;
    logic flag = 0;
    logic [1:0] pair = 0;
    monitor plain(flag);
endmodule

module top;
    target t();
endmodule

bind target monitor first(flag);
bind target monitor second(flag);
bind target monitor #(2) wider(pair);
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    auto& first = root.lookupName<InstanceSymbol>("top.t.first");
    CHECK(first.getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("top.t.second").getCanonicalBody() == &first.body);
    CHECK(root.lookupName<InstanceSymbol>("top.t.plain").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("top.t.wider").getCanonicalBody() == nullptr);
}

TEST_CASE("Instance caching with nested bind directives") {
    auto tree = SyntaxTree::fromText(R"(
module m;
    l l1();
endmodule

module l;
    n n1();
endmodule

module n;
    bind q1.o1 o o1();
endmodule

module o;
endmodule

module p;
    m m2();
endmodule

module q;
    o o1();
endmodule

module top;
    if (1) begin
        m m1();
        q q1();
    end
    if (1) begin
        p p1();
    end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings);
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UndeclaredIdentifier);
}

TEST_CASE("Bind with package elab loop regress -- GH #1249") {
    auto tree = SyntaxTree::fromText(R"(
module rv_plic import rv_plic_reg_pkg::*; (
    input  [63:0] c
);
endmodule

package rv_plic_reg_pkg;
    parameter int NumSrc = 64;
endpackage

module rv_plic_bind_fpv;
  bind rv_plic rv_plic_assert_fpv #(
    .P(rv_plic_reg_pkg::NumSrc)
  ) m(
    .intr_src_i(c)
  );
endmodule

module rv_plic_assert_fpv #(parameter int P = 1) (input [P-1:0] intr_src_i);
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Instance caching with visitation -- GH #1285") {
    auto tree = SyntaxTree::fromText(R"(
interface bus();
	logic w;
endinterface

module m1(bus intf);
	assign intf.w = 0;
endmodule

module top();
	bus intf1();
	bus intf2();

	m1 a(.intf(intf1));
	m1 b(.intf(intf2));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto visitor = slang::ast::makeVisitor();
    for (auto instance : compilation.getRoot().topInstances)
        instance->visit(visitor);

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Hierarchical call through cached instances keeps caching off the path") {
    auto tree = SyntaxTree::fromText(R"(
module leaf;
    task automatic poke; endtask
endmodule

module mid;
    leaf l1();
    leaf l2();
endmodule

module top;
    mid m1();
    mid m2();
    initial m2.l1.poke();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<InstanceSymbol>("top.m2").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("top.m2.l1").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("top.m2.l2").getCanonicalBody() != nullptr);
}

TEST_CASE("Hierarchical assignment into a cached interface instance") {
    // Interface bodies are visited even when they share a cached body, so
    // the ones on the path only need to stop sharing, not be visited again.
    auto tree = SyntaxTree::fromText(R"(
interface sub; wire s; endinterface
interface ifc; sub sb(); endinterface
module top;
    ifc x();
    ifc y();
    assign top.y.sb.s = 1'b1;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<InstanceSymbol>("top.y").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("top.y.sb").getCanonicalBody() == nullptr);
}

TEST_CASE("%m in constant evaluation prevents instance caching") {
    auto tree = SyntaxTree::fromText(R"(
module leaf;
    localparam string s = $sformatf("%m");
    function automatic string f; return $sformatf("%m"); endfunction
    localparam string t = f();
    if (s == "top.m1.a") begin : g1
    end
    else begin : g2
    end
endmodule

module elab;
    $info("%m");
    function automatic int f; $info("fn %m"); return 1; endfunction
    localparam int t = f();
endmodule

module mid;
    leaf a();
    elab e();
endmodule

module other;
    function automatic string f; return $sformatf("%l"); endfunction
    localparam string t = f();
endmodule

module proc;
    int i;
    initial if ($sformatf("%m") == "top.p1") i = 1;
endmodule

module top;
    mid m1();
    mid m2();
    other o1();
    other o2();
    proc p1();
    proc p2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    std::string result = "\n" + report(diags);
    CHECK(result == R"(
  in instance: top.m1.e
source:13:5: note: $info encountered: top.m1.e
    $info("%m");
    ^
  in instance: top.m2.e
source:13:5: note: $info encountered: top.m2.e
    $info("%m");
    ^
  in instance: top.m1.e
source:14:31: note: $info encountered: fn top.m1.e.f
    function automatic int f; $info("fn %m"); return 1; endfunction
                              ^~~~~~~~~~~~~~
source:15:24: note: in call to 'f()'
    localparam int t = f();
                       ^
  in instance: top.m2.e
source:14:31: note: $info encountered: fn top.m2.e.f
    function automatic int f; $info("fn %m"); return 1; endfunction
                              ^~~~~~~~~~~~~~
source:15:24: note: in call to 'f()'
    localparam int t = f();
                       ^
)");

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<InstanceSymbol>("top.m2").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<InstanceSymbol>("top.m2.a").getCanonicalBody() == nullptr);
    CHECK(root.lookupName<ParameterSymbol>("top.m2.a.s").getValue().str() == "top.m2.a");
    CHECK(root.lookupName<ParameterSymbol>("top.m2.a.t").getValue().str() == "top.m2.a.f");
    CHECK(root.lookupName("top.m1.a.g1"));
    CHECK(root.lookupName("top.m2.a.g2"));

    // %l depends only on the definition, so caching is still fine.
    CHECK(root.lookupName<InstanceSymbol>("top.o2").getCanonicalBody() != nullptr);

    // Speculative evaluation of %m fails instead of preventing caching.
    CHECK(root.lookupName<InstanceSymbol>("top.p2").getCanonicalBody() != nullptr);
}

TEST_CASE("%m in uninstantiated generate blocks doesn't prevent instance caching") {
    auto tree = SyntaxTree::fromText(R"(
module leaf #(parameter int W = 4);
    if (W == 4) begin : g_ok
    end
    else begin : g_bad
        $error("%m: invalid width");
        localparam string s = $sformatf("%m");
    end
endmodule

module mid;
    leaf a();
endmodule

module top;
    mid m1();
    mid m2();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<InstanceSymbol>("top.m2").getCanonicalBody() != nullptr);
}

TEST_CASE("Incorrect generate loop regress -- GH #1328") {
    auto tree = SyntaxTree::fromText(R"(
module Test;
  for (genvar i = 4/2; i >= 0; i--) begin
  end
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Disallow hier-ref to uninstantiated defs option") {
    auto tree = SyntaxTree::fromText(R"(
module test_top ();
    foo bar ();
    assign bar.a = !(bar.b);
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnknownModules;
    options.flags |= CompilationFlags::DisallowRefsToUnknownInstances;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::HierarchicalRefUnknownModule);
    CHECK(diags[1].code == diag::HierarchicalRefUnknownModule);
}

TEST_CASE("Disallow hier-ref to uninstantiated defs spurious error regress -- GH #1571") {
    auto tree = SyntaxTree::fromText(R"(
interface bus(input clk);
	logic a, b;
	modport primary(input a, output b, input clk);
	modport secondary(input b, output a, input clk);
endinterface

module submod(bus.primary intf);
	assign intf.b = !intf.a;
endmodule

module top(input logic w1, output logic w2,
		   input logic clk);
	bus intf(clk);
	assign intf.a = w1;
	assign w2 = intf.b;
	submod sm(intf);
endmodule

module top2();
endmodule

)");

    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnknownModules;
    options.flags |= CompilationFlags::DisallowRefsToUnknownInstances;
    options.topModules.emplace("top2");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Empty connection in uninstantiated module") {
    auto tree = SyntaxTree::fromText(R"(
module top ();
    foo bar (.i());
endmodule
)");

    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnknownModules;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    NO_COMPILATION_ERRORS;

    auto& bar = compilation.getRoot().lookupName<UninstantiatedDefSymbol>("top.bar");
    CHECK(bar.getPortConnections()[0]->as<SimpleAssertionExpr>().expr.kind ==
          ExpressionKind::EmptyArgument);
}

TEST_CASE("maybe_unknown attribute suppresses unknown module errors") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    // This should error - unknown module without attribute
    unknown_ip u1();

    // This should NOT error - has maybe_unknown attribute
    (* maybe_unknown *) unknown_ip2 u2();

    // This should also work with multiple attributes
    (* other_attr, maybe_unknown *) unknown_ip3 u3();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::UnknownModule);
}

TEST_CASE("Package ordering dependency 1 -- GH #1424") {
    auto tree = SyntaxTree::fromText(R"(
package A_pkg;
  import B_pkg::*;
  bstruct_t bstruct;
endpackage

package B_pkg;
  typedef struct {
    logic b0;
    logic b1;
  } bstruct_t;
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package ordering dependency 2 -- GH #1449") {
    auto tree = SyntaxTree::fromText(R"(
package P;
    typedef class C2;

    import uvm_pkg::*;

    class C1 extends uvm_sequence_item;
        function new(string name = "C1");
            super.new(name);
        endfunction

        function void pre_randomize();
            C2 sqr;
        endfunction
    endclass

    class C2 extends uvm_sequencer #(C1);
    endclass
endpackage

package uvm_pkg;
    class uvm_sequence_item;
        function new(string name); endfunction
    endclass

    class uvm_component;
    endclass

    class uvm_sequencer #(type C);
    endclass
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Package ordering dependency 3 -- GH #1449") {
    auto tree = SyntaxTree::fromText(R"(
package P;
    typedef class C2;

    class C1 extends uvm_pkg::uvm_sequence_item;
        function new(string name = "C1");
            super.new(name);
        endfunction

        function void pre_randomize();
            C2 sqr;
        endfunction
    endclass

    class C2 extends uvm_pkg::uvm_sequencer #(C1);
    endclass
endpackage

package uvm_pkg;
    class uvm_sequence_item;
        function new(string name); endfunction
    endclass

    class uvm_component;
    endclass

    class uvm_sequencer #(type C);
    endclass
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Infinite recursion regress -- GH #1476") {
    auto tree = SyntaxTree::fromText(R"(
module m();
  m m1();
endmodule

module top();
  m m1();
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::InfinitelyRecursiveHierarchy);
    CHECK(compilation.hasFatalErrors());
}

TEST_CASE("Uinstantiated module assignment pattern param regress -- GH #1572") {
    auto tree = SyntaxTree::fromText(R"(
module uninst;
    submod #(
        .PARAM2 ('{default: 0})
    ) i_submod ();
endmodule

module submod #(
    parameter int PARAM2[1:0] = '{default: 0}
    );
endmodule

module empty;
endmodule
)");

    CompilationOptions options;
    options.topModules.emplace("empty");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Infinite module hierarchy empty name error message regress") {
    auto tree = SyntaxTree::fromText(R"(
module k module f f(
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
}

TEST_CASE("Infinite module hierarchy triggered during scope elaboration") {
    auto tree = SyntaxTree::fromText(R"(
I(interface I(d.o;I d
)");

    CompilationOptions options;
    options.maxInstanceDepth = 16;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    compilation.getAllDiagnostics();
}

TEST_CASE("Package import from later package regress") {
    auto tree = SyntaxTree::fromText(R"(
package p1;
    import p2::baz;
    export p2::baz;
endpackage

package p2;
    function void baz; endfunction
endpackage
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Uninstantiated def with assignment pattern ports") {
    auto tree = SyntaxTree::fromText(R"(
module sub(
  input logic [31:0] data [3:0]
);
endmodule

module unused;
  sub u0(.data('{default:'0}));
endmodule

module top;
endmodule
)");
    CompilationOptions options;
    options.topModules.insert("top");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Uninstantiated def port connections keep self-determined types") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    logic [7:0] x, y;
    hard u(.a(x), .b(8'hAB), .c(x + y), .d('{default:'0}));
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnknownModules;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& u = compilation.getRoot().lookupName<UninstantiatedDefSymbol>("top.u");
    auto conns = u.getPortConnections();
    REQUIRE(conns.size() == 4);

    auto typeOf = [&](size_t i) -> const Type& {
        return *conns[i]->as<SimpleAssertionExpr>().expr.type;
    };

    CHECK(!typeOf(0).isError());
    CHECK(!typeOf(1).isError());
    CHECK(typeOf(1).getBitWidth() == 8);
    CHECK(!typeOf(2).isError());

    CHECK(typeOf(3).isError());
}

TEST_CASE("Uninstantiated def port connections with no self-determined type") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    int a[];
    int b;
    hard h1({});
    hard h2('{default:0});
    hard h3(tagged A);
    hard h4({<<{a with [b]}});
    hard h5({a, b});
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnknownModules;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    NO_COMPILATION_ERRORS;

    auto exprOf = [&](std::string_view name) -> const Expression& {
        auto& sym = compilation.getRoot().lookupName<UninstantiatedDefSymbol>(name);
        auto conns = sym.getPortConnections();
        REQUIRE(conns.size() == 1);
        return conns[0]->as<SimpleAssertionExpr>().expr;
    };

    CHECK(exprOf("top.h1").type->isError()); // {}
    CHECK(exprOf("top.h2").type->isError()); // '{default:0}
    CHECK(exprOf("top.h3").type->isError()); // tagged A
    CHECK(exprOf("top.h5").type->isError()); // {a, b} with a dynamic array

    CHECK(exprOf("top.h4").kind == ExpressionKind::Streaming);
}

TEST_CASE("Ignore uninstantiated modules and generic classes") {
    auto tree = SyntaxTree::fromText(R"(
package example_pkg;
  typedef struct packed {
    bit valid;
  } message_t;

  class expected_type #(type T = int);
  endclass

  class sink #(type OWNER = int);
    function new(OWNER owner);
    endfunction
  endclass

  class unused_class #(type T = int);
    sink #(expected_type #(T)) port;
    function new();
      port = new(this);
    endfunction
  endclass
endpackage

module unused;
  example_pkg::message_t message;
  initial message.missing_field = 1'b0;
  initial undeclared = 1;
endmodule

module top;
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnusedCode;
    options.topModules.insert("top");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Ignore uninstantiated still checks used generic classes") {
    auto tree = SyntaxTree::fromText(R"(
class sink #(type OWNER = int);
  function new(OWNER owner);
  endfunction
endclass

class C #(type T = int);
  sink #(int) port;
  function new();
    port = new(this);
  endfunction
endclass

module top;
  C #(int) value;
  initial value = new();
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnusedCode;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("Ignore uninstantiated generic class with out-of-block methods") {
    auto tree = SyntaxTree::fromText(R"(
package example_pkg;
  class unused_class #(type T = int);
    extern function new();
  endclass
  function unused_class::new();
  endfunction

  class used_class #(type T = int);
    extern function void foo();
  endclass
  function void used_class::bar();
  endfunction
endpackage

module top;
  example_pkg::used_class #(int) c;
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnusedCode;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::MemberImplNotFound);
    CHECK(diags[1].code == diag::NoDeclInClass);
}

TEST_CASE("Ignore uninstantiated generic class elaborated via wildcard port connection") {
    auto tree = SyntaxTree::fromText(R"(
package constants_pkg;
    localparam int data = 0;
    localparam int other = 1;
endpackage

import constants_pkg::*;

package example_pkg;
    class receiver #(type T = int, type U = T);
    endclass

    class endpoint #(type Owner = int);
        function new(string name, Owner owner);
        endfunction
    endclass

    class sender #(type T = int, type U = T);
        endpoint #(receiver #(T, U)) link;

        function new();
            link = new("example", this);
        endfunction
    endclass
endpackage

module sink(input int data);
endmodule

module sink2(input int other);
endmodule

module top;
    int copy = data;
    sink instance_1(.data(copy));
    sink instance_2(.*);
endmodule

module top2;
    import constants_pkg::*;
    class C #(int N);
        int x = other;
        string s = 1.0;
    endclass
    C #(1) c;
    sink2 instance_3(.*);
endmodule
)");
    CompilationOptions options;
    options.flags |= CompilationFlags::IgnoreUnusedCode;

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    // The reference to 'other' in the used generic class should still be
    // found by the wildcard port connection, and the used class should
    // still report its errors.
    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::BadAssignment);
}

TEST_CASE("Nested modules instantiated in generate blocks or other nested modules") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    module inner; int x; endmodule
    if (1) begin : g inner i(); end
endmodule

module top2;
    module inner2; int x; endmodule
    module other; inner2 i(); endmodule
    module solo; int y; endmodule
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName("top.g.i.x"));
    CHECK(!root.lookupName("top.inner"));
    CHECK(root.lookupName("top2.other.i.x"));
    CHECK(root.lookupName("top2.solo.y"));
    CHECK(!root.lookupName("top2.inner2"));
}

TEST_CASE("Nested definitions with a parameter port list are implicitly instantiated") {
    auto tree = SyntaxTree::fromText(R"(
module top;
    program p #(parameter int D = 3);
        int x;
    endprogram
    module m #(parameter int W = 4, parameter type T = byte) ();
        T y;
    endmodule
    module n #(parameter int K);
        int z;
    endmodule
    defparam p.D = 5;
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName("top.p.x"));
    CHECK(root.lookupName<ParameterSymbol>("top.p.D").getValue().integer() == 5);
    CHECK(root.lookupName<ParameterSymbol>("top.m.W").getValue().integer() == 4);
    CHECK(root.lookupName("top.m.y"));

    // A parameter without a default leaves the definition uninstantiated.
    CHECK(!root.lookupName("top.n"));
}

TEST_CASE("Duplicate packages and configs use the last definition") {
    auto tree = SyntaxTree::fromText(R"(
package p; localparam V = 1; endpackage
package p; localparam V = 2; endpackage

module m1; endmodule
module m2; localparam int W = p::V; endmodule

config c; design m1; endconfig
config c; design m2; endconfig
)");

    CompilationOptions options;
    options.topModules.emplace("c");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::DuplicateDefinition);
    CHECK(diags[1].code == diag::Redefinition);

    auto& root = compilation.getRoot();
    REQUIRE(root.topInstances.size() == 1);
    CHECK(root.topInstances[0]->getDefinition().name == "m2");
    CHECK(root.lookupName<ParameterSymbol>("m2.W").getValue().integer() == 2);
}

TEST_CASE("Wildcard port list takes package imports from the extern declaration") {
    auto tree = SyntaxTree::fromText(R"(
package p;
    typedef logic [3:0] t;
    localparam int K = 7;
endpackage

extern module m import p::*; #(parameter int W = K) (input t a);
module m (.*);
    localparam int L = K + W;
endmodule

module top;
    logic [3:0] x;
    m u(.a(x));
endmodule
)");

    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName<ParameterSymbol>("top.u.L").getValue().integer() == 14);
    CHECK(root.lookupName<ValueSymbol>("top.u.a").getType().getBitWidth() == 4);
}

TEST_CASE("Bind targets prefer nearer instances over top-level modules") {
    auto tree = SyntaxTree::fromText(R"(
module chk;
endmodule

module leaf;
endmodule

module y;
    leaf u();
endmodule

module w;
endmodule

module child;
    bind u chk c1();
    bind top.u chk c2();
    bind leaf: top.u chk c3();
endmodule

module x;
    leaf u();
    y top();
    child c();
endmodule

module top;
    leaf u();
    x x();
    w w1();
endmodule

bind w chk c4();
)");

    CompilationOptions options;
    options.topModules.emplace("top");
    options.topModules.emplace("w");

    Compilation compilation(options);
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    auto& root = compilation.getRoot();
    CHECK(root.lookupName("top.x.u.c1"));
    CHECK(root.lookupName("top.x.top.u.c2"));
    CHECK(root.lookupName("top.x.top.u.c3"));
    CHECK(!root.lookupName("top.u.c2"));
    CHECK(!root.lookupName("top.u.c3"));

    // A simple name in $unit that matches a top-level instance names the
    // module, so every instance of it gets the bind.
    CHECK(root.lookupName("w.c4"));
    CHECK(root.lookupName("top.w1.c4"));
}
