// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/diagnostics/PreprocessorDiags.h"
#include "slang/driver/Driver.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxPrinter.h"
#include "slang/text/SourceManager.h"

using namespace slang::driver;

void trimTrailingWhitespace(std::string& str) {
    size_t off = 0;
    const char* data = str.data();
    while (off < str.length()) {
        size_t nl = str.find_first_of('\n', off);
        if (nl == std::string::npos)
            nl = str.length();

        size_t idx = nl;
        while (idx > off && data[idx - 1] == ' ')
            idx--;

        str.erase(idx, nl - idx);
        off = idx + 1;
    }
}

std::string preprocess(std::string_view text, const Bag& options = {}) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics, options);
    preprocessor.pushSource(text);

    std::string result;
    while (true) {
        Token token = preprocessor.next();
        result += token.toString();
        if (token.kind == TokenKind::EndOfFile)
            break;
    }

    trimTrailingWhitespace(result);
    return result;
}

TEST_CASE("Include File") {
    auto& text = "`include \"include.svh\"";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "test string");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("System include file") {
    auto& text = "`include <system.svh>";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "system stuff!");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Directives in macro definitions don't end skipped blocks") {
    auto& text = R"(
`ifdef UNDEF
`define Q `endif
bogus1
`endif
`ifdef UNDEF
`define Q(a) a \
  `endif \
  `else
bogus2
`define R // c
`else
ok1
`endif
`ifndef UNDEF
ok2
`else
`define T `else
bogus3
`endif
`ifdef UNDEF
`define E \foo\
  `endif
bogus4
`endif
)";

    std::string result = preprocess(text);
    CHECK(result.find("bogus") == std::string::npos);
    CHECK(result.find("ok1") != std::string::npos);
    CHECK(result.find("ok2") != std::string::npos);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Double include, no pragma once") {
    auto& text = R"(
`include "local.svh"
`include "local.svh"
)";
    auto& expected = R"(
// Just a test string
"test string"
// Just a test string
"test string"
)";

    std::string result = preprocess(text);
    result.erase(std::remove(result.begin(), result.end(), '\r'), result.end());

    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Double include, with pragma once") {
    auto& text = R"(
`include "include_once.svh"
`include "include_once.svh"
)";
    auto& expected = R"(
// Just a test string
"test string"
)";

    std::string result = preprocess(text);
    result.erase(std::remove(result.begin(), result.end(), '\r'), result.end());

    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Include directive errors") {
    auto& text = R"(
`include
`include < asdf . svh >
`include foo
`include ""
`include "include_once.svh"
)";

    PreprocessorOptions ppOptions;
    ppOptions.maxIncludeDepth = 0;

    Bag options;
    options.set(ppOptions);

    preprocess(text, options);

    REQUIRE(diagnostics.size() == 5);
    CHECK(diagnostics[0].code == diag::ExceededMaxIncludeDepth);
    CHECK(diagnostics[1].code == diag::ExpectedIncludeFileName);
    CHECK(diagnostics[2].code == diag::ExpectedIncludeFileName);
    CHECK(diagnostics[3].code == diag::ExpectedIncludeFileName);
    CHECK(diagnostics[4].code == diag::ExceededMaxIncludeDepth);
}

void testDirective(SyntaxKind kind) {
    std::string_view text = LexerFacts::getDirectiveText(kind);

    diagnostics.clear();
    auto& sm = getSourceManager();
    auto buffer = sm.assignText(text);
    Lexer lexer(buffer, alloc, diagnostics, sm);

    Token token = lexer.lex();
    REQUIRE(token);

    CHECK(token.kind == TokenKind::Directive);
    CHECK(token.toString() == text);
    CHECK(token.valueText() == text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Directives") {
    testDirective(SyntaxKind::BeginKeywordsDirective);
    testDirective(SyntaxKind::CellDefineDirective);
    testDirective(SyntaxKind::DefaultNetTypeDirective);
    testDirective(SyntaxKind::DefineDirective);
    testDirective(SyntaxKind::ElseDirective);
    testDirective(SyntaxKind::ElsIfDirective);
    testDirective(SyntaxKind::EndKeywordsDirective);
    testDirective(SyntaxKind::EndCellDefineDirective);
    testDirective(SyntaxKind::EndIfDirective);
    testDirective(SyntaxKind::IfDefDirective);
    testDirective(SyntaxKind::IfNDefDirective);
    testDirective(SyntaxKind::IncludeDirective);
    testDirective(SyntaxKind::LineDirective);
    testDirective(SyntaxKind::NoUnconnectedDriveDirective);
    testDirective(SyntaxKind::PragmaDirective);
    testDirective(SyntaxKind::ResetAllDirective);
    testDirective(SyntaxKind::TimeScaleDirective);
    testDirective(SyntaxKind::UnconnectedDriveDirective);
    testDirective(SyntaxKind::UndefDirective);
    testDirective(SyntaxKind::UndefineAllDirective);

    CHECK(LexerFacts::getDirectiveText(SyntaxKind::Unknown) == "");
}

TEST_CASE("Macro define (simple)") {
    auto& text = "`define FOO (1)";
    Token token = lexToken(text);

    std::string str = SyntaxPrinter().setIncludeDirectives(true).print(token).str();

    CHECK(token.kind == TokenKind::EndOfFile);
    CHECK(str == text);
    CHECK_DIAGNOSTICS_EMPTY;
    REQUIRE(token.trivia().size() == 1);
    REQUIRE(token.trivia()[0].kind == TriviaKind::Directive);

    const auto& def = token.trivia()[0].syntax()->as<DefineDirectiveSyntax>();
    CHECK(def.name.valueText() == "FOO");
    CHECK(def.directive);
    CHECK(!def.formalArguments);
    REQUIRE(def.body.size() == 3);
    CHECK(def.body[1].kind == TokenKind::IntegerLiteral);
}

TEST_CASE("Macro define (function-like)") {
    auto& text = "`define FOO(a) a+1";
    Token token = lexToken(text);

    std::string str = SyntaxPrinter().setIncludeDirectives(true).print(token).str();

    CHECK(token.kind == TokenKind::EndOfFile);
    CHECK(str == text);
    CHECK_DIAGNOSTICS_EMPTY;
    REQUIRE(token.trivia().size() == 1);
    REQUIRE(token.trivia()[0].kind == TriviaKind::Directive);

    const auto& def = token.trivia()[0].syntax()->as<DefineDirectiveSyntax>();
    CHECK(def.name.valueText() == "FOO");
    CHECK(def.directive);
    REQUIRE(def.formalArguments);
    CHECK(def.formalArguments->args.size() == 1);
    CHECK(def.formalArguments->args[0]->name.valueText() == "a");
    REQUIRE(def.body.size() == 3);
    CHECK(def.body[2].kind == TokenKind::IntegerLiteral);
}

TEST_CASE("Macro usage (undefined)") {
    auto& text = "`FOO";
    lexToken(text);

    REQUIRE(!diagnostics.empty());
    CHECK(diagnostics.back().code == diag::UnknownDirective);
}

TEST_CASE("Macro usage (simple)") {
    auto& text = "`define FOO 42\n`FOO";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 42);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Skipped conditional branches keep nested disabled tokens") {
    auto& text = R"(
`ifdef NOT_DEFINED
    outer
    `ifdef INNER
        inner
    `endif
`else
    kept
`endif
)";

    Token token = lexToken(text);
    REQUIRE(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "kept");
    CHECK_DIAGNOSTICS_EMPTY;

    const ConditionalBranchDirectiveSyntax* branch = nullptr;
    for (auto trivia : token.trivia()) {
        if (trivia.kind == TriviaKind::Directive &&
            trivia.syntax()->kind == SyntaxKind::IfDefDirective) {
            branch = &trivia.syntax()->as<ConditionalBranchDirectiveSyntax>();
            break;
        }
    }

    REQUIRE(branch);
    std::vector<SyntaxKind> directiveKinds;
    for (auto disabled : branch->disabledTokens) {
        if (disabled.kind == TokenKind::Directive)
            directiveKinds.push_back(disabled.directiveKind());
    }

    CHECK(directiveKinds ==
          std::vector<SyntaxKind>{SyntaxKind::IfDefDirective, SyntaxKind::EndIfDirective});
}

TEST_CASE("Macro usage metadata") {
    auto tree = SyntaxTree::fromText(R"(
`define FOO 1
int a = `FOO;
`undef FOO
`define BAR(x) x
int b = `BAR(2);
`undef MISSING
)");

    CHECK(tree->diagnostics().empty());
    auto usages = tree->getMacroRefs();
    REQUIRE(usages.size() == 3);

    CHECK(usages[0].syntax->kind == SyntaxKind::MacroUsage);
    CHECK(usages[0].definition->name.valueText() == "FOO");

    CHECK(usages[1].syntax->kind == SyntaxKind::UndefDirective);
    CHECK(usages[1].definition->name.valueText() == "FOO");

    CHECK(usages[2].syntax->kind == SyntaxKind::MacroUsage);
    CHECK(usages[2].definition->name.valueText() == "BAR");

    BumpAllocator newAlloc;
    auto newRoot = deepClone(tree->root(), newAlloc);
    auto cloned = std::make_shared<SyntaxTree>(newRoot, tree->sourceManager(), std::move(newAlloc),
                                               nullptr, tree);

    auto clonedUsages = cloned->getMacroRefs();
    CHECK(clonedUsages.empty());
    CHECK(cloned->getDefinedMacros().empty());
}

TEST_CASE("SyntaxTree metadata tracks pushed source buffers") {
    SourceManager sm;
    sm.setDisableProximatePaths(true);
    auto includePath = (fs::temp_directory_path() / "slang_tracked_ids.svh").string();
    auto rootPath = (fs::temp_directory_path() / "slang_tracked_root.sv").string();
    sm.assignText(includePath, "int b;\n");

    auto tree = SyntaxTree::fromFileInMemory(
        "module m;\n`include \"slang_tracked_ids.svh\"\nint a;\nendmodule\n", sm, "", rootPath);
    CHECK(tree->diagnostics().empty());

    auto bufferIds = tree->getSourceBufferIds();
    REQUIRE(bufferIds.size() == 2);
    bool sawInclude = false;
    for (auto id : bufferIds)
        sawInclude |= sm.getFullPath(id) == includePath;
    CHECK(sawInclude);
}

TEST_CASE("Function macro (simple)") {
    auto& text = "`define FOO(x) x\n`FOO(3)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 3);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Function macro (defaults)") {
    auto& text = "`define FOO(x=9(,), y=2) x\n`FOO()";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 9);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Function macro (no tokens)") {
    auto& text = "`define FOO(x=) x\n`FOO()";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::EndOfFile);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Function macro (apostrophe brace list in args)") {
    auto& text = "`define FOO(x) x\n`FOO('{a, b})";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::ApostropheOpenBrace);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Function macro (simple nesting)") {
    auto& text = "`define BLAHBLAH(x) x\n`define BAR(x) `BLAHBLAH(x)\n`define BAZ(x) "
                 "`BAR(x)\n`define FOO(y) `BAZ(y)\n`FOO(15)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 15);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Function macro (arg nesting)") {
    auto& text = "`define FOO(x) x\n`FOO(`FOO(3))";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 3);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Function macro (keyword as formal argument)") {
    auto& text = "`define FOO(type) type\n`FOO(3)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 3);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro pasting (identifiers)") {
    auto& text = "`define FOO(x,y) x``_blah``y\n`FOO(   bar,    _BAZ)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "bar_blah_BAZ");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro pasting (operator)") {
    auto& text = "`define FOO(x) x``+\n`FOO(+)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::DoublePlus);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro pasting (combination)") {
    auto& text = "`define FOO(x,y) x``foo``y``42\n`FOO(bar_, 32)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "bar_foo3242");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro pasting (keyword)") {
    auto& text = "`define FOO(x) x``gic\n`FOO(lo)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::LogicKeyword);
    CHECK(token.valueText() == "logic");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro pasting (mixed)") {
    auto& text = "`define FOO(x) ;``x\n`FOO(y)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::Semicolon);
    CHECK(token.valueText() == ";");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro pasting (whitespace)") {
    auto& text = "`define FOO(x) x`` y\n`FOO(a)";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "a");
    REQUIRE(diagnostics.size() == 1);
}

TEST_CASE("Macro pasting (weird)") {
    auto& text = "`define FOO(x) x``\\  \n`FOO(`)";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::Unknown);
    REQUIRE(diagnostics.size() == 1);
}

TEST_CASE("Macro pasting (weird 2)") {
    auto& text = "`define FOO(x,y) x``y  \n`FOO(a,)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "a");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro stringify") {
    auto& text = "`define FOO(x) `\" `\\`\" x``foo``42 `\\`\" `\"\n`FOO(bar_)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == " \" bar_foo42 \" ");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro stringify whitespace") {
    auto& text = "`define FOO(x,y) `\" x ( y)\t  x   x`\"\n`FOO(bar,)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == " bar ( )\t  bar   bar");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro stringify useless concatenation") {
    auto& text = "`define FOO(x) `\"``x`\" \n`FOO(a)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "a");
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::IgnoredMacroPaste);
}

TEST_CASE("Macro consecutive pastes") {
    auto& text = R"(
`define CONN(port, sig, add_suffix, BUS_WIDTH) .port(sig``add_suffix````BUS_WIDTH``)
`define A(x,y) x````y
`define B(x,y) x``````y
`CONN(p, s, _tmp, [1:0])
`A(a,b) `B(c,d)
)";

    auto result = preprocess(text);
    CHECK(result == R"(
.p(s_tmp[1:0])
ab cd
)");

    REQUIRE(diagnostics.size() == 4);
    for (auto& diag : diagnostics)
        CHECK(diag.code == diag::IgnoredMacroPaste);
}

TEST_CASE("Macro define with missing paren") {
    auto& text = "`define FOO(asdf asdfasdf";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::EndOfFile);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedToken);
}

TEST_CASE("Macro default with missing paren") {
    auto& text = "`define FOO(asdf= asdfasdf";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::EndOfFile);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedToken);
}

TEST_CASE("Macro usage with missing paren") {
    auto& text = "`define FOO(asdf)\n`FOO(lkj ";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::EndOfFile);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedToken);
}

TEST_CASE("Macro deferred define") {
    auto& text = R"(
`define DEFIF_DEFNOT(d, a) \
    `undef d \
    `ifndef a \
        `DEFINEIT(`define d 1) \
    `endif

`define DEFINEIT(d) d \

// BAR is not define, so FOO should be
`DEFIF_DEFNOT(FOO, BAR)

`FOO
)";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 1);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro string expansions") {
    // These examples were all pulled from the spec.
    auto& text = R"(
`define D(x,y) initial $display("start", x , y, "end");
`define MACRO1(a=5,b="B",c) $display(a,,b,,c);
`define MACRO2(a=5, b, c="C") $display(a,,b,,c);
`define MACRO3(a=5, b=0, c="C") $display(a,,b,,c);

`D( "msg1" , "msg2" )
`D( " msg1", )
`D(, "msg2 ")
`D(,)
`D(  ,  )
`D("msg1")
`D()
`D(,,)

`MACRO1 ( , 2, 3 )
`MACRO1 ( 1 , , 3 )
`MACRO1 ( , 2, )
`MACRO1 ( 1 )

`MACRO2 (1, , 3)
`MACRO2 (, 2, )
`MACRO2 (, 2)

`MACRO3 ( 1 )
`MACRO3 ( )
`MACRO3
)";

    auto& expected = R"(
initial $display("start", "msg1" , "msg2", "end");
initial $display("start", " msg1" , , "end");
initial $display("start",  , "msg2 ", "end");
initial $display("start",  , , "end");
initial $display("start",  , , "end");
$display(5,,2,,3);
$display(1,,"B",,3);
$display(5,,2,,);
$display(1,,,,3);
$display(5,,2,,"C");
$display(5,,2,,"C");
$display(1,,0,,"C");
$display(5,,0,,"C");
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    REQUIRE(diagnostics.size() == 5);
    CHECK(diagnostics[0].code == diag::NotEnoughMacroArgs);
    CHECK(diagnostics[1].code == diag::NotEnoughMacroArgs);
    CHECK(diagnostics[2].code == diag::TooManyActualMacroArgs);
    CHECK(diagnostics[3].code == diag::NotEnoughMacroArgs);
    CHECK(diagnostics[4].code == diag::ExpectedMacroArgs);
}

TEST_CASE("Macro string expansions 2") {
    // These examples were all pulled from the spec.
    auto& text = R"(
`define max(a,b)((a) > (b)) ? (a) : (b)
`define msg(x,y) `"x: `\`"y`\`"`"
`define TOP(a,b) a + b

n = `max(p+q, r+s) ;
`TOP( `TOP(b,1), `TOP(42,a) )
$display(`msg(left side,right side));
)";

    auto& expected = R"(
n = ((p+q) > (r+s)) ? (p+q) : (r+s) ;
b + 1 + 42 + a
$display("left side: \"right side\"");
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro string expansions 3") {
    auto& text = R"**(
`define MACRO(a="==)", b = "((((", c = () ) a b c
`MACRO()

`define FOO(a, b) a b
`FOO(asdf, blah[1,2,3])

`define JOIN(a,b) `"a``b``\n`"`"asdf\n`"123foo
`JOIN(a1,b2)
)**";

    auto& expected = R"**(
"==)" "((((" ()
asdf blah[1,2,3]
"a1b2\n""asdf\n"123foo
)**";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro meta repetition") {
    auto& text = R"(
`define REPEAT(n, d) `REPEAT_``n(d)
`define REPEAT_0(d)
`define REPEAT_1(d) d
`define REPEAT_2(d) `REPEAT_1(d) d
`define REPEAT_3(d) `REPEAT_2(d) d
`define REPEAT_4(d) `REPEAT_3(d) d

`define FUNC(n) n

`REPEAT(`FUNC(4), "hello")
)";

    auto& expected = R"(
"hello" "hello" "hello" "hello"
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro nested stringification") {
    auto& text = R"(
`define THRU(d) d
`define MSG(m) `"m`"

$display(`MSG(`THRU(hello)))
)";

    auto& expected = R"(
$display("hello")
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro nested multiline stringification") {
    auto& text = R"(
`define MULTILINE line1 \
line2

`define MSG(m) `"m`"

$display(`MSG(`MULTILINE))
)";

    auto& expected = R"(
$display("line1 line2")
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro indirect ifdef branch") {
    auto& text = R"(
`define DEFINED
`define INDIRECT(d) d
`ifdef `INDIRECT(DEFINED)
a
`else
b
`endif
)";

    auto& expected = "\na\n";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro directive token substitution via arg") {
    auto& text = R"(
`define FOO 1
`define FROB(asdf) `asdf

`FROB(FOO)
)";

    auto& expected = R"(
1
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro bonkers arg substitution") {
    auto& text = R"(
`define FROB(asdf) `asdf STUFF 1
`FROB(define)

`STUFF
)";

    auto& expected = R"(
1
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Recursive macros") {
    auto& text = R"(
`define A `A 1
`A

`define FOO(a) `BA``a
`define BAR `FOO(R)
`define ARG R

`FOO(`ARG)
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::RecursiveMacro);
    CHECK(diagnostics[1].code == diag::RecursiveMacro);
}

TEST_CASE("Recursive macros passed as arguments from their own body") {
    auto& text = R"(
`define Q(x) x
`define Q2 `Q(`Q2)
`Q2

`define Q3(y) `Q(`Q3(y))
`Q3(1)

`define D(x=`Q4) x
`define Q4 `D()
`Q4

`define max(a,b) ((a) > (b) ? (a) : (b))
`define M `max(`max(1,2),3)
`max(`max(4,2),3) `M
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 3);
    CHECK(diagnostics[0].code == diag::RecursiveMacro);
    CHECK(diagnostics[1].code == diag::RecursiveMacro);
    CHECK(diagnostics[2].code == diag::RecursiveMacro);
}

TEST_CASE("Not recursive macros") {
    auto& text = R"(
`define A `B
`define B 1

`define FOO  `A `B
`FOO
)";

    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Unknown macro as arg not an error") {
    auto& text = R"(
`define FOO(a) foo
`FOO(`BAZ)
)";
    auto& expected = R"(
foo
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Two expansions of same macro") {
    auto& text = R"(
`define FOO foo
`define BAR `FOO `FOO
`BAR

`define BAZ(a) a
`BAZ(`FOO`FOO)
)";
    auto& expected = R"(
foo foo
foofoo
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro with escaped name") {
    auto& text = R"(
`define \FOO foo
`ifdef \FOO
`\FOO
`endif
)";
    auto& expected = R"(
foo
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Nested macro with different body locations") {
    auto& text = R"(
`define DEFINER(name, value) \
    `ifndef name \
        `define name (value) \
    `endif

`DEFINER(NESTED_DEFINE, 32 * 4)

`NESTED_DEFINE
)";
    auto& expected = "\n\n\n\n(32 * 4)\n";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro arg location bug") {
    auto& text = R"(
`define FOO(name) name \

   `FOO(      `bar      )   asdfasdfasdfasdfasdfasdfsadfasdfasdfasdfasdf
)";
    auto& expected = R"(
      asdfasdfasdfasdfasdfasdfsadfasdfasdfasdfasdf
)";

    std::string result = preprocess(text);
    CHECK(result == expected);

    result = "\n" + reportGlobalDiags();
    CHECK(result == R"(
source:4:15: error: unknown macro or compiler directive '`bar'
   `FOO(      `bar      )   asdfasdfasdfasdfasdfasdfsadfasdfasdfasdfasdf
              ^~~~
)");
}

TEST_CASE("Macro invalid argument handling") {
    auto& text = R"(
`define FOO(a) a
`define BAR(a) a
`define BAZ(=)
`define BOZ(a=(

`BAR(`FOO)
`BAR(`FOO(1, 2))
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 5);
    CHECK(diagnostics[0].code == diag::ExpectedIdentifier);
    CHECK(diagnostics[1].code == diag::UnbalancedMacroArgDims);
    CHECK(diagnostics[2].code == diag::ExpectedToken);
    CHECK(diagnostics[3].code == diag::ExpectedMacroArgs);
    CHECK(diagnostics[4].code == diag::TooManyActualMacroArgs);
}

TEST_CASE("Macro op outside define") {
    auto& text = R"(
asdf``llkj
foo \
bar
)";
    auto& expected = R"(
asdfllkj
foo
bar
)";

    std::string result = preprocess(text);
    CHECK(result == expected);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::MacroOpsOutsideDefinition);
    CHECK(diagnostics[1].code == diag::MacroOpsOutsideDefinition);
}

TEST_CASE("Macro with line comment") {
    auto& text = R"(
`define FOO bar // hello
asdf

`FOO
)";
    auto& expected = R"(
 // hello
asdf
bar
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro with line comment with continuation") {
    auto& text = R"(
`define FOO bar // hello \
asdf

`FOO
)";
    auto& expected = R"(
bar // hello \
asdf
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro with block comment") {
    auto& text = R"(
`define FOO baz /* hello */ bar
`FOO
)";
    auto& expected = R"(
baz /* hello */ bar
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("IfDef branch (taken)") {
    auto& text = "`define FOO\n`ifdef FOO\n42\n`endif";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 42);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("IfDef branch (not taken)") {
    auto& text = "`define FOO\n`ifdef BAR\n42\n`endif";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::EndOfFile);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("IfNDef branch") {
    auto& text = "`ifndef BAR\n42\n`endif";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 42);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("ElseIf branch") {
    auto& text = "`define FOO\n`ifdef BAR\n42\n`elsif FOO\n99`else\n1000`endif";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 99);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("EndIf not done") {
    auto& text = "`ifdef FOO\n`ifdef BAR\n42\n`endif\n1000\n`endif\n42.3";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::RealLiteral);
    CHECK(token.realValue() == 42.3);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Ifdef same line") {
    auto& text = "`ifndef BLAH 1000 `endif";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 1000);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Nested branches") {
    auto& text = "`define FOO\n"
                 "`ifdef BLAH\n"
                 "   `define BAZ\n"
                 "`elsif BAZ\n"
                 "   42\n"
                 "`else\n"
                 "   `define YEP\n"
                 "   `ifdef YEP\n"
                 "       `ifdef FOO\n"
                 "           `ifdef NOPE1\n"
                 "               blahblah\n"
                 "           `elsif NOPE2\n"
                 "               blahblah2\n"
                 "           `elsif YEP\n"
                 "               `ifdef FOO\n"
                 "                   99\n"
                 "               `endif\n"
                 "           `endif\n"
                 "       `endif\n"
                 "   `endif\n"
                 "`endif";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 99);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("IfDef inside macro") {
    auto& text = "`define FOO \\\n"
                 "  `ifdef BAR \\\n"
                 "    32 \\\n"
                 "  `else \\\n"
                 "    63 \\\n"
                 "  `endif \\\n"
                 "\n"
                 "`define BAR\n"
                 "`FOO";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 32);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Nested ifdef and macros") {
    auto& text = R"(
`define stuff asdfasdf
`define FOO \
    `ifdef NEVER \
        `blahblah \
    `else \
        `stuff \
    `endif
`FOO
)";
    auto& expected = "\n\n        asdfasdf\n\n";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Ifdef error cases") {
    auto& text = R"(
`ifdef FOO
`else
`else
`endif

`endif
`else

`ifdef BAR
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 4);
    CHECK(diagnostics[0].code == diag::UnexpectedConditionalDirective);
    CHECK(diagnostics[1].code == diag::UnexpectedConditionalDirective);
    CHECK(diagnostics[2].code == diag::UnexpectedConditionalDirective);
    CHECK(diagnostics[3].code == diag::MissingEndIfDirective);
}

TEST_CASE("LINE Directive") {
    auto& text = "`__LINE__";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 1);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("LINE Directive as actual arg") {
    auto& text = "`define FOO(x) x\n`define BAR `FOO(`__LINE__)\n`BAR";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 3);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("LINE Directive (include+nesting)") {
    auto& text = "`include \"local.svh\"\n"
                 "`define BAZ `__LINE__\n"
                 "`define BAR `BAZ\n"
                 "`define FOO `BAR\n"
                 "`FOO";
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    // Get the second token, the first token is the test string from the includes
    Token token = preprocessor.next();
    token = preprocessor.next();
    REQUIRE(token);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 5);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("FILE Directive") {
    auto& text = "`__FILE__";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "source");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("FILE Directive (include+nesting)") {
    // file_uses_defn.svh includes file_defn.svh which has
    // `define FOO `__FILE__
    // and file_uses_defn.svh then has `FOO; that should expand to file_defn.svh
    // but when we expand FOO here, it shouldn't
    auto& text = "`include \"file_uses_defn.svh\"\n"
                 "`BAR";

    diagnostics.clear();

    SourceManager sourceManager;
    setupSourceManager(sourceManager);

    Preprocessor preprocessor(sourceManager, alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);

    std::string compare = fs::proximate(findTestDir() + "/file_uses_defn.svh").string();

    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == compare);

    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() != compare);

    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("FILE value stays valid after later `line directives") {
    auto& text = "`line 100 \"orig.v\" 0\n"
                 "`__FILE__\n"
                 "`line 3 \"a.v\" 0\n"
                 "`line 4 \"b.v\" 0\n"
                 "`line 5 \"c.v\" 0\n"
                 "`line 6 \"d.v\" 0\n"
                 "`line 7 \"e.v\" 0\n"
                 "`__FILE__";

    diagnostics.clear();

    SourceManager sourceManager;
    Preprocessor preprocessor(sourceManager, alloc, diagnostics);
    preprocessor.pushSource(text);

    Token first = preprocessor.next();
    REQUIRE(first.kind == TokenKind::StringLiteral);

    Token second = preprocessor.next();
    REQUIRE(second.kind == TokenKind::StringLiteral);

    CHECK(first.valueText() == "orig.v");
    CHECK(second.valueText() == "e.v");
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("`line + FILE + LINE Directive") {
    auto& text = "`line 6 \"other.sv\" 0\n"
                 "`__LINE__\n"
                 "`include \"file_uses_defn.svh\"\n"
                 "`__FILE__";

    diagnostics.clear();

    SourceManager sourceManager;
    setupSourceManager(sourceManager);

    Preprocessor preprocessor(sourceManager, alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 6);

    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    std::string compare = fs::proximate(findTestDir() + "/file_uses_defn.svh").string();
    CHECK(token.valueText() == compare);

    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "other.sv");

    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("FILE Directive under a macro prefix mapping") {
    fs::path testDir = fs::weakly_canonical(findTestDir());
    std::string text = "`include \"file_uses_defn.svh\"\n"
                       "`line 1 \"" +
                       (testDir / "nested" / "deeper.sv").generic_string() +
                       "\" 0\n"
                       "`__FILE__\n"
                       "`line 1 \"/elsewhere/other.sv\" 0\n"
                       "`__FILE__\n"
                       "`line 1 \"relative.sv\" 0\n"
                       "`__FILE__\n";

    diagnostics.clear();

    SourceManager sourceManager;
    setupSourceManager(sourceManager);
    sourceManager.addMacroPrefixMapping(fs::proximate(testDir), "lib");
    sourceManager.addMacroPrefixMapping(testDir / "nested", "inner");
    sourceManager.addMacroPrefixMapping(testDir / "nest", "partial");
    sourceManager.addMacroPrefixMapping(testDir / "test.sv", "only.sv");

    Preprocessor preprocessor(sourceManager, alloc, diagnostics);
    preprocessor.pushSource(text);

    // An included file is named by its full path under the mapping that matches it,
    // even when the mapping was given as a relative path. Diagnostics still use the
    // file's own name.
    Token token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == (fs::path("lib") / "file_uses_defn.svh").string());
    CHECK(sourceManager.getFileName(token.location()) ==
          fs::proximate(testDir / "file_uses_defn.svh").string());

    // The mapping with the most path components wins, and a prefix only matches
    // whole components.
    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == (fs::path("inner") / "deeper.sv").string());

    // A name that no mapping matches keeps the name diagnostics use.
    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() ==
          fs::path("/elsewhere/other.sv").lexically_proximate(fs::current_path()).string());

    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "relative.sv");

    // A mapping can name a whole file.
    auto buffer = sourceManager.readSource(fs::proximate(testDir / "test.sv"), nullptr);
    REQUIRE(buffer);
    CHECK(sourceManager.getPathForFileMacro(SourceLocation(buffer->id, 0)) == "only.sv");

    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Invalid `line directive") {
    auto& text = "`line 6 \"other.sv\" 4";
    preprocess(text);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::InvalidLineDirectiveLevel);
}

TEST_CASE("`line directive split across lines") {
    // Directives have to be on one line unless specified otherwise [22.2].
    auto& text = R"(
`line
3 "a.sv" 0
`line 5
  "b.sv" 0
`line 7 "c.sv" 0
)";
    preprocess(text);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::LineDirectiveMultiline);
    CHECK(diagnostics[1].code == diag::LineDirectiveMultiline);
}

TEST_CASE("Directive in the middle of another directive") {
    // A directive can't appear in the middle of another one, though a macro
    // usage can, and a directive can follow a complete one on the same line [22.2].
    auto& text = R"(
`timescale 1ns `resetall / 1ps
`default_nettype `celldefine wire
`define UNIT 1ns
`timescale `UNIT / 1ps
`timescale 1ns/1ps `resetall
`default_nettype wire `celldefine
`endcelldefine `resetall
`define A
`ifdef A `resetall `endif
`ifndef A `resetall `else `celldefine `endif
`undef A `undefineall
`begin_keywords "1800-2017" `end_keywords
)";
    preprocess(text);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::NestedDirective);
    CHECK(diagnostics[1].code == diag::NestedDirective);
}

TEST_CASE("Escaped identifier as a macro formal argument name") {
    // Formal argument names must be simple identifiers [22.5.1], though the
    // macro name itself can be escaped.
    auto& text = R"(
`define F(\a , b) \a b
`define \G (a) a
`F(1, 2) `G(3)
)";
    std::string result = preprocess(text);
    CHECK(result.find("1 2") != std::string::npos);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::EscapedMacroFormalArg);
}

TEST_CASE("Missing `end_keywords directive") {
    // `begin_keywords and `end_keywords must be used in pairs [22.14].
    auto& text = R"(
`begin_keywords "1800-2017"
`begin_keywords "1364-2005"
`end_keywords
`begin_keywords "1800-2009"
`end_keywords
)";
    preprocess(text);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::MissingEndKeywordsDirective);
    CHECK(diagnostics[0].location.offset() == std::string_view(text).find("`begin_keywords"));
}

TEST_CASE("Matched `begin_keywords directives") {
    auto& text = R"(
`begin_keywords "1800-2017"
`begin_keywords "1364-2005"
`end_keywords
`end_keywords
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Coverage macros") {
    PreprocessorOptions ppOptions;
    Bag options;
    options.set(ppOptions);
    Preprocessor pp(getSourceManager(), alloc, diagnostics, options);

    CHECK(pp.isDefined("SV_COV_START"));
    CHECK(pp.isDefined("SV_COV_STOP"));
    CHECK(pp.isDefined("SV_COV_RESET"));
    CHECK(pp.isDefined("SV_COV_CHECK"));
    CHECK(pp.isDefined("SV_COV_MODULE"));
    CHECK(pp.isDefined("SV_COV_HIER"));
    CHECK(pp.isDefined("SV_COV_ASSERTION"));
    CHECK(pp.isDefined("SV_COV_FSM_STATE"));
    CHECK(pp.isDefined("SV_COV_STATEMENT"));
    CHECK(pp.isDefined("SV_COV_TOGGLE"));
    CHECK(pp.isDefined("SV_COV_OVERFLOW"));
    CHECK(pp.isDefined("SV_COV_ERROR"));
    CHECK(pp.isDefined("SV_COV_NOCOV"));
    CHECK(pp.isDefined("SV_COV_OK"));
    CHECK(pp.isDefined("SV_COV_PARTIAL"));

    auto& text = "`SV_COV_OK\n";
    Token token = lexToken(text);
    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("undef Directive") {
    auto& text = "`define FOO 45\n"
                 "`undef FOO\n"
                 "`FOO";
    Token token = lexToken(text);

    // The macro doesn't expand at all, so we go to end of file,
    // and there should be the error from the attempted expansion
    REQUIRE(token.kind == TokenKind::EndOfFile);
    CHECK(!diagnostics.empty());
}

TEST_CASE("undef Directive 2") {
    auto& text = "`define FOO 45\n"
                 "`FOO\n"
                 "`undef FOO\n";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::IntegerLiteral);
    CHECK(token.intValue() == 45);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("undefineall") {
    auto& text = "`define FOO 45\n"
                 "`undefineall\n"
                 "`FOO";
    Token token = lexToken(text);

    REQUIRE(token.kind == TokenKind::EndOfFile);
    CHECK(!diagnostics.empty());
}

TEST_CASE("begin_keywords") {
    auto& text = "`begin_keywords \"1364-1995\"\n"
                 "soft\n"
                 "`end_keywords\n"
                 "soft";
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);

    REQUIRE(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "soft");

    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::SoftKeyword);

    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("begin_keywords (nested)") {
    auto& text = "`begin_keywords \"1800-2023\"\n"
                 "`begin_keywords \"1800-2005\"\n"
                 "`begin_keywords \"1364-2001\"\n"
                 "uwire\n"
                 "`end_keywords\n"
                 "uwire\n"
                 "`end_keywords\n"
                 "`end_keywords\n";
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);

    REQUIRE(token.kind == TokenKind::Identifier);
    CHECK(token.valueText() == "uwire");

    token = preprocessor.next();
    REQUIRE(token.kind == TokenKind::UWireKeyword);

    CHECK_DIAGNOSTICS_EMPTY;
}

std::optional<TimeScale> lexTimeScale(std::string_view text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);
    return preprocessor.getTimeScale();
}

TEST_CASE("timescale directive") {
    auto ts = lexTimeScale("`timescale 10 ns / 1 fs");
    CHECK_DIAGNOSTICS_EMPTY;
    REQUIRE(ts.has_value());
    CHECK(ts->base.magnitude == TimeScaleMagnitude::Ten);
    CHECK(ts->base.unit == TimeUnit::Nanoseconds);
    CHECK(ts->precision.magnitude == TimeScaleMagnitude::One);
    CHECK(ts->precision.unit == TimeUnit::Femtoseconds);

    ts = lexTimeScale("`timescale 100 s / 10ms");
    CHECK_DIAGNOSTICS_EMPTY;
    REQUIRE(ts.has_value());
    CHECK(ts->base.magnitude == TimeScaleMagnitude::Hundred);
    CHECK(ts->base.unit == TimeUnit::Seconds);
    CHECK(ts->precision.magnitude == TimeScaleMagnitude::Ten);
    CHECK(ts->precision.unit == TimeUnit::Milliseconds);

    ts = lexTimeScale("`timescale 1us/1ps");
    CHECK_DIAGNOSTICS_EMPTY;
    REQUIRE(ts.has_value());
    CHECK(ts->base.magnitude == TimeScaleMagnitude::One);
    CHECK(ts->base.unit == TimeUnit::Microseconds);
    CHECK(ts->precision.magnitude == TimeScaleMagnitude::One);
    CHECK(ts->precision.unit == TimeUnit::Picoseconds);

    lexTimeScale("`timescale 10fs / 100fs");
    CHECK(!diagnostics.empty());

    lexTimeScale("`timescale 10fs 100ns");
    CHECK(!diagnostics.empty());

    lexTimeScale("`timescale 1fs / 10us");
    CHECK(!diagnostics.empty());

    lexTimeScale("`timescale 1 bs / 2fs");
    CHECK(!diagnostics.empty());

    lexTimeScale("`timescale 1.2fs / 1fs");
    CHECK(!diagnostics.empty());

    lexTimeScale("`timescale 1");
    CHECK(!diagnostics.empty());
}

TokenKind lexDefaultNetType(std::string_view text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);
    return preprocessor.getDefaultNetType();
}

TEST_CASE("default_nettype directive") {
    CHECK(lexDefaultNetType("`default_nettype wire") == TokenKind::WireKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype uwire") == TokenKind::UWireKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype wand") == TokenKind::WAndKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype wor") == TokenKind::WOrKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype tri") == TokenKind::TriKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype tri0") == TokenKind::Tri0Keyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype tri1") == TokenKind::Tri1Keyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype triand") == TokenKind::TriAndKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype trior") == TokenKind::TriOrKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype trireg") == TokenKind::TriRegKeyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexDefaultNetType("`default_nettype none") == TokenKind::Unknown);
    CHECK_DIAGNOSTICS_EMPTY;

    CHECK(lexDefaultNetType("`default_nettype foo") == TokenKind::WireKeyword);
    CHECK(!diagnostics.empty());
    CHECK(lexDefaultNetType("`default_nettype module") == TokenKind::WireKeyword);
    CHECK(!diagnostics.empty());
}

TokenKind lexUnconnectedDrive(std::string_view text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);
    return preprocessor.getUnconnectedDrive();
}

TEST_CASE("unconnected_drive directive") {
    CHECK(lexUnconnectedDrive("`unconnected_drive pull0") == TokenKind::Pull0Keyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexUnconnectedDrive("`unconnected_drive pull1") == TokenKind::Pull1Keyword);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(lexUnconnectedDrive("`nounconnected_drive") == TokenKind::Unknown);
    CHECK_DIAGNOSTICS_EMPTY;

    CHECK(lexUnconnectedDrive("`unconnected_drive asdf") == TokenKind::Unknown);
    CHECK(!diagnostics.empty());
}

bool lexCellDefine(std::string_view text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);
    return preprocessor.getCellDefine();
}

TEST_CASE("celldefine directive") {
    CHECK(lexCellDefine("`celldefine") == true);
    CHECK_DIAGNOSTICS_EMPTY;

    CHECK(lexCellDefine("`celldefine\n`endcelldefine") == false);
    CHECK_DIAGNOSTICS_EMPTY;

    CHECK(lexCellDefine("`endcelldefine") == false);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("macro-defined include file") {
    auto& text = "`define FILE <include.svh>\n"
                 "`include `FILE";
    Token token = lexToken(text);

    CHECK(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "test string");
    CHECK_DIAGNOSTICS_EMPTY;

    auto& text2 = "`define FILE \"include.svh\"\n"
                  "`include `FILE";
    token = lexToken(text2);

    CHECK(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "test string");
    CHECK_DIAGNOSTICS_EMPTY;

    auto& text3 = "`define FILE(arg) `\"arg`\"\n"
                  "`include `FILE(include.svh)";
    token = lexToken(text3);

    CHECK(token.kind == TokenKind::StringLiteral);
    CHECK(token.valueText() == "test string");
    CHECK_DIAGNOSTICS_EMPTY;

    auto& text4 = "`define FILE <includesh\n"
                  "`include `FILE";
    token = lexToken(text4);

    CHECK(!diagnostics.empty());
}

TEST_CASE("Preprocessor API") {
    PreprocessorOptions ppOptions;
    ppOptions.predefines.emplace_back("BAZ=4");
    ppOptions.predefines.emplace_back("BUZ");
    ppOptions.undefines.emplace_back("BUZ");

    Bag options;
    options.set(ppOptions);

    Preprocessor pp(getSourceManager(), alloc, diagnostics, options);
    CHECK(!pp.isDefined("FOO"));
    CHECK(pp.isDefined("__LINE__"));
    CHECK(!pp.undefine("FOO"));

    pp.predefine("FOO 1 2");
    CHECK(pp.isDefined("FOO"));
    CHECK(pp.undefine("FOO"));
    CHECK(!pp.isDefined("FOO"));
    CHECK(pp.isDefined("BAZ"));
    CHECK(!pp.isDefined("BUZ"));

    pp.setKeywordVersion(KeywordVersion::v1364_2001);
    CHECK(pp.getDefinedMacros().size() == 19);
}

TEST_CASE("Command-line defines priority over `define") {
    PreprocessorOptions ppOptions;
    ppOptions.predefines.emplace_back("A=2");
    ppOptions.predefines.emplace_back("B=2");
    ppOptions.predefines.emplace_back("C=2");

    Bag options;
    options.set(ppOptions);

    auto& text = R"(
`define A 1
`undef B
`undef C
`define C 1
)";
    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics, options);
    preprocessor.pushSource(text);

    while (true) {
        Token token = preprocessor.next();
        if (token.kind == TokenKind::EndOfFile)
            break;
    }

    CHECK(!preprocessor.isDefined("B"));
    CHECK(preprocessor.isDefined("A"));
    CHECK(preprocessor.isDefined("C"));
    for (auto macro : preprocessor.getDefinedMacros()) {
        if (macro->name.toString() == "A")
            CHECK(macro->body[0].toString() == "2");
        if (macro->name.toString() == "C")
            CHECK(macro->body[0].toString() == "1");
    }
}

TEST_CASE("Coverage control macros can be redefined and undefined") {
    auto& text = R"(
`define SV_COV_START 0
`undef SV_COV_OK
`ifdef SV_COV_OK
bad
`endif
`SV_COV_START
)";

    std::string result = preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
    CHECK(result.find("bad") == std::string::npos);
    CHECK(result.find("0") != std::string::npos);
}

TEST_CASE("Undef builtin") {
    auto& text = R"(
`undef __slang__
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::UndefineBuiltinDirective);
}

TEST_CASE("Trying to redefine directive") {
    auto& text = R"(
`define timescale
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::InvalidMacroName);
}

TEST_CASE("Trying to redefine built-in macro") {
    auto& text = R"(
`define __slang__
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::InvalidMacroName);
}

TEST_CASE("Bad define directive") {
    auto& text = R"(
`define
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedIdentifier);
}

TEST_CASE("Redefine macro -- same body") {
    auto& text = R"(
`define FOO(x, y     = 1+1) asdf bar   baz
`define FOO(x, y     = 1+1) asdf bar   baz
)";

    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Redefine macro -- different bodies") {
    auto& text = R"(
`define FOO(x, y     = 1+1) asdf bar   baz
`define FOO(x, y     = 1   +1) asdf bar   baz
`define FOO(x, y     = 1   +1) asdf bar baz
`define FOO(x, y     = 1   +1) asdf bzr baz
`define FOO(x, y     = 1   +1) asdf baz
`define FOO(x, z, y     = 1   +1) asdf baz
`define FOO(x, z, y) asdf baz
`define FOO(x, z, y) asdf /**/ baz
`define FOO(x, z, b) asdf /**/ baz
`define FOO asdf /**/ baz
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 9);
    for (int i = 0; i < 9; i++) {
        CHECK(diagnostics[i].code == diag::RedefiningMacro);
    }
}

TEST_CASE("Macro stringify missing quote") {
    auto& text = R"(
`define FOO(a) `" a + b
`FOO(1)
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedMacroStringifyEnd);
}

TEST_CASE("Pragma expressions") {
    auto& text = R"(
`pragma foo
`pragma bar asdf
`pragma bar 32 'd 1
`pragma bar 3.14159, foo=6.28
`pragma bar asdf='h ff, blah=2, foo="asdf", begin, bar=end
`pragma bar "asdf", (asdf, /* stuff */ "asdf", asdf="asdf")
`pragma reset protect
`pragma resetall
)";

    std::string result = preprocess(text);
    CHECK(result == "\n");

    for (auto& diag : diagnostics)
        CHECK(diag.code == diag::UnknownPragma);
}

TEST_CASE("Pragma expressions -- errors") {
    auto& text = R"(
`pragma
    foo

`pragma bar asdf=
    "asdf"

`pragma bar [

`pragma bar "asdf", (asdf, "asdf", asdf=[)
`pragma bar "asdf", (asdf, "asdf" asdf)
`pragma bar "asdf", (asdf, "asdf",
`pragma bar "asdf", (asdf, "asdf"
    )

`pragma bar 'h 3e+2
`pragma /* asdf
*/ asdf

`pragma reset (asdf, asdf), foo
`pragma resetall asdf, asdf
`pragma once asdf
)";

    preprocess(text);

    std::string result = "\n" + reportGlobalDiags();
    CHECK(result == R"(
source:2:8: error: expected pragma name
`pragma
       ^
source:5:18: error: expected pragma expression
`pragma bar asdf=
                 ^
source:8:13: error: expected pragma expression
`pragma bar [
            ^
source:10:41: error: expected pragma expression
`pragma bar "asdf", (asdf, "asdf", asdf=[)
                                        ^
source:11:34: error: expected ','
`pragma bar "asdf", (asdf, "asdf" asdf)
                                 ^
source:11:9: warning: unknown pragma 'bar' [-Wunknown-pragma]
`pragma bar "asdf", (asdf, "asdf" asdf)
        ^~~
source:12:35: error: expected ')'
`pragma bar "asdf", (asdf, "asdf",
                                  ^
source:13:34: error: expected ')'
`pragma bar "asdf", (asdf, "asdf"
                                 ^
source:16:18: error: expected pragma expression
`pragma bar 'h 3e+2
                 ^
source:16:9: warning: unknown pragma 'bar' [-Wunknown-pragma]
`pragma bar 'h 3e+2
        ^~~
source:17:8: error: expected pragma name
`pragma /* asdf
       ^
source:20:15: error: expected pragma name
`pragma reset (asdf, asdf), foo
              ^~~~~~~~~~~~
source:20:29: warning: unknown pragma 'foo' [-Wunknown-pragma]
`pragma reset (asdf, asdf), foo
                            ^~~
source:21:18: warning: too many arguments provided for pragma 'resetall' [-Wextra-pragma-args]
`pragma resetall asdf, asdf
                 ^
source:22:14: warning: too many arguments provided for pragma 'once' [-Wextra-pragma-args]
`pragma once asdf
             ^
)");
}

TEST_CASE("Pragma diagnostic errors") {
    auto& text = R"(
`pragma diagnostic
`pragma diagnostic foo
`pragma diagnostic 3'd3
`pragma diagnostic foo=3'd3
`pragma diagnostic ignore=3'd3
`pragma diagnostic ignore=foo
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 6);
    CHECK(diagnostics[0].code == diag::ExpectedDiagPragmaArg);
    CHECK(diagnostics[1].code == diag::UnknownDiagPragmaArg);
    CHECK(diagnostics[2].code == diag::ExpectedDiagPragmaArg);
    CHECK(diagnostics[3].code == diag::ExpectedDiagPragmaLevel);
    CHECK(diagnostics[4].code == diag::ExpectedDiagPragmaArg);
    CHECK(diagnostics[5].code == diag::ExpectedDiagPragmaArg);
}

TEST_CASE("Unknown function-like macro") {
    auto& text = R"(
`FOO(a, b)
bar
)";

    std::string result = preprocess(text);
    CHECK(result == "\nbar\n");
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::UnknownDirective);
}

TEST_CASE("celldefine check") {
    auto& text = R"(
`celldefine
module m;
endmodule
`endcelldefine
)";

    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Non-macro replacement with backtick -- crash regress") {
    auto& text = R"(
`define FOO(a = `BAR) `a
`define BAR ,
`FOO(`BAR)
)";

    std::string result = preprocess(text);
    CHECK(result == "\n,\n");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::MisplacedDirectiveChar);
}

TEST_CASE("Macro concat -- whitespace bug") {
    // Testing a regression:
    // This used to result in "xport_width" instead of "x port_width"
    auto& text = R"(
`define A(a) ``a``_width
`define B(b) b `A(``port``)
`B(x)
)";

    std::string result = preprocess(text);
    CHECK(result == "\nx port_width\n");
}

TEST_CASE("Macro concat into block comment") {
    // This is a silly thing that other tools support and real code in the wild
    // takes advantage of, so we must support it as well.
    auto& text = R"(
`define FFSR(__q, __d, __reset_value, __clk, __reset_clk) \
  `ifndef FOOBAR                                          \
  /``* synopsys sync_set_reset `"__reset_clk`" *``/       \
    `endif                                                \
  always_ff @(posedge (__clk)) begin                      \
    __q <= (__reset_clk) ? (__reset_value) : (__d);       \
  end

module m;
  logic q, d, clk, rst;
  `FFSR(q, d, 0, clk, rst)
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module m;
  logic q, d, clk, rst;


  /* synopsys sync_set_reset "rst" */

  always_ff @(posedge (clk)) begin
    q <= (rst) ? (0) : (d);
  end
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Macro concat into block comment -- missing terminator") {
    auto& text = R"(
`define FFSR(__q, __d, __reset_value, __clk, __reset_clk) \
  `ifndef FOOBAR                                          \
  /``* synopsys sync_set_reset `"__reset_clk`".           \
    `endif                                                \
  always_ff @(posedge (__clk)) begin                      \
    __q <= (__reset_clk) ? (__reset_value) : (__d);       \
  end

module m;
  logic q, d, clk, rst;
  `FFSR(q, d, 0, clk, rst)
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module m;
  logic q, d, clk, rst;


endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ExpectedMacroCommentEnd);
    CHECK(diags[1].code == diag::MissingEndIfDirective);
}

TEST_CASE("Macro concat into line comment") {
    auto& text = R"(
`define M /``/metacomment \
  /*foo*/ /``/ baz
`M

module m;
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
//metacomment
  /*foo*/ // baz
module m;
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Escaped macro with arguments") {
    auto& text = R"(
`define \quote (x)  `"`\`"x`\`"`"
module m;
  initial begin
    $display(`quote(text));
    $display(`\quote (text));
  end
endmodule
)";

    auto& expected = R"(
module m;
  initial begin
    $display("\"text\"");
    $display("\"text\"");
  end
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro named with keyword") {
    auto& text = R"(
`define const const
`const
)";

    auto& expected = R"(
const
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Preproc stringify assertion regress GH #451") {
    auto& text = R"(
`define FOO (* instance_name = `"\inst_``NAME`" *)
`FOO
)";

    // Just test that no assert is hit.
    preprocess(text);
}

TEST_CASE("Macro inside an escaped identifier") {
    auto& text = R"(
`define MAKE_INST(NAME, SIG) \
    (* instance_name = `"inst_``NAME`" *) \
    mod \inst_``NAME (.sig(SIG));

module mod(input logic sig);
endmodule
module top;
    logic sig1, sig2;
    `MAKE_INST(A, sig1)
    `MAKE_INST(B, sig2)
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module mod(input logic sig);
endmodule
module top;
    logic sig1, sig2;

    (* instance_name = "inst_A" *)
    mod \inst_A  (.sig(sig1));

    (* instance_name = "inst_B" *)
    mod \inst_B  (.sig(sig2));
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Nested macro arg escaped identifier") {
    auto& text = R"(
`define FOO(a, b) a: b
`define BAR(a, b) `FOO(\asdf_``a , b)

module m;
    initial begin
        int i;
        `BAR([k]123, i++);
    end
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module m;
    initial begin
        int i;
        \asdf_[k]123 : i++;
    end
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Macro arg concat with multiple adjacent tokens") {
    auto& text = R"(
`define MACRO(ARG) \
    if (PARAM == 0) begin: size``ARG \
        assign var_``ARG = 1'b1; \
    end
module top #(
    int unsigned PARAM = 0
) ();
    logic var_4K;
    `MACRO(4K)
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module top #(
    int unsigned PARAM = 0
) ();
    logic var_4K;

    if (PARAM == 0) begin: size4K
        assign var_4K = 1'b1;
    end
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Macro defining new macro with newlines") {
    auto& text = R"(
`define FOO(x, y) \
    `ifndef x \
        `define x (y) \
    `endif

`FOO(baz,
    1 ?
        0 :
        1)

module m;
    int i = `baz;
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(



module m;
    int i = (1 ?
        0 :
        1);
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    // The expanded definition has to print back out with valid line continuations.
    auto printed = SyntaxPrinter(tree->sourceManager())
                       .setIncludeDirectives(true)
                       .setExpandMacros(true)
                       .print(*tree)
                       .str();
    CHECK(contains(printed, "`define baz (1 ?\\\n        0 :\\\n        1)"));

    // Usages are printed already expanded, so add one that uses the printed definition.
    auto reparsed = SyntaxTree::fromText(printed + "\nmodule n;\n    int j = `baz;\nendmodule\n");
    Compilation reparsedCompilation;
    reparsedCompilation.addSyntaxTree(reparsed);
    CHECK(reparsedCompilation.getAllDiagnostics().empty());
}

TEST_CASE("Macro defining new macro from argument with continued macro") {
    auto& text = R"(
`define MK(name, body) `define name body
`define TWO 1 +\
    1
`MK(A,
    `TWO +
    2)
)";

    auto tree = SyntaxTree::fromText(text);
    CHECK(tree->diagnostics().empty());

    auto printed = SyntaxPrinter(tree->sourceManager())
                       .setIncludeDirectives(true)
                       .setExpandMacros(true)
                       .print(*tree)
                       .str();
    CHECK(contains(printed, "`define A 1 +\\\n    1 +\\\n    2"));

    auto reparsed = SyntaxTree::fromText(printed + "\nmodule m;\n    int i = `A;\nendmodule\n");
    Compilation compilation;
    compilation.addSyntaxTree(reparsed);
    CHECK(compilation.getAllDiagnostics().empty());
}

TEST_CASE("Macro stringification with quotes regress") {
    auto& text = R"(
`define FOO(x) if (!(x)) $error("asdf '%s'", `"x`")

module m;
    parameter foo = "bar";
    `FOO(foo == "bar");
endmodule
)";

    std::string_view expected = R"a(
module m;
    parameter foo = "bar";
    if (!(foo == "bar")) $error("asdf '%s'", "foo == \"bar\"");
endmodule
)a";

    std::string result = preprocess(text);
    CHECK(result == expected);

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Single preproc token diag location regress") {
    auto tree = SyntaxTree::fromFileInMemory("`SV_COV_OK"sv, SyntaxTree::getDefaultSourceManager());
    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    report(diags);

    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ExpectedMember);
}

TEST_CASE("Include file name with missing closing quote keeps its last char") {
    auto& text = "`include \"no_such_file.svh\n";

    preprocess(text);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::ExpectedClosingQuote);
    CHECK(diagnostics[1].code == diag::CouldNotOpenIncludeFile);
    REQUIRE(!diagnostics[1].args.empty());
    CHECK(std::get<std::string>(diagnostics[1].args[0]) == "no_such_file.svh");
}

TEST_CASE("Include and line directive file names that can't be paths") {
    // The raw bytes reach the include names as written; the `line name gets
    // its byte through an octal escape.
    auto& text = "`include \"\xff.svh\"\n"
                 "`include <a\xc3"
                 "b.svh>\n"
                 "`line 5 \"\\377.sv\" 0\n"
                 "`__LINE__\n";

    auto result = preprocess(text);
    auto count = [](DiagCode code) {
        return std::ranges::count_if(diagnostics, [&](auto& d) { return d.code == code; });
    };

#if defined(_WIN32)
    // Rejected before any path conversion, and the `line directive is
    // skipped, so the line after it keeps its own number.
    CHECK(result.ends_with("\n4\n"));
    CHECK(count(diag::InvalidFileNameEncoding) == 3);
    CHECK(count(diag::CouldNotOpenIncludeFile) == 0);
#else
    // Paths are plain bytes here, so the names are used as written.
    CHECK(result.ends_with("\n5\n"));
    CHECK(count(diag::InvalidFileNameEncoding) == 0);
    CHECK(count(diag::CouldNotOpenIncludeFile) == 2);
#endif
}

TEST_CASE("Preprocessor max include depth regress GH #600") {
    auto& text = R"(
`include "local.svh"
)";

    PreprocessorOptions ppOptions;
    ppOptions.maxIncludeDepth = 1;

    preprocess(text, Bag(ppOptions));
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Pragma protect error handling") {
    auto& text = R"(
`pragma protect
`pragma protect (a=1)
`pragma protect "foo"
`pragma protect foo=(1, 2, 3)
`pragma protect author=1
`pragma protect runtime_license
`pragma protect runtime_license=(8'd4)
`pragma protect runtime_license=(8'd4, library=foo, foo=bar, match=(1,2))
`pragma protect viewport
`pragma protect viewport=(1, 2)
`pragma protect viewport=(foo=1, bar=2)
`pragma protect viewport=(object=1, access=2)
`pragma protect viewport=(object="hello", access="world")
`pragma protect begin=1
`pragma protect begin
`pragma protect end
`pragma protect end
`pragma protect end
`pragma protect end_protected
`pragma protect encoding=1
`pragma protect encoding=(1, foo=bar, enctype="blah", line_length=32'dx, bytes=9e99)
`pragma protect encoding=32'd
`pragma protect begin_protected, /
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 27);
    CHECK(diagnostics[0].code == diag::ExpectedProtectKeyword);
    CHECK(diagnostics[1].code == diag::ExpectedProtectKeyword);
    CHECK(diagnostics[2].code == diag::ExpectedProtectKeyword);
    CHECK(diagnostics[3].code == diag::UnknownProtectKeyword);
    CHECK(diagnostics[4].code == diag::ExpectedProtectArg);
    CHECK(diagnostics[5].code == diag::ProtectArgList);
    CHECK(diagnostics[6].code == diag::ProtectArgList);
    CHECK(diagnostics[7].code == diag::ProtectArgList);
    CHECK(diagnostics[8].code == diag::ExpectedProtectArg);
    CHECK(diagnostics[9].code == diag::UnknownProtectOption);
    CHECK(diagnostics[10].code == diag::InvalidPragmaNumber);
    CHECK(diagnostics[11].code == diag::InvalidPragmaViewport);
    CHECK(diagnostics[12].code == diag::InvalidPragmaViewport);
    CHECK(diagnostics[13].code == diag::InvalidPragmaViewport);
    CHECK(diagnostics[14].code == diag::InvalidPragmaViewport);
    CHECK(diagnostics[15].code == diag::ExtraPragmaArgs);
    CHECK(diagnostics[16].code == diag::NestedProtectBegin);
    CHECK(diagnostics[17].code == diag::ExtraProtectEnd);
    CHECK(diagnostics[18].code == diag::ExtraProtectEnd);
    CHECK(diagnostics[19].code == diag::ProtectArgList);
    CHECK(diagnostics[20].code == diag::ProtectArgList);
    CHECK(diagnostics[21].code == diag::UnknownProtectOption);
    CHECK(diagnostics[22].code == diag::UnknownProtectEncoding);
    CHECK(diagnostics[23].code == diag::InvalidPragmaNumber);
    CHECK(diagnostics[24].code == diag::ExpectedVectorDigits);
    CHECK(diagnostics[25].code == diag::ProtectArgList);
    CHECK(diagnostics[26].code == diag::ExpectedPragmaExpression);
}

TEST_CASE("Pragma protect with multiline macro expansion") {
    auto& text = R"(
`define PROTECT(x) `pragma protect x \
    author="jghkj"

`PROTECT(data_block)
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 3);
    CHECK(diagnostics[0].code == diag::MacroTokensAfterPragmaProtect);
    CHECK(diagnostics[1].code == diag::RawProtectEOF);
    CHECK(diagnostics[2].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect raw encoding block") {
    auto text = "`pragma protect encoding=(enctype=\"raw\", line_length=76, bytes=10), key_block\n"
                "\0\\\"asdf\r\n"
                "89.\n"
                "hello"s;

    auto result = preprocess(text);
    CHECK(result == "\nhello");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect raw encoding key") {
    auto text = "`pragma protect encoding=(enctype=\"raw\"), data_public_key\n"
                "\0\\\"asdf\r\n"
                "hello"s;

    auto result = preprocess(text);
    CHECK(result == "\r\nhello");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect raw encoding guess ending") {
    auto text = "`pragma protect begin_protected\n"
                "`pragma protect encoding=(enctype=\"raw\"), key_block\n"
                "\0\\\"asdf\r\n"
                "89`pra.\n"
                "`pragma protect end_protected\n"
                "hello"s;

    auto result = preprocess(text);
    CHECK(result == "\nhello");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect uuencode") {
    auto& text = R"(
`pragma protect encoding=(enctype="uuencode", bytes=9), data_block
&ABCD1234
`
#FGHJ
hello)";

    auto result = preprocess(text);
    CHECK(result == "\nhello");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect base64") {
    auto& text = R"(
`pragma protect encoding=(enctype="base64", bytes=7), data_block
ABCD1234
FG==
hello)";

    auto result = preprocess(text);
    CHECK(result == "\nhello");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect quoted-printable") {
    auto& text = "`pragma protect encoding=(enctype=\"quoted-printable\", bytes=20), data_block\r\n"
                 "ABCD1234 =21=00 =\r\n"
                 "ABCD\r\n"
                 "AB\r\n"
                 "hello";

    auto result = preprocess(text);
    CHECK(result == "\r\nhello");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect uuencode errors") {
    auto& text = R"(
`pragma protect begin_protected
`pragma protect encoding=(enctype="uuencode", bytes=7), data_block
ABCD!sdf
`pragma protect end_protected
`pragma protect data_block
qqq
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 4);
    CHECK(diagnostics[0].code == diag::InvalidEncodingByte);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
    CHECK(diagnostics[2].code == diag::InvalidEncodingByte);
    CHECK(diagnostics[3].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect base64 errors") {
    auto& text = R"(
`pragma protect encoding=(enctype="base64", bytes=7), data_block  /* asdf */ //asdf
ABCD!sdf
hello)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::InvalidEncodingByte);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect quoted-printable errors") {
    auto& text =
        "`pragma protect encoding=(enctype=\"quoted-printable\", bytes=14), data_public_key\n"
        "ABCD!sdf\x04 asdf\n"
        "`pragma protect data_block\n"
        "=q";

    preprocess(text);

    REQUIRE(diagnostics.size() == 4);
    CHECK(diagnostics[0].code == diag::InvalidEncodingByte);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
    CHECK(diagnostics[2].code == diag::InvalidEncodingByte);
    CHECK(diagnostics[3].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect wrong block byte count") {
    auto& text = R"(
`pragma protect encoding=(enctype="base64", bytes=7), data_block
ABCD0123ABCD
hello)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::ProtectEncodingBytes);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect wrong line byte count") {
    auto& text = R"(
`pragma protect encoding=(enctype="raw", bytes=7), data_public_key
ABCD0123ABCD
hello)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::ProtectEncodingBytes);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect LRM example") {
    auto& text = R"(
module secret (a, b);
   input a;
   output b;

`pragma protect encoding=(enctype="raw")
`pragma protect data_method="x-caesar", data_keyname="rot13", begin_protected
`pragma protect encoding=(enctype="raw", bytes=192), data_block
`centzn cebgrpg ehagvzr_yvprafr=(yvoenel="yvp.fb",srngher="ehaFrperg",ragel="pux",zngpu=42)
   ert o;

   vavgvny
      ortva
         o = 0;
      raq

   nyjnlf
      ortva
         #5 o = n;
      raq
`pragma protect end_protected
`pragma reset protect
`pragma protect reset

endmodule // secret
)";

    auto result = preprocess(text);
    CHECK(result == R"(
module secret (a, b);
   input a;
   output b;
endmodule // secret
)");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Unknown directive or macro") {
    auto& text = R"(
`unknown_pragma
)";

    auto result = preprocess(text);
    CHECK(result == "\n");

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics.back().code == diag::UnknownDirective);
}

TEST_CASE("Unknown but ignored directive") {
    auto& text = R"(
`unknown_pragma xyz abc 123
)";
    PreprocessorOptions ppOptions;
    ppOptions.ignoreDirectives.emplace("unknown_pragma");

    auto result = preprocess(text, ppOptions);
    CHECK(result == "\n");
    CHECK(diagnostics.empty());

    auto tree = SyntaxTree::fromText(text, SyntaxTree::getDefaultSourceManager(), "source"sv, "",
                                     ppOptions);
    CHECK(SyntaxPrinter::printFile(*tree) == text);
}

TEST_CASE("Include with missing endif") {
    auto& text = R"(
`ifdef __slang__
module m;
endmodule
)";

    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics.back().code == diag::MissingEndIfDirective);
}

TEST_CASE("Spurious errors inside stringified macro expansion regression") {
    auto& text = R"(
`define FOO(x) `" x `"
`FOO('s)
`FOO(`)
`FOO(\ )
`FOO(`\ )
`FOO(3._e_)
)";

    auto& expected = R"(
" 's "
" ` "
" \ "
" `\ "
" 3._e_ "
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Invalid tokens still error after macro expansion") {
    auto& text = R"(
`define FOO(x) x
`FOO(`)
`FOO(\ )
`FOO(`\ )
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 3);
    CHECK(diagnostics[0].code == diag::MisplacedDirectiveChar);
    CHECK(diagnostics[1].code == diag::EscapedWhitespace);
    CHECK(diagnostics[2].code == diag::EscapedWhitespace);
}

TEST_CASE("Newline handling in macros with comments and triple quoted strings") {
    auto& text = R"(
`define var_nand(dly) nand #dly     // define a nand with variable delay
`var_nand(2) g121 (q21, n10, n11);

`define var_nand2(dly) nand          // define a nand with variable delay \
                                     /* this is a block comment
                                        embedded in a multi-line macro */ \
                           #dly      // this is the end of the macro definition
`var_nand2(2) g122 (q21, n10, n11);

`define var_nand3(dly) nand          /* this is a block comment
                                        embedded in a multi-line macro */ #dly
`var_nand3(2) g123 (q21, n10, n11);

module main;

`define TEST """
many
many
more
lines""" // end of macro

initial $display(`TEST);

endmodule
)";

    auto& expected = R"(
     // define a nand with variable delay
nand #2 g121 (q21, n10, n11);
      // this is the end of the macro definition
nand          // define a nand with variable delay \
                                     /* this is a block comment
                                        embedded in a multi-line macro */
                           #2 g122 (q21, n10, n11);
nand          /* this is a block comment
                                        embedded in a multi-line macro */ #2 g123 (q21, n10, n11);
module main;
 // end of macro
initial $display("""
many
many
more
lines""");
endmodule
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro triple quoted stringify") {
    auto& text = R"(
`define TEST(VAL) `"""line1\
line2 - VAL\
line3 - backslash\\\
line4`""" // end of macro

string s = `TEST(FOO);
)";

    auto& expected = R"(
 // end of macro
string s = """line1
line2 - FOO
line3 - backslash\\
line4""";
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Triple quoted string inside macro stringification") {
    auto& text = R"(
`define TEST `" """hello""" `"
`TEST
)";

    auto& expected = R"(
" \"\"\"hello\"\"\" "
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Escaped name at end of macro stringify is a continuation") {
    auto& text = R"(
`define TEST(VAL) `"asdf\\\
VAL`"
`TEST(FOO)

`define TEST2(VAL) \asdf\\\
    ,VAL
`TEST2(FOO)
)";

    auto& expected = R"(
"asdf\\FOO"
\asdf\\
    ,FOO
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Mismatch macro stringification delimiters") {
    auto& text = R"(
`define TEST(x) `""" x `" `"""
`TEST(foo)

`define TEST2(x) `" x `"""
`TEST2(bar)
)";

    auto& expected = R"(
""" foo `" """
" bar """
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Triple quoted macro stringification not allowed in 2017") {
    auto& text = R"(
`define TEST(x) `""" x `"""
`TEST(FOO)
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::WrongLanguageVersion);
}

TEST_CASE("Escaped identifier that turns into triple quoted macro stringification") {
    auto& text = R"(
`define TEST(x) `"""x\n`"""
`TEST(foo)
)";

    auto& expected = R"(
"""foo\n"""
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Conditional ifdef expression") {
    auto& text = R"(
`define A 0
`define B

`ifdef (!A)
TEST1
`endif
`ifdef (A && B)
TEST2
`endif
`ifdef (A && C)
TEST3
`elsif (!A || (!B))
TEST4
`else
TEST5
`endif
`ifdef (C -> A)
TEST6
`endif
`ifdef (C <-> A)
TEST7
`elsif (C <-> D)
TEST8
`endif
TEST9
)";

    auto& expected = R"(
TEST2
TEST5
TEST6
TEST8
TEST9
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Conditional ifdef expression precedence") {
    auto& text = R"(
`define A
`define B

`ifdef (C && A || B)
PREC1
`endif
`ifdef (A || C && B)
PREC2
`endif
`ifdef (A && B || C && B)
PREC3
`endif
)";

    auto& expected = R"(
PREC1
PREC2
PREC3
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Conditional ifdef expression nested negation") {
    auto& text = R"(
`define A

`ifdef (!!A)
NEG1
`endif
`ifdef (! !A)
NEG2
`endif
`ifdef (A && !!A)
NEG3
`endif
`ifdef (!!!A)
BAD1
`else
NEG4
`endif
`ifdef (!!C)
BAD2
`endif
)";

    auto& expected = R"(
NEG1
NEG2
NEG3
NEG4
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Conditional ifdef expression right-associativity") {
    auto& text = R"(
`define A

`ifdef (!A -> A -> B)
RIGHTASSOC1
`endif
)";

    auto& expected = R"(
RIGHTASSOC1
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Conditional ifdef expression followed by a directive on the same line") {
    // The directive after the expression is processed only if the branch is taken.
    auto& text = R"(
`define A
`define B
`define M macro_text
`ifdef (NOPE) `undef A `endif
`ifdef A a_still_defined `endif
`ifdef (A) `undef B `endif
`ifdef B b_still_defined `else b_was_undefined `endif
`ifdef (NOPE) `M `else else_text `endif
`ifdef (A) `M `endif
`ifdef (A) `ifdef NOPE inner `else inner_else `endif `endif
`ifdef (C) `resetall `endif
`ifdef (C) `resetall `endif
)";

    std::string result = preprocess(text, optionsFor(LanguageVersion::v1800_2023));
    std::istringstream stream(result);
    std::vector<std::string> words{std::istream_iterator<std::string>(stream), {}};
    CHECK(words == std::vector<std::string>{"a_still_defined", "b_was_undefined", "else_text",
                                            "macro_text", "inner_else"});
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Conditional ifdef expression errors") {
    auto& text = R"(
`define A 0
`define B

`ifdef (!A || )
`elsif (
`endif
FOO
)";

    auto& expected = R"(
FOO
)";

    std::string result = preprocess(text);
    CHECK(result == expected);

    REQUIRE(diagnostics.size() == 4);
    CHECK(diagnostics[0].code == diag::ExpectedIdentifier);
    CHECK(diagnostics[1].code == diag::WrongLanguageVersion);
    CHECK(diagnostics[2].code == diag::ExpectedIdentifier);
    CHECK(diagnostics[3].code == diag::WrongLanguageVersion);
}

TEST_CASE("Macro expansion with asterisks regress") {
    auto& text = R"(
`define FOO(x) x
`define BAR(x=(*)) x
`FOO(*)
`FOO( *)
`FOO( * )
`BAR()
)";

    auto& expected = R"(
*
*
*
(*)
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Annex E optional directives") {
    auto& text = R"(
`default_decay_time 100
`default_decay_time 1.0
`default_decay_time infinite
`default_decay_time

`default_trireg_strength 100

`delay_mode_distributed
`delay_mode_path
`delay_mode_unit
`delay_mode_zero
)";

    preprocess(text);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedIntegerLiteral);
}

TEST_CASE("Locations for missing expected tokens in preprocessor") {
    auto& text = R"(
`unconnected_drive
`resetall
`include
`resetall
)";

    preprocess(text);

    std::string result = "\n" + reportGlobalDiags();
    CHECK(result == R"(
source:4:9: error: expected an include file name
`include
        ^
source:2:19: error: expected pull1 or pull0 strength
`unconnected_drive
                  ^
)");
}

TEST_CASE("Verilog-XL style `protect directives") {
    auto& text = R"(
module top_design (a, b, c);
    bottom inst ();
    `protect
        initial $display("Hello");
    `endprotect
endmodule
)";

    auto& expected = R"(
module top_design (a, b, c);
    bottom inst ();

        initial $display("Hello");

endmodule
)";

    LexerOptions lo;
    lo.enableLegacyProtect = true;

    std::string result = preprocess(text, lo);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Verilog-XL style `protected directives") {
    auto& text = R"(
module top_design (a, b, c);
    bottom inst ();
    `protected
  a*lejodi)dlj@lsfj4gRekv*9l#sIjnd<;pXywUHvow%emhiITvne(@mengTVpe
  prK58s53<gf:dneURtnd&8ejsWqpsu*ehtsY=wkxOrkp$
    `endprotected
endmodule

`protected
  fkeop*456gjkl@%^&^&s85Kfmv(:wjvdwLSchrmx*2uPQjsu=:wucgwigIWsuxnt
  pr"W84&@(shxjMvn02:wjd8%&!0s$
`endprotected
)";

    auto& expected = R"(
module top_design (a, b, c);
    bottom inst ();

endmodule
)";

    LexerOptions lo;
    lo.enableLegacyProtect = true;

    std::string result = preprocess(text, lo);
    CHECK(result == expected);

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
}

TEST_CASE("Verilog-A style pragma protect comments") {
    auto& text = R"(
module top_design (a, b, c);
    bottom inst ();
//    pragma protect begin_protected
//pragma protect key_keyowner=Cadence Design Systems.
//pragma protect key_keyname=CDS_KEY
//pragma protect key_method=RC5
//pragma protect key_block
hjQ2rsuJMpL9F3O43Xx7zf656dz2xxBxdnHC0GvJFJG3Y5HL0dSoPcLMN5Zy6Iq+
ySMMWcOGkowbtoHVjNn3UdcZFD6NFlWHJpb7KIc8Php8iT1uEZmtwTgDSy64yqLL
SCaqKffWXhnJ5n/936szbTSvc8vs2ILJYG4FnjIZeYARwKjbofvTgA==
//pragma protect end_key_block
//pragma protect digest_block
uilUH9+52Dwx1U6ajpWVBgZque4=
//pragma protect end_digest_block
//pragma protect data_block
jGZcQn3lBzXvF2kCXy+abmSjUdOfUzPOp7g7dfEzgN96O2ZRQP4aN7kqJOCA9shI
jcvO6pnBhjaTNlxUJBSbBA==
//pragma protect end_data_block
//pragma protect digest_block
tzEpxTPg7KWB9yMYYlqfoVE3lVk=
//pragma protect end_digest_block
//  pragma protect end_protected
endmodule
)";

    auto& expected = R"(
module top_design (a, b, c);
    bottom inst ();
endmodule
)";

    LexerOptions lo;
    lo.enableLegacyProtect = true;
    lo.commentHandlers["pragma"]["protect"] = {CommentHandler::Protect};

    std::string result = preprocess(text, lo);
    CHECK(result == expected);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Printing of preprocessed file regress -- GH #1317") {
    SyntaxTree::getDefaultSourceManager().assignText("inc.v", "`define WIDTH 123\n");

    auto& text = R"(
`include "inc.v"

`ifdef TEST
    `define TEST2
`endif

module b();

reg [`WIDTH-1:0]t;

endmodule
)";

    auto tree = SyntaxTree::fromFileInMemory(text, SyntaxTree::getDefaultSourceManager());

    auto result = SyntaxPrinter::printFile(*tree);
    CHECK(result == text);
}

TEST_CASE("Invalid macro concatenation regress -- GH #1484") {
    auto& text = R"(
`define S0 ````n
module m;
    int i = `S0;
endmodule
)";

    auto& expected = R"(
module m;
    int i = n;
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == expected);

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::IgnoredMacroPaste);
}

TEST_CASE("Macro arg implicit concat after expansion") {
    auto& text = R"(
`define M1 t
`define M2(ARG) foo`__LINE__ = 1; for`M1``ARG = 2;

module m;
    int foo9;
    int fort4K;
    initial begin
        `M2(4K)
    end
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module m;
    int foo9;
    int fort4K;
    initial begin
        foo9 = 1; fort4K = 2;
    end
endmodule
)");

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Pragma number parsing regression 1") {
    auto& text = R"(
`pragma D's 11111111111111111110's 1.`pragma I's
)";

    // Just checking no crash.
    preprocess(text);
}

TEST_CASE("Pragma number parsing regression 2") {
    auto& text = R"(
`pragma D .`p
)";

    // Just checking no crash.
    preprocess(text);
}

TEST_CASE("Intrinsic macro tokens are marked as macro locations") {
    diagnostics.clear();

    std::string_view text = R"(
module directives();
    initial $display("At %s @ %d\n", `__FILE__, `__LINE__);
endmodule
)";

    auto& sm = getSourceManager();
    Preprocessor preprocessor(sm, alloc, diagnostics);
    preprocessor.pushSource(text, "test.sv");

    bool sawFile = false;
    bool sawLine = false;

    while (true) {
        Token token = preprocessor.next();
        if (token.kind == TokenKind::EndOfFile)
            break;

        SourceLocation loc = token.location();

        // Check that the expanded tokens __FILE__ and __LINE__ are marked as macro locations
        if (token.kind == TokenKind::StringLiteral) {
            std::string_view val = token.valueText();
            if (val == "test.sv") {
                CHECK(sm.isMacroLoc(loc));               // token from macro expansion
                CHECK(sm.getFileName(loc) == "test.sv"); // the source file name is correct
                sawFile = true;
            }
        }
        else if (token.kind == TokenKind::IntegerLiteral) {
            std::string_view val = token.valueText();
            if (val == "3") {
                CHECK(sm.isMacroLoc(loc));
                CHECK(sm.getFileName(loc) == "test.sv");
                sawLine = true;
            }
        }
    }

    CHECK(sawFile);
    CHECK(sawLine);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("File location of macro body and macro argument tokens") {
    diagnostics.clear();

    std::string_view text = R"(
`define BODY foo
`define ARG(x) x
`define OUTER(x) `ARG(x)
`define INNER quux
`define NEST `INNER
`BODY `ARG(bar) `OUTER(baz) qux `NEST
)";

    auto& sm = getSourceManager();
    Preprocessor preprocessor(sm, alloc, diagnostics);
    preprocessor.pushSource(text, "test.sv");

    size_t seen = 0;
    while (true) {
        Token token = preprocessor.next();
        if (token.kind == TokenKind::EndOfFile)
            break;

        SourceLocation loc = token.location();
        SourceLocation fileLoc = sm.getFileLoc(loc);
        CHECK(sm.isFileLoc(fileLoc));
        CHECK(sm.getLineNumber(fileLoc) == 7);

        std::string_view name = token.valueText();
        if (name == "foo") {
            // A token from a macro body is attributed to where the macro is used,
            // which is not where the body is written.
            CHECK(sm.isMacroLoc(loc));
            CHECK(sm.getColumnNumber(fileLoc) == 1);
            CHECK(sm.getLineNumber(sm.getFullyOriginalLoc(loc)) == 2);
            seen++;
        }
        else if (name == "bar") {
            // A token from a macro argument is attributed to where the argument
            // is written, which is not where the macro's expansion starts.
            CHECK(sm.isMacroLoc(loc));
            CHECK(sm.getColumnNumber(fileLoc) == 12);
            CHECK(sm.getColumnNumber(sm.getFullyExpandedLoc(loc)) == 7);
            seen++;
        }
        else if (name == "baz") {
            // The same holds for an argument passed along to another macro,
            // which takes one step per macro to reach the file.
            CHECK(sm.isMacroLoc(loc));
            CHECK(sm.isMacroLoc(sm.getMacroCallerLoc(loc)));
            CHECK(sm.getColumnNumber(fileLoc) == 24);
            seen++;
        }
        else if (name == "quux") {
            // And for a macro body that is expanded from within another macro's body.
            CHECK(sm.isMacroLoc(loc));
            CHECK(sm.isMacroLoc(sm.getMacroCallerLoc(loc)));
            CHECK(sm.getColumnNumber(fileLoc) == 33);
            seen++;
        }
        else if (name == "qux") {
            CHECK(fileLoc == loc);
            CHECK(sm.getMacroCallerLoc(loc) == loc);
            seen++;
        }
    }

    CHECK(seen == 5);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Preprocessor: Include files expanded from within a macro") {
    getSourceManager().assignText("inc.svh", "parameter int WIDTH = 8");

    auto& text = R"(
module m #(`include "inc.svh",
           parameter int INDEX = 0) ();
endmodule

`define FOO \
module n #(`include "inc.svh", \
           parameter int INDEX = 0) (); \
endmodule
`FOO
)";

    std::string result = preprocess(text);
    CHECK(result == R"(
module m #(parameter int WIDTH = 8,
           parameter int INDEX = 0) ();
endmodule
module n #(parameter int WIDTH = 8,
           parameter int INDEX = 0) ();
endmodule
)");

    auto tree = SyntaxTree::fromText(text, getSourceManager());
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Preprocessor: Include inside macro with nested include in included file") {
    // When a macro body includes X, and X includes Y, the macro expansion should
    // resume once X is finished, not when Y is.
    getSourceManager().assignText("macro_nested_body.svh", R"(
`ifndef _macro_nested_body_svh
`define _macro_nested_body_svh

`endif
)");

    getSourceManager().assignText("macro_nested_pkg.sv", R"(
`ifndef _macro_nested_pkg_sv
`define _macro_nested_pkg_sv

package pkg;
    timeunit 1ps; timeprecision 1ps;
    class c;
        virtual function void f1();
            `include "macro_nested_body.svh"
        endfunction
    endclass
endpackage

`endif
)");

    getSourceManager().assignText("macro_nested_defines.svh", R"(
`ifndef _macro_nested_defines_svh
`define _macro_nested_defines_svh

`define TEST_HEADER(TEST_NAME) \
`include "macro_nested_pkg.sv" \
module TEST_NAME; \
timeunit 1ps; timeprecision 1ps; \
    class mytest;

`endif
)");

    auto& text = R"(
`include "macro_nested_defines.svh"
`TEST_HEADER(mytest)
        virtual task test_body();
        endtask
    endclass
endmodule
)";

    auto& expected = R"(
package pkg;
    timeunit 1ps; timeprecision 1ps;
    class c;
        virtual function void f1();

        endfunction
    endclass
endpackage

module mytest;
timeunit 1ps; timeprecision 1ps;
    class mytest;
        virtual task test_body();
        endtask
    endclass
endmodule
)";

    std::string result = preprocess(text);
    result.erase(std::remove(result.begin(), result.end(), '\r'), result.end());
    CHECK(result == expected);

    // The design should also compile cleanly.
    auto tree = SyntaxTree::fromText(text, getSourceManager());
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Preprocessor: non-trivial restore of begin_keywords vs mapped option") {
    getSourceManager().assignText("inc2.svh", R"(
config cfg;
    design m;
endconfig

`include "inc3.foo"
)");

    getSourceManager().assignText("inc3.foo", R"(
config cfg;
    design m;
endconfig
)");

    PreprocessorOptions options;
    options.keywordMapping.push_back({"*.svh", KeywordVersion::v1800_2023});

    diagnostics.clear();
    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics, options);
    preprocessor.pushSource(R"(
`begin_keywords "1364-2001-noconfig"
`include "inc2.svh"
`end_keywords
)");

    Parser parser(preprocessor);
    parser.parseCompilationUnit();

    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::ExpectedDeclarator);
}

TEST_CASE("Comments before endifs should be elided") {
    auto& text = R"(
module my_mod #(
        parameter int PARAM_A = 1 //! One comment
        `ifdef MYDEF
        ,
        parameter int PARAM_B = 1 //! Another comment
        `endif
)();
endmodule
)";

    auto& expected = R"(
module my_mod #(
        parameter int PARAM_A = 1 //! One comment

)();
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro missing arg with stringification crash regress") {
    auto& text = R"(
`define A(a, b) $error(`"\"a\"`");
`define B(a, b) a + b

module m;
    localparam int x = `B(a,
    `A(a, b)
endmodule
)";

    preprocess(text);
}

TEST_CASE("Macro concat regress -- GH #1651") {
    auto& text = R"(
`define FOO(a) a``30.value

module m;
    struct { int value; } a30;
    int i;
    assign i = `FOO(a);
endmodule
)";

    Compilation compilation;
    compilation.addSyntaxTree(SyntaxTree::fromText(text));
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Macro stringify escapes are processed correctly") {
    auto& text = R"(
`define A(a) $error(`"`\`"a`\`"`")
`define B(a) $error(`"\"a\"`")
`A(foo);
`B(foo);
)";

    auto& expected = R"(
$error("\"foo\"");
$error("\"a\"");
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);

    auto& diags = compilation.getAllDiagnostics();
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].code == diag::ErrorTask);
    CHECK(diags[1].code == diag::ErrorTask);
}

TEST_CASE("Macro with nested ifdef regress -- GH #1677") {
    auto& text = R"(
`define A(define, block) \
    `ifndef define       \
        block            \
    `endif

`define B(define, dst, src) \
    `A(define, dst = src;)

`define C(name, def) \
    `define name``_SET(dst, src)  `B(def, dst, src)

`C(P,Q)

module m;
    initial begin
        `P_SET(a, b)
    end
endmodule
)";

    auto& expected = R"(

module m;
    initial begin



        a = b;

    end
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Nested macro with multiline arg") {
    auto& text = R"(
`define MACRO_PARENT(code) \
  `define MACRO_FOOBAR 1 \
  code

`define MACRO_CHILD reg r;

module top;
`MACRO_PARENT(
  logic foobar;
  `MACRO_CHILD
);
endmodule
)";

    auto& expected = R"(
module top;

  logic foobar;
  reg r;;
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- matching macro names (no warning)") {
    auto& text = R"(
`ifndef MY_HEADER_H
`define MY_HEADER_H

module m;
endmodule

`endif
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- mismatched macro names") {
    auto& text = R"(
`ifndef MY_HEADER_H
`define MY_OTHER_HEADER_H

module m;
endmodule

`endif
)";
    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::HeaderGuardMismatch);
}

TEST_CASE("Header guard -- mismatched in included file") {
    getSourceManager().assignText("hdr.svh", "`ifndef HDR_SVH\n"
                                             "`define HDR_SVH_TYPO\n"
                                             "`endif\n");
    auto& text = R"(`include "hdr.svh")";
    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::HeaderGuardMismatch);
}

TEST_CASE("Header guard -- ifdef does not trigger check") {
    // `ifdef (not `ifndef) should not activate the header guard check.
    auto& text = R"(
`ifdef MY_HEADER_H
`define MY_OTHER_HEADER_H
`endif
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- inner ifndef mismatch does not warn") {
    // Only the outermost `ifndef is checked. Inner mismatches are not reported.
    auto& text = R"(
`ifndef OUTER_H
`define OUTER_H

`ifndef INNER_H
`define INNER_WRONG_H
`endif

`endif
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- outer mismatch with nested content warns") {
    auto& text = R"(
`ifndef OUTER_H
`define OUTER_WRONG_H

`ifndef INNER_H
`define INNER_H
`endif

`endif
)";
    preprocess(text);
    REQUIRE(diagnostics.size() == 1);
    CHECK(diagnostics[0].code == diag::HeaderGuardMismatch);
}

TEST_CASE("Header guard -- other directive between ifndef and define cancels") {
    auto& text = R"(
`ifndef FOO_H
`timescale 1ns/1ps
`define BAR_H
`endif
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- real token before ifndef cancels") {
    auto& text = R"(
module m; endmodule
`ifndef FOO_H
`define BAR_H
`endif
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- trailing content after endif cancels") {
    auto& text = R"(
`ifndef FOO_H
`define BAR_H
`endif
module m; endmodule
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- directive after endif cancels") {
    auto& text = R"(
`ifndef FOO_H
`define BAR_H
`endif
`timescale 1ns/1ps
)";
    preprocess(text);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Header guard -- undef guard macro allows re-include") {
    // After `undef-ing the header guard macro the file should be re-included
    // on the next `include, and macros defined inside it should be visible again.
    getSourceManager().assignText("defines.svh", "`ifndef _DEFINES_H\n"
                                                 "`define _DEFINES_H\n"
                                                 "`define FOOBAR 1\n"
                                                 "`endif\n");
    auto& text = R"(
`include "defines.svh"
`undef FOOBAR
`undef _DEFINES_H
`include "defines.svh"
`FOOBAR
)";
    auto& expected = R"(
1
)";

    std::string result = preprocess(text);
    result.erase(std::remove(result.begin(), result.end(), '\r'), result.end());
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Macro with trailing space after line continuation") {
    // We concatenate 2 raw strings to avoid the C++ compiler warning about trailing space
    std::string text1 = R"(
module top;
`define TOP_MACRO \
  bit a, b;\ )";
    std::string text2 = R"(
  initial begin\
     a = b + 1;\
     $finish;\
  end
`TOP_MACRO
endmodule
)";

    auto& expected = R"(
module top;
  bit a, b;
  initial begin
     a = b + 1;
     $finish;
  end
endmodule
)";

    LexerOptions lo;
    lo.allowMacroTrailingSpace = true;

    CHECK(text1[text1.size() - 2] == '\\');
    CHECK(text1[text1.size() - 1] == ' ');
    std::string result = preprocess(text1 + text2, lo);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("allowDirectiveSpace compat option") {
    auto& text = R"(
`define SET_VALUE(VALUE) value = VALUE;
`define ID(x) ` x
`define ONE 1
` ifdef ONE
	` SET_VALUE(`ID(ONE))
`	else
	` SET_VALUE(2)
`  endif
)";

    auto& expected = R"(
	value = 1;
)";

    LexerOptions lo;
    lo.allowDirectiveSpace = true;

    std::string result = preprocess(text, lo);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;

    // Without the option the grave is an error.
    preprocess(text);
    REQUIRE(!diagnostics.empty());
    CHECK(diagnostics[0].code == diag::MisplacedDirectiveChar);
}

TEST_CASE("allowMissingProtectedScopeEnd - module") {
    // Include file where the module's endmodule is inside a protected region.
    SyntaxTree::getDefaultSourceManager().assignText(
        "missing_endmodule.sv", "module m;\n"
                                "`pragma protect begin_protected\n"
                                "`pragma protect encoding=(enctype=\"raw\"), data_block\n"
                                "encrypted_payload_containing_endmodule\n"
                                "`pragma protect end_protected\n");

    PreprocessorOptions ppOpts;
    ppOpts.allowMissingProtectedScopeEnd = true;
    Bag options;
    options.set(ppOpts);

    auto tree = SyntaxTree::fromText("`include \"missing_endmodule.sv\"", options);
    auto errors = filterWarnings(tree->diagnostics());
    CHECK(errors.empty());
    CHECK(std::any_of(tree->diagnostics().begin(), tree->diagnostics().end(),
                      [](auto& d) { return d.code == diag::ProtectedEnvelope; }));
}

TEST_CASE("allowMissingProtectedScopeEnd - class") {
    // Include file where the class's endclass is inside a protected region.
    SyntaxTree::getDefaultSourceManager().assignText(
        "missing_endclass.sv", "class c;\n"
                               "`pragma protect begin_protected\n"
                               "`pragma protect encoding=(enctype=\"raw\"), data_block\n"
                               "encrypted_payload_containing_endclass\n"
                               "`pragma protect end_protected\n");

    PreprocessorOptions ppOpts;
    ppOpts.allowMissingProtectedScopeEnd = true;
    Bag options;
    options.set(ppOpts);

    auto tree = SyntaxTree::fromText("`include \"missing_endclass.sv\"", options);
    auto errors = filterWarnings(tree->diagnostics());
    CHECK(errors.empty());
    CHECK(std::any_of(tree->diagnostics().begin(), tree->diagnostics().end(),
                      [](auto& d) { return d.code == diag::ProtectedEnvelope; }));
}

TEST_CASE("allowMissingProtectedScopeEnd - without option, error is reported") {
    // Without the option, the missing endmodule should produce a parse error.
    SyntaxTree::getDefaultSourceManager().assignText(
        "missing_endmodule_no_opt.sv", "module m;\n"
                                       "`pragma protect begin_protected\n"
                                       "`pragma protect encoding=(enctype=\"raw\"), data_block\n"
                                       "encrypted_payload_containing_endmodule\n"
                                       "`pragma protect end_protected\n");

    auto tree = SyntaxTree::fromText("`include \"missing_endmodule_no_opt.sv\"");
    auto errors = filterWarnings(tree->diagnostics());
    CHECK(!errors.empty());
}

TEST_CASE("allowMissingProtectedScopeEnd - no false fabrication when scope is in parent") {
    // The module is opened in the parent source; a child include has protected code
    // but the real endmodule is in the parent. The option must NOT fabricate an extra
    // endmodule when the child exits (expectedEndKindBuffer != child buffer).
    SyntaxTree::getDefaultSourceManager().assignText(
        "protected_child.sv", "`pragma protect begin_protected\n"
                              "`pragma protect encoding=(enctype=\"raw\"), data_block\n"
                              "encrypted_payload_no_scope\n"
                              "`pragma protect end_protected\n");

    PreprocessorOptions ppOpts;
    ppOpts.allowMissingProtectedScopeEnd = true;
    Bag options;
    options.set(ppOpts);

    auto tree = SyntaxTree::fromText("module m;\n"
                                     "`include \"protected_child.sv\"\n"
                                     "endmodule\n",
                                     options);
    auto errors = filterWarnings(tree->diagnostics());
    CHECK(errors.empty());
    CHECK(std::any_of(tree->diagnostics().begin(), tree->diagnostics().end(),
                      [](auto& d) { return d.code == diag::ProtectedEnvelope; }));
}

TEST_CASE("Nested token paste in parameterized macro GH #1782") {
    // A token paste that forms a macro usage should be expanded before
    // being passed as an argument to an inner macro.
    auto& text = R"(
`define DEF(d,v) \
  `ifndef d \
    `define d v \
  `endif

`define INT(_param, _int)     int _param``_INT = _int
`define FRAC(_param, _frac=0) int _param``_FRAC = _frac

`define FIXED_LOCALPARAM(_param, _int, _frac=0) \
  localparam `INT(_param, _int); \
  localparam `FRAC(_param, _frac)

`define FIXED_WIDTH(_param) ((_param``_INT) + (_param``_FRAC))

`define FIXED_VAR(_param, _var) \
  `DEF(PARAM_NAME_``_var, _param) \
  logic signed [`FIXED_WIDTH(_param)-1:0] _var

`define INST(_mod, _inst, _suffix) ._mod``_suffix(_inst``_suffix)

`define FIXED_PARAM_INST(_mod, _inst) \
  `INST(_mod, _inst, _INT), \
  `INST(_mod, _inst, _FRAC)

`define ADD_PARAM_INST(_sum_param, _a_param) \
  `FIXED_PARAM_INST(SUM, _sum_param), \
  `FIXED_PARAM_INST(DIN, _a_param)

`define ADD1(_sum_var, _a_var) \
  fixed_add1 #(`ADD_PARAM_INST(`PARAM_NAME_``_sum_var, `PARAM_NAME_``_a_var)) \
  u_add_``_sum_var ( \
    .sum(_sum_var), \
    .din(_a_var) \
  )

module fixed_add1 #(
  parameter int SUM_INT = 5,
  parameter int SUM_FRAC = 7,
  parameter int DIN_INT = 4,
  parameter int DIN_FRAC = 7
) (
  output logic signed [SUM_INT+SUM_FRAC-1:0] sum,
  input  logic signed [DIN_INT+DIN_FRAC-1:0] din
);
endmodule

module using_add;
  `FIXED_LOCALPARAM(DATA, 4, 7);
  `FIXED_LOCALPARAM(SUM, 5, 7);

  `FIXED_VAR(DATA, a);
  `FIXED_VAR(SUM, sum);

  `ADD1(sum, a);
endmodule
)";

    auto& expected = R"(
module fixed_add1 #(
  parameter int SUM_INT = 5,
  parameter int SUM_FRAC = 7,
  parameter int DIN_INT = 4,
  parameter int DIN_FRAC = 7
) (
  output logic signed [SUM_INT+SUM_FRAC-1:0] sum,
  input  logic signed [DIN_INT+DIN_FRAC-1:0] din
);
endmodule
module using_add;

  localparam int DATA_INT = 4;
  localparam int DATA_FRAC = 7;

  localparam int SUM_INT = 5;
  localparam int SUM_FRAC = 7;





  logic signed [((DATA_INT) + (DATA_FRAC))-1:0] a;





  logic signed [((SUM_INT) + (SUM_FRAC))-1:0] sum;

  fixed_add1 #(

  .SUM_INT(SUM_INT),
  .SUM_FRAC(SUM_FRAC),

  .DIN_INT(DATA_INT),
  .DIN_FRAC(DATA_FRAC))
  u_add_sum (
    .sum(sum),
    .din(a)
  );
endmodule
)";

    auto tree = SyntaxTree::fromText(text);
    Compilation compilation;
    compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;

    std::string result = preprocess(text);
    CHECK(result == expected);
}

TEST_CASE("Macro usage of nested define within same expansion GH #2030") {
    auto& text = R"(
`define OUTER(n) \
  `define INNER(x) (x + n) \
  `define INNER2 `INNER(2) * `INNER(3) \
  localparam PARAM = `INNER(1) + `INNER2;

module test;
  `OUTER(4)
endmodule
)";

    auto& expected = R"(
module test;



  localparam PARAM = (1 + 4) + (2 + 4) * (3 + 4);
endmodule
)";

    std::string result = preprocess(text);
    CHECK(result == expected);
    CHECK_DIAGNOSTICS_EMPTY;
}

TEST_CASE("Pragma protect raw data with a byte count that overruns the region") {
    auto& text = R"(
module m;
`pragma protect begin_protected
`pragma protect encoding=(enctype="raw", bytes=8), data_block
abc
def
`pragma protect end_protected
logic x;
endmodule
)";

    auto result = preprocess(text);
    CHECK(result == "\nmodule m;\nlogic x;\nendmodule\n");

    REQUIRE(diagnostics.size() == 2);
    CHECK(diagnostics[0].code == diag::ProtectEncodingBytes);
    CHECK(diagnostics[1].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect data block continues after an included file ends") {
    SourceManager sm;
    sm.setDisableProximatePaths(true);
    auto includePath = (fs::temp_directory_path() / "slang_protect_begin.svh").string();
    auto rootPath = (fs::temp_directory_path() / "slang_protect_root.sv").string();
    sm.assignText(includePath,
                  "`pragma protect begin_protected\n"
                  "`pragma protect encoding=(enctype=\"base64\", bytes=7), data_block\n");

    auto tree = SyntaxTree::fromFileInMemory(R"(
module m;
`include "slang_protect_begin.svh"
ABCD1234
FG==
`pragma protect end_protected
logic x;
endmodule
)",
                                             sm, "", rootPath);

    auto& diags = tree->diagnostics();
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::ProtectedEnvelope);
}

TEST_CASE("Pragma protect digest_block outside an envelope") {
    auto& text = R"(
module m;
`pragma protect data_keyname="k1"
`pragma protect digest_block
logic a;
`pragma protect begin
logic b;
`pragma protect end
endmodule
)";

    auto result = preprocess(text);
    CHECK(result == "\nmodule m;\nlogic a;\nlogic b;\nendmodule\n");
    CHECK(diagnostics.empty());
}

TEST_CASE("Macro arg implicit concat that joins nothing does not loop") {
    auto& text = R"(
`define A(n) n
`A(7a`b)
)";

    preprocess(text);
    CHECK(!diagnostics.empty());
}
