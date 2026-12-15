// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#pragma once

#ifdef _MSC_VER
#    pragma warning(push)
#    pragma warning(disable \
                    : 4459) // annoying warning about global "alloc" being shadowed by locals
#endif

#define CATCH_CONFIG_ENABLE_ALL_STRINGMAKERS

#include <catch2/catch_test_macros.hpp>
#include <catch2/matchers/catch_matchers_templated.hpp>
#include <filesystem>
#include <fmt/format.h>
#include <initializer_list>

#include "slang/ast/Compilation.h"
#include "slang/diagnostics/AllDiags.h"
#include "slang/syntax/SyntaxTree.h"

namespace fs = std::filesystem;

namespace slang {

extern BumpAllocator alloc;
extern Diagnostics diagnostics;

namespace syntax {

struct ClassDeclarationSyntax;
struct CompilationUnitSyntax;
struct ExpressionSyntax;
struct MemberSyntax;
struct ModuleDeclarationSyntax;
struct StatementSyntax;

} // namespace syntax

namespace ast {
class InstanceSymbol;
}

} // namespace slang

using namespace slang;
using namespace slang::parsing;
using namespace slang::syntax;
using namespace slang::ast;

#define CHECK_DIAGNOSTICS_EMPTY               \
    do {                                      \
        diagnostics.sort(getSourceManager()); \
        if (!diagnostics.empty())             \
            FAIL_CHECK(reportGlobalDiags());  \
    } while (0)

// These are warnings that are annoying to see in tests so we filter them out by default.
static constexpr std::initializer_list<DiagCode> DefaultIgnoreWarnings = {
    diag::UnnamedGenerate, diag::NewlineEOF, diag::UpwardHierarchicalName, diag::PreferLocalparam};

#define NO_COMPILATION_ERRORS                                                       \
    do {                                                                            \
        auto diags = compilation.getAllDiagnostics().filter(DefaultIgnoreWarnings); \
        if (!diags.empty()) {                                                       \
            FAIL_CHECK(report(diags));                                              \
        }                                                                           \
    } while (0)

#define NO_SESSION_ERRORS                                                      \
    do {                                                                       \
        auto diags = session.getDiagnostics();                                 \
        if (std::ranges::any_of(diags, [](auto& d) { return d.isError(); })) { \
            FAIL_CHECK(report(diags));                                         \
        }                                                                      \
    } while (0)

std::string findTestDir();
void setupSourceManager(SourceManager& sourceManager);
SourceManager& getSourceManager();

bool withinUlp(double a, double b);

std::string report(const Diagnostics& diags);
std::string reportGlobalDiags();
std::string to_string(const Diagnostic& diag);

Diagnostics filterWarnings(const Diagnostics& diags);

Token lexToken(std::string_view text,
               LanguageVersion languageVersion = LanguageVersion::v1800_2017);
Token lexRawToken(std::string_view text);

Bag optionsFor(LanguageVersion version);

inline bool contains(std::string_view str, std::string_view value) {
    return str.find(value) != std::string_view::npos;
}

// RAII helper for tests that need to create a temp file with some contents,
// pass its path to a slang API, and have it cleaned up at the end of the test.
class TempFile {
public:
    explicit TempFile(std::string_view contents, std::string_view extension = ".tmp");
    ~TempFile();

    TempFile(const TempFile&) = delete;
    TempFile& operator=(const TempFile&) = delete;
    TempFile(TempFile&&) = delete;
    TempFile& operator=(TempFile&&) = delete;

    fs::path path;
};

// RAII helper for tests that need a temporary directory cleaned up on exit.
class TempDir {
public:
    explicit TempDir(std::string_view prefix = "slang-test-dir");
    ~TempDir();

    TempDir(const TempDir&) = delete;
    TempDir& operator=(const TempDir&) = delete;
    TempDir(TempDir&&) = delete;
    TempDir& operator=(TempDir&&) = delete;

    fs::path path;
};

// RAII helper that switches process CWD for a test scope and restores it on exit.
class ScopedCwd {
public:
    explicit ScopedCwd(const fs::path& newDir);
    ~ScopedCwd();

    ScopedCwd(const ScopedCwd&) = delete;
    ScopedCwd& operator=(const ScopedCwd&) = delete;
    ScopedCwd(ScopedCwd&&) = delete;
    ScopedCwd& operator=(ScopedCwd&&) = delete;

    fs::path origPath;
    fs::path currentPath;
};

const ModuleDeclarationSyntax& parseModule(const std::string& text);
const ClassDeclarationSyntax& parseClass(const std::string& text);
const MemberSyntax& parseMember(const std::string& text);
const StatementSyntax& parseStatement(const std::string& text);
const ExpressionSyntax& parseExpression(const std::string& text);
const CompilationUnitSyntax& parseCompilationUnit(
    const std::string& text, LanguageVersion languageVersion = LanguageVersion::v1800_2017);
const InstanceSymbol& evalModule(std::shared_ptr<SyntaxTree> syntax, Compilation& compilation);

class LogicExactlyEqualMatcher : public Catch::Matchers::MatcherGenericBase {
public:
    explicit LogicExactlyEqualMatcher(logic_t v) : value(v) {}

    bool match(const logic_t& t) const;
    std::string describe() const final;

private:
    logic_t value;
};

inline LogicExactlyEqualMatcher exactlyEquals(logic_t v) {
    return LogicExactlyEqualMatcher(v);
}

class SVIntExactlyEqualMatcher : public Catch::Matchers::MatcherGenericBase {
public:
    explicit SVIntExactlyEqualMatcher(SVInt v) : value(v) {}

    bool match(const SVInt& t) const;
    std::string describe() const final;

private:
    SVInt value;
};

inline SVIntExactlyEqualMatcher exactlyEquals(SVInt v) {
    return SVIntExactlyEqualMatcher(v);
}
