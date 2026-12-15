// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include <atomic>
#include <fstream>
#include <sstream>

#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/text/SourceManager.h"
#include "slang/util/OS.h"

TempFile::TempFile(std::string_view contents, std::string_view extension) {
    static std::atomic<unsigned> counter{0};
    path = fs::temp_directory_path() /
           (std::string("slang-test-") + std::to_string(OS::getpid()) + "-" +
            std::to_string(counter.fetch_add(1)) + std::string(extension));
    std::ofstream out(path);
    out << contents;
}

TempFile::~TempFile() {
    std::error_code ec;
    fs::remove(path, ec);
}

TempDir::TempDir(std::string_view prefix) {
    static std::atomic<unsigned> counter{0};
    std::error_code ec;
    fs::path tempRoot = fs::temp_directory_path(ec);
    REQUIRE(!ec);

    fs::path dir = tempRoot / (std::string(prefix) + "-" + std::to_string(OS::getpid()) + "-" +
                               std::to_string(counter.fetch_add(1, std::memory_order_relaxed)));
    fs::remove_all(dir, ec);
    ec.clear();
    fs::create_directories(dir, ec);
    REQUIRE(!ec);

    path = std::move(dir);
    if (auto canon = fs::weakly_canonical(path, ec); !ec)
        path = std::move(canon);
}

TempDir::~TempDir() {
    if (!path.empty()) {
        std::error_code ec;
        fs::remove_all(path, ec);
    }
}

ScopedCwd::ScopedCwd(const fs::path& newDir) {
    std::error_code ec;
    origPath = fs::current_path(ec);
    REQUIRE(!ec);

    fs::path target = fs::weakly_canonical(newDir, ec);
    if (ec) {
        ec.clear();
        target = newDir;
    }

    fs::current_path(target, ec);
    REQUIRE(!ec);

    currentPath = fs::current_path(ec);
    if (ec) {
        std::error_code restoreEc;
        fs::current_path(origPath, restoreEc);
    }
    REQUIRE(!ec);
}

ScopedCwd::~ScopedCwd() {
    if (!origPath.empty()) {
        std::error_code ec;
        fs::current_path(origPath, ec);
    }
}

#ifndef TEST_DATA_DIR
#    error "TEST_DATA_DIR is not defined. Please configure with CMake."
#endif

static std::string findTestDirInternal() {
    return TEST_DATA_DIR;
}

std::string findTestDir() {
    static auto path = findTestDirInternal();
    return path;
}

void setupSourceManager(SourceManager& sourceManager) {
    auto testDir = findTestDir();
    CHECK(!sourceManager.addUserDirectories(testDir));
    CHECK(!sourceManager.addSystemDirectories(testDir));
    CHECK(!sourceManager.addSystemDirectories(testDir + "system/"));
}

SourceManager& getSourceManager() {
    static SourceManager* sourceManager = nullptr;
    if (!sourceManager) {
        auto testDir = findTestDir();
        sourceManager = new SourceManager();
        sourceManager->setDisableProximatePaths(true);
        setupSourceManager(*sourceManager);
    }
    return *sourceManager;
}

bool withinUlp(double a, double b) {
    static_assert(sizeof(double) == sizeof(int64_t));
    int64_t ia, ib;
    memcpy(&ia, &a, sizeof(double));
    memcpy(&ib, &b, sizeof(double));
    return std::abs(ia - ib) <= 1;
}

std::string report(const Diagnostics& diags) {
    if (diags.empty())
        return "";

    return DiagnosticEngine::reportAll(SyntaxTree::getDefaultSourceManager(), diags);
}

std::string reportGlobalDiags() {
    return DiagnosticEngine::reportAll(getSourceManager(), diagnostics);
}

std::string to_string(const Diagnostic& diag) {
    return DiagnosticEngine::reportAll(getSourceManager(), std::span(&diag, 1));
}

Diagnostics filterWarnings(const Diagnostics& diags) {
    Diagnostics results;
    results.reserve(diags.size());

    for (auto& d : diags) {
        if (d.isError())
            results.push_back(d);
    }

    return results;
}

Token lexToken(std::string_view text, LanguageVersion languageVersion) {
    diagnostics.clear();

    auto options = optionsFor(languageVersion);
    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics, options);
    preprocessor.pushSource(text);

    Token token = preprocessor.next();
    REQUIRE(token);
    return token;
}

Token lexRawToken(std::string_view text) {
    diagnostics.clear();
    auto& sm = getSourceManager();
    auto buffer = sm.assignText(text);
    Lexer lexer(buffer, alloc, diagnostics, sm);

    Token token = lexer.lex();
    REQUIRE(token);
    return token;
}

const ModuleDeclarationSyntax& parseModule(const std::string& text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Parser parser(preprocessor);
    return parser.parseModule().as<ModuleDeclarationSyntax>();
}

const ClassDeclarationSyntax& parseClass(const std::string& text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Parser parser(preprocessor);
    return parser.parseClass();
}

const MemberSyntax& parseMember(const std::string& text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Parser parser(preprocessor);
    MemberSyntax* member = parser.parseSingleMember(SyntaxKind::ModuleDeclaration);
    REQUIRE(member);
    return *member;
}

const StatementSyntax& parseStatement(const std::string& text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Parser parser(preprocessor);
    return parser.parseStatement();
}

const ExpressionSyntax& parseExpression(const std::string& text) {
    diagnostics.clear();

    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics);
    preprocessor.pushSource(text);

    Parser parser(preprocessor);
    return parser.parseExpression();
}

Bag optionsFor(LanguageVersion version) {
    PreprocessorOptions ppo;
    ppo.languageVersion = version;

    LexerOptions lo;
    lo.languageVersion = version;

    ParserOptions po;
    po.languageVersion = version;

    CompilationOptions co;
    co.languageVersion = version;

    return {ppo, lo, po, co};
}

const CompilationUnitSyntax& parseCompilationUnit(const std::string& text,
                                                  LanguageVersion languageVersion) {
    diagnostics.clear();

    auto options = optionsFor(languageVersion);
    Preprocessor preprocessor(getSourceManager(), alloc, diagnostics, options);
    preprocessor.pushSource(text);

    Parser parser(preprocessor, options);
    return parser.parseCompilationUnit();
}

const InstanceSymbol& evalModule(std::shared_ptr<SyntaxTree> syntax, Compilation& compilation) {
    compilation.addSyntaxTree(syntax);
    const RootSymbol& root = compilation.getRoot();

    REQUIRE(root.topInstances.size() > 0);
    return *root.topInstances[0];
}

bool LogicExactlyEqualMatcher::match(const logic_t& t) const {
    return exactlyEqual(t, value);
}

std::string LogicExactlyEqualMatcher::describe() const {
    std::ostringstream ss;
    ss << "equals " << value;
    return ss.str();
}

bool SVIntExactlyEqualMatcher::match(const SVInt& t) const {
    return exactlyEqual(t, value);
}

std::string SVIntExactlyEqualMatcher::describe() const {
    std::ostringstream ss;
    ss << "equals " << value;
    return ss.str();
}
