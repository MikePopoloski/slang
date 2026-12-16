// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include <atomic>
#include <fstream>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <vector>

#if !defined(_WIN32) && !defined(__wasi__)
#    include <sys/stat.h>
#    include <unistd.h>
#endif

#include "Test.h"
#include "text/FileManager.h"

#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/diagnostics/Diagnostics.h"
#include "slang/diagnostics/JsonDiagnosticClient.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/parsing/Lexer.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/text/Glob.h"
#include "slang/text/Json.h"
#include "slang/text/SourceManager.h"
#include "slang/util/BumpAllocator.h"
#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/String.h"

std::string getTestInclude() {
    return findTestDir() + "/include.svh";
}

namespace slang::detail {
struct SourceManagerTestAccess {
    static FileManager& fileManager(SourceManager& sm) { return *sm.fileManager; }
    static const FileManager& fileManager(const SourceManager& sm) { return *sm.fileManager; }
};
} // namespace slang::detail

TEST_CASE("Read source") {
    SourceManager manager;
    std::string testPath = getTestInclude();

    CHECK(!manager.readSource("X:\\nonsense.txt"));

    auto file = manager.readSource(testPath);
    REQUIRE(file);
    CHECK(file->data.length() > 0);
}

TEST_CASE("Read header (absolute)") {
    SourceManager manager;
    std::string testPath = getTestInclude();

    // check load failure
    auto result = manager.readHeader("X:\\nonsense.txt", SourceLocation(), nullptr, false);
    CHECK(!result);
    CHECK(result.error() == std::errc::no_such_file_or_directory);

    // successful load
    auto buffer1 = manager.readHeader(testPath, SourceLocation(), nullptr, false);
    REQUIRE(buffer1);
    CHECK(!buffer1->data.empty());

    // next load should be cached
    auto buffer2 = manager.readHeader(testPath, SourceLocation(), nullptr, false);
    REQUIRE(buffer2);
    CHECK(!buffer2->data.empty());
    CHECK(buffer1->data.data() == buffer2->data.data());
}

TEST_CASE("Read header (relative)") {
    SourceManager manager;

    // relative to nothing should never return anything
    auto result = manager.readHeader("relative", SourceLocation(), nullptr, false);
    CHECK(!result);
    CHECK(result.error() == std::errc::no_such_file_or_directory);

    // get a file ID to load relative to
    auto buffer1 = manager.readHeader(getTestInclude(), SourceLocation(), nullptr, false);
    REQUIRE(buffer1);

    // reading the same header by name should return the same data pointer
    auto buffer2 = manager.readHeader("include.svh", SourceLocation(buffer1->id, 0), nullptr,
                                      false);
    CHECK(buffer2->data.data() == buffer1->data.data());

    // should be able to load relative
    buffer2 = manager.readHeader("nested/file.svh", SourceLocation(buffer1->id, 0), nullptr, false);
    REQUIRE(buffer2);
    CHECK(!buffer2->data.empty());

    // load another level of relative
    CHECK(manager.readHeader("nested_local.svh", SourceLocation(buffer2->id, 0), nullptr, false));
}

TEST_CASE("Read header (include dirs)") {
    SourceManager manager;
    CHECK(!manager.addSystemDirectories(findTestDir()));

    auto buffer = manager.readHeader("include.svh", SourceLocation(), nullptr, true);
    REQUIRE(buffer);

    CHECK(!manager.addUserDirectories(findTestDir() + "/nested"));
    buffer = manager.readHeader("../infinite_chain.svh", SourceLocation(buffer->id, 0), nullptr,
                                false);
    CHECK(buffer);
}

TEST_CASE("Read header (dev/null)") {
    if (fs::exists("/dev/null")) {
        SourceManager manager;
        auto buffer = manager.readHeader("/dev/null", SourceLocation(), nullptr, true, {});
        CHECK(buffer);
    }
}

static void globAndCheck(const fs::path& basePath, std::string_view pattern, GlobMode mode,
                         GlobRank expectedRank, std::error_code expectedEc,
                         std::initializer_list<const char*> expected) {
    SmallVector<fs::path> results;
    std::error_code ec;
    auto rank = svGlob(basePath, pattern, mode, results, /* expandEnvVars */ true, ec);

    CHECK(rank == expectedRank);
    CHECK(results.size() == expected.size());

    if (ec != expectedEc && ec.default_error_condition() != expectedEc)
        FAIL_CHECK(ec.message() << " != " << expectedEc.message());

    for (auto str : expected) {
        auto it = std::ranges::find_if(results, [str, mode](auto& item) {
            return item.has_filename() ? item.filename() == str
                                       : item.parent_path().filename() == str;
        });
        if (it == results.end()) {
            FAIL_CHECK(str << " is not found in results for " << pattern);
        }
    }

    for (auto& path : results) {
        if (mode == GlobMode::Files)
            CHECK(fs::is_regular_file(path));
        else
            CHECK(fs::is_directory(path));
    }
}

TEST_CASE("File globbing") {
    auto testDir = findTestDir();
    globAndCheck(testDir, "*st?.sv", GlobMode::Files, GlobRank::WildcardName, {},
                 {"test2.sv", "test3.sv", "test4.sv", "test5.sv", "test6.sv", "test7.sv"});
    globAndCheck(testDir, "system", GlobMode::Files, GlobRank::ExactPath,
                 make_error_code(std::errc::is_a_directory), {});
    globAndCheck(testDir, "system/", GlobMode::Files, GlobRank::Directory, {},
                 {"system.svh", "system.map"});
    globAndCheck(testDir, ".../f*.svh", GlobMode::Files, GlobRank::WildcardName, {},
                 {"file.svh", "file_defn.svh", "file_uses_defn.svh"});
    globAndCheck(testDir, "*ste*/", GlobMode::Files, GlobRank::Directory, {},
                 {"file.svh", "macro.svh", "nested_local.svh", "system.svh", "system.map",
                  "incdir_shadow.svh"});
    globAndCheck(testDir, testDir + "/library/pkg.sv", GlobMode::Files, GlobRank::ExactPath, {},
                 {"pkg.sv"});
    globAndCheck(testDir, testDir + "/li?ra?y/pkg.sv", GlobMode::Files, GlobRank::SimpleName, {},
                 {"pkg.sv"});
    globAndCheck(testDir, testDir + ".../pkg.sv", GlobMode::Files, GlobRank::SimpleName, {},
                 {"pkg.sv"});
    globAndCheck(testDir, "*??blah", GlobMode::Files, GlobRank::WildcardName, {}, {});
    globAndCheck(testDir, "blah", GlobMode::Files, GlobRank::ExactPath,
                 make_error_code(std::errc::no_such_file_or_directory), {});

    putenv((char*)"BAR#=cmd");
    globAndCheck(testDir, "*${BAR#}.f", GlobMode::Files, GlobRank::WildcardName, {}, {"cmd.f"});
    globAndCheck(testDir, "", GlobMode::Files, GlobRank::Directory, {}, {});
    globAndCheck(testDir, "${SLANG_UNSET_GLOB_VAR}", GlobMode::Files, GlobRank::Directory, {}, {});
}

TEST_CASE("Directory globbing") {
    auto testDir = findTestDir();
    globAndCheck(testDir, "*st?.sv", GlobMode::Directories, GlobRank::WildcardName, {}, {});
    globAndCheck(testDir, "system", GlobMode::Directories, GlobRank::ExactPath, {}, {"system"});
    globAndCheck(testDir, "system/", GlobMode::Directories, GlobRank::ExactPath, {}, {"system"});
    globAndCheck(testDir, ".../", GlobMode::Directories, GlobRank::Directory, {},
                 {"library", "nested", "system", "data", "libtest", "dirprefix", "dir_a", "waivers",
                  "basepath", "inc", "sys", "inner", "sub_inc", "a...b", "dots_inc", "libs"});
    globAndCheck(testDir, testDir + "/library/pkg.sv", GlobMode::Directories, GlobRank::ExactPath,
                 make_error_code(std::errc::not_a_directory), {});
    globAndCheck(testDir, "", GlobMode::Directories, GlobRank::Directory, {}, {});
    globAndCheck(testDir, "${SLANG_UNSET_GLOB_VAR}", GlobMode::Directories, GlobRank::Directory, {},
                 {});
}

TEST_CASE("File glob infinite recursion") {
    std::error_code ec;
    auto p = fs::temp_directory_path(ec);
    REQUIRE(!ec);
    ScopedCwd cwdGuard(p);
    fs::create_directories("sandbox/a/b/c", ec);
    fs::create_directories("sandbox/a/b/d/e", ec);
    std::ofstream("sandbox/a/b/file1.txt");
    fs::create_directory_symlink(fs::absolute("sandbox/a", ec), "sandbox/a/b/c/syma", ec);

    globAndCheck({}, "sandbox/...", GlobMode::Files, GlobRank::Directory, {}, {"file1.txt"});

    fs::remove_all("sandbox", ec);
}

TEST_CASE("In-memory glob matching") {
    CHECK(svGlobMatches("foo/bar/baz.txt", "foo/bar/*.txt"));
    CHECK(svGlobMatches("foo/bar/baz.txt", "foo/bar/"));
    CHECK(!svGlobMatches("foo/bar/baz.txt", "foo/bar/*.dat"));
    CHECK(!svGlobMatches("foo/bar/baz.txt", "foo/...bat.txt"));
    CHECK(svGlobMatches("foo/bar/baz.txt", "...baz.txt"));
    CHECK(svGlobMatches("../../foo/bar/baz.txt", "...bar/..."));
    CHECK(svGlobMatches("../../foo/bar/baz.txt", ".../bar/..."));

    // Consecutive stars can match an empty tail.
    CHECK(svGlobMatches("foo/bar/baz", "foo/bar/baz**"));
    CHECK(svGlobMatches("foo/bar/baz.txt", "foo/bar/*.txt**"));
    CHECK(svGlobMatches("foo/bar/baz", "foo/bar/b*z*"));
    CHECK(!svGlobMatches("foo/bar/baz", "foo/bar/baz*?"));
}

TEST_CASE("Display column with UTF-8") {
    SourceManager manager;

    // Test with UTF-8 characters: "H©llo" (© is 2 bytes, 1 column width)
    std::string utf8Text = "H\xC2\xA9llo";
    auto buffer = manager.assignText("test.sv", utf8Text);
    REQUIRE(buffer);

    // Test locations in the UTF-8 text
    SourceLocation loc1(buffer.id, 0); // 'H' at byte 0
    CHECK(manager.getDisplayColumnNumber(loc1) == 1);

    SourceLocation loc2(buffer.id, 1); // '©' at byte 1 (starts 2-byte sequence)
    CHECK(manager.getDisplayColumnNumber(loc2) == 2);

    SourceLocation loc3(buffer.id, 3); // First 'l' at byte 3 (after 2-byte ©)
    // Since © takes 2 bytes but 1 display column, this should be at display column 3, not 4
    CHECK(manager.getDisplayColumnNumber(loc3) == 3);
}

TEST_CASE("Display column with tabs") {
    SourceManager manager;

    // Test with tab character: "a\tb"
    std::string tabText = "a\tb";
    auto buffer = manager.assignText("test.sv", tabText);
    REQUIRE(buffer);

    // Test specific locations
    SourceLocation loc1(buffer.id, 0); // 'a' at byte 0
    CHECK(manager.getDisplayColumnNumber(loc1) == 1);

    SourceLocation loc2(buffer.id, 1); // '\t' at byte 1
    CHECK(manager.getDisplayColumnNumber(loc2) == 2);

    SourceLocation loc3(buffer.id, 2); // 'b' at byte 2 (after tab)
    // Tab at position 2 expands to next 8-boundary, which is column 9
    CHECK(manager.getDisplayColumnNumber(loc3) == 9);
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("Line number queried from several threads") {
    // Each line is two bytes, so the last line starts at a known offset.
    const size_t lineCount = 1000;
    std::string text;
    for (size_t i = 0; i < lineCount; i++)
        text += "a\n";
    const size_t lastLineOffset = (lineCount - 1) * 2;

    // The first query for a buffer computes its line offsets. The threads spin
    // until all of them are released so that their first queries overlap, and
    // since that is still a matter of timing, many fresh managers are tried.
    const size_t threadCount = 8;
    for (int round = 0; round < 200; round++) {
        SourceManager manager;
        auto buffer = manager.assignText("test.sv", text);
        REQUIRE(buffer);

        std::atomic<bool> start = false;
        std::vector<size_t> lines(threadCount);
        {
            std::vector<std::jthread> threads;
            for (size_t i = 0; i < threadCount; i++) {
                threads.emplace_back([&, i] {
                    while (!start.load()) {
                    }
                    lines[i] = manager.getLineNumber(SourceLocation(buffer.id, lastLineOffset));
                });
            }
            start = true;
        }

        for (size_t line : lines)
            REQUIRE(line == lineCount);
    }
}
#endif

TEST_CASE("DiagnosticEngine and WaiverManager - suppress and waive relative file "
          "opens by canonical path") {
    std::error_code ec;
    fs::path waiversDir = fs::path(findTestDir()) / "waivers";
    fs::path canonSupp = fs::canonical(waiversDir / "x.sv", ec);
    REQUIRE(!ec);
    fs::path canonWaived = fs::canonical(waiversDir / "y.sv", ec);
    REQUIRE(!ec);

    TempFile waiverToml(fmt::format("[[waivers]]\nfile = \"{}\"\ndiagnostic = \"width-trunc\"\n",
                                    canonWaived.generic_string()),
                        ".toml");

    ScopedCwd cwdGuard(waiversDir);

    SourceManager sm;
    auto suppTree = SyntaxTree::fromFile("x.sv", sm);
    auto waivedTree = SyntaxTree::fromFile("y.sv", sm);
    auto keptTree = SyntaxTree::fromFile("z.sv", sm);
    REQUIRE(suppTree.has_value());
    REQUIRE(waivedTree.has_value());
    REQUIRE(keptTree.has_value());

    Compilation comp;
    comp.addSyntaxTree(*suppTree);
    comp.addSyntaxTree(*waivedTree);
    comp.addSyntaxTree(*keptTree);

    DiagnosticEngine engine(sm);
    const std::vector<std::string> warnOpts = {"width-trunc"};
    CHECK(engine.setWarningOptions(warnOpts).empty());
    REQUIRE(!engine.addIgnorePaths(getU8Str(canonSupp)));

    auto wm = std::make_shared<WaiverManager>();
    CHECK(wm->loadFromFile(waiverToml.path, engine).empty());
    engine.setWaiverManager(wm);

    auto client = std::make_shared<TextDiagnosticClient>();
    client->showColors(false);
    engine.addClient(client);

    engine.issue(comp.getAllDiagnostics());
    CHECK(engine.getNumWarnings() == 1);
    CHECK(wm->getAppliedCount() == 1);
    CHECK(client->getString().find("z.sv") != std::string::npos);
}

TEST_CASE("SourceManager - getSortKey shifts default BufferIDs") {
    fs::path customPath = fs::path(findTestDir()) / "test.sv";

    SourceManager sm;
    auto defBuf1 = sm.assignText("def1.svh", "wire d1;\n");
    auto defBuf2 = sm.assignText("def2.svh", "wire d2;\n");
    auto customBuf = sm.readSource(customPath, nullptr, /* sortKey */ 1);
    REQUIRE(customBuf.has_value());

    CHECK(sm.getSortKey(defBuf1.id) == (uint64_t(defBuf1.id.getId()) << 32));
    CHECK(sm.getSortKey(defBuf2.id) == (uint64_t(defBuf2.id.getId()) << 32));
    CHECK(sm.getSortKey(customBuf->id) == 1);
    CHECK(sm.getSortKey(BufferID()) == 0);

    // Even though defBuf1 has BufferID == 1 (matching custom sortKey == 1) and
    // a smaller byte offset, customBuf must sort before defBuf1.
    Diagnostics diags;
    diags.add(diag::ExpectedIdentifier, SourceLocation(defBuf1.id, 2));
    diags.add(diag::ExpectedIdentifier, SourceLocation(customBuf->id, 10));
    diags.sort(sm);
    REQUIRE(diags.size() == 2);
    CHECK(diags[0].location.buffer() == customBuf->id);
    CHECK(diags[1].location.buffer() == defBuf1.id);
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("SourceManager - concurrent header, expansion, and line lookups") {
    fs::path dataDir = findTestDir();

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories(getU8Str(dataDir)));

    auto rootBuf = sm.readSource(getU8Str(dataDir / "test.sv"));
    REQUIRE(rootBuf);

    constexpr int NumThreads = 16;
    std::atomic<int> startBarrier{0};
    std::vector<int> threadOk(NumThreads, 0);
    std::vector<std::thread> threads;
    for (int t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1);
            while (startBarrier.load() < NumThreads)
                std::this_thread::yield();
            bool ok = true;
            for (int k = 0; k < 25; ++k) {
                auto h = sm.readHeader("include.svh", SourceLocation(rootBuf->id, 0), nullptr,
                                       false);
                if (!h || h->data.empty()) {
                    ok = false;
                    continue;
                }
                size_t nl1 = h->data.find('\n');
                size_t nl2 = nl1 == std::string_view::npos ? nl1 : h->data.find('\n', nl1 + 1);
                if (nl2 == std::string_view::npos || nl2 + 1 >= h->data.size()) {
                    ok = false;
                    continue;
                }
                SourceLocation orig(h->id, nl1 + 1);
                SourceLocation expLoc = sm.createExpansionLoc(
                    orig,
                    SourceRange(SourceLocation(rootBuf->id, 0), SourceLocation(rootBuf->id, 4)),
                    "VAL"sv);
                if (!sm.isMacroLoc(expLoc))
                    ok = false;
                if (sm.getMacroName(expLoc) != "VAL")
                    ok = false;
                if (sm.getFullyOriginalLoc(expLoc) != orig)
                    ok = false;
                if (sm.getLineNumber(SourceLocation(h->id, nl2 + 1)) != 3)
                    ok = false;
                if (sm.getRawFileName(h->id).empty())
                    ok = false;
            }
            threadOk[t] = ok ? 1 : 0;
        });
    }
    for (auto& th : threads)
        th.join();

    for (int t = 0; t < NumThreads; ++t) {
        CHECK(threadOk[t] != 0);
    }
}
#endif

TEST_CASE("SourceManager Memory Benchmark") {
    SourceManager manager;

    std::vector<std::string> mockDirs;
    for (int i = 0; i < 100; i++) {
        for (int j = 0; j < 10; j++) {
            mockDirs.push_back("/workspace/project/src/module_" + std::to_string(i) + "/sub_" +
                               std::to_string(j));
        }
    }

    for (const auto& dir : mockDirs) {
        manager.assignText(dir + "/file_a.v", "module a; endmodule");
        manager.assignText(dir + "/file_b.v", "module b; endmodule");
    }

    std::vector<std::filesystem::path> includePaths;
    for (const auto& d : mockDirs)
        includePaths.emplace_back(d);

    (void)manager.readHeader("missing_header.svh", SourceLocation(), nullptr, false, includePaths);

    size_t totalBytes = manager.getMemoryUsage();
    size_t pathPoolBytes =
        slang::detail::SourceManagerTestAccess::fileManager(manager).getPathInternerMemoryUsage();

    CHECK(totalBytes > 0);
    CHECK(pathPoolBytes > 0);
}

TEST_CASE("SourceManager Symlink Deduplication") {
    TempDir tempDir("slang_sm_symlink_dedup");
    auto realFile = tempDir.path / "slang_real_file.svh";
    auto symlinkFile = tempDir.path / "slang_link_file.svh";

    {
        std::ofstream out(realFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module a; endmodule\n";
    }

    std::error_code ec;
    fs::create_symlink(realFile, symlinkFile, ec);
    if (ec) {
#if defined(_WIN32) || defined(__wasi__)
        return;
#else
        REQUIRE(!ec);
#endif
    }

    SourceManager manager;
    auto buffer1 = manager.readSource(getU8Str(realFile));
    REQUIRE(buffer1);

    auto buffer2 = manager.readSource(getU8Str(symlinkFile));
    REQUIRE(buffer2);

    CHECK(buffer1->data.data() == buffer2->data.data());

    CHECK(manager.getFileEntryRefForID(buffer1->id).getPath() == getU8Str(realFile));
    CHECK(manager.getFileEntryRefForID(buffer2->id).getPath() == getU8Str(symlinkFile));

    fs::path expectedCanon = fs::weakly_canonical(realFile, ec);
    REQUIRE(!ec);
#if defined(_MSC_VER)
#    pragma warning(push)
#    pragma warning(disable : 4996)
#elif defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic push
#    pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
    CHECK(manager.getFullPath(buffer1->id) == expectedCanon);
    CHECK(manager.getFullPath(buffer2->id) == expectedCanon);
#if defined(_MSC_VER)
#    pragma warning(pop)
#elif defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic pop
#endif
    CHECK(manager.getCanonicalPath(buffer1->id) == getU8Str(expectedCanon));
    CHECK(manager.getCanonicalPath(SourceLocation(buffer2->id, 0)) == getU8Str(expectedCanon));
    CHECK(manager.getRawFileName(buffer1->id) != manager.getRawFileName(buffer2->id));

    manager.setDisableProximatePaths(true);
#if defined(_MSC_VER)
#    pragma warning(push)
#    pragma warning(disable : 4996)
#elif defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic push
#    pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
    CHECK(manager.getFullPath(buffer2->id) == fs::path(getU8Str(symlinkFile)));
#if defined(_MSC_VER)
#    pragma warning(pop)
#elif defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic pop
#endif
}

TEST_CASE("Out-of-directory compilation CWD") {
    std::error_code ec;
    fs::path workDir = fs::path(findTestDir()) / "basepath";
    fs::path srcFile = fs::weakly_canonical(fs::path(findTestDir()) / "library" / "pkg.sv", ec);
    REQUIRE(!ec);

    ScopedCwd cwdGuard(workDir);

    SourceManager manager;
    auto buffer = manager.readSource(getU8Str(srcFile));
    REQUIRE(buffer);

    auto fileName = manager.getRawFileName(buffer->id);
    std::string expectedSrcProximate = getU8Str(srcFile.lexically_proximate(cwdGuard.currentPath));
    CHECK(!fileName.empty());
    CHECK(fileName == expectedSrcProximate);

    auto resolvedPath = manager.getFileEntryRefForID(buffer->id).getPath();
    CHECK(resolvedPath == getU8Str(srcFile));

    auto buffer2 = manager.readSource(getU8Str(srcFile));
    REQUIRE(buffer2);
    CHECK(buffer->data.data() == buffer2->data.data());

    auto localFile = cwdGuard.currentPath / "inc" / "outer_hdr.svh";
    auto localBuf = manager.readSource(getU8Str(localFile));
    REQUIRE(localBuf);

    auto localName = manager.getRawFileName(localBuf->id);
    CHECK(localName == getU8Str(fs::path("inc") / "outer_hdr.svh"));

    manager.setDisableProximatePaths(true);
    auto localNameAbs = manager.getRawFileName(localBuf->id);
    CHECK(localNameAbs == getU8Str(localFile));
}

TEST_CASE("SourceManager missing file read handling") {
    SourceManager manager;
    auto buffer = manager.readSource("non_existent_file.sv");
    REQUIRE(!buffer);

    CHECK(manager.isCached("non_existent_file.sv"));

    auto buffer2 = manager.readSource("non_existent_file.sv");
    REQUIRE(!buffer2);
    CHECK(buffer.error() == buffer2.error());
}

TEST_CASE("SourceManager and Lexer - physical null sentinel and getSourceLine") {
    TempFile noNewline("module m; endmodule", ".sv");

    SourceManager sm;
    auto buf = sm.readSource(getU8Str(noNewline.path));
    REQUIRE(buf);
    CHECK(buf->data.size() == 20);
    CHECK(buf->data.back() == '\0');
    CHECK(sm.getSourceText(buf->id).size() == 20);
    CHECK(sm.getSourceText(buf->id).back() == '\0');
    CHECK(sm.getSourceLine(SourceLocation(buf->id, 0)) == "module m; endmodule");

    BumpAllocator alloc;
    Diagnostics diags;
    Lexer lexer(*buf, alloc, diags, sm);
    while (lexer.lex().kind != TokenKind::EndOfFile) {
    }
    REQUIRE(diags.size() == 1);
    CHECK(diags[0].code == diag::NewlineEOF);

    fs::path withNewline = fs::path(findTestDir()) / "library" / "pkg.sv";
    auto bufNl = sm.readSource(getU8Str(withNewline));
    REQUIRE(bufNl);
    Diagnostics diagsNl;
    Lexer lexerNl(*bufNl, alloc, diagsNl, sm);
    while (lexerNl.lex().kind != TokenKind::EndOfFile) {
    }
    CHECK(diagsNl.empty());

    if (fs::exists("/dev/null")) {
        auto emptyBuf = sm.readSource("/dev/null");
        REQUIRE(emptyBuf);
        CHECK(emptyBuf->data.size() == 1);
        CHECK(emptyBuf->data[0] == '\0');
        BumpAllocator emptyAlloc;
        Diagnostics emptyDiags;
        Lexer emptyLexer(*emptyBuf, emptyAlloc, emptyDiags, sm);
        CHECK(emptyLexer.lex().kind == TokenKind::EndOfFile);
        CHECK(emptyDiags.empty());
    }
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("SourceManager - concurrent getLineNumber and getMemoryUsage") {
    constexpr int NumIterations = 8;
    for (int iter = 0; iter < NumIterations; ++iter) {
        SourceManager sm;
        std::vector<SourceBuffer> bufs;
        std::string body;
        for (int l = 0; l < 100; ++l) {
            body += "wire w" + std::to_string(l) + ";\n";
        }
        for (int f = 0; f < 4; ++f) {
            bufs.push_back(sm.assignText(
                "mem_line_" + std::to_string(iter) + "_" + std::to_string(f) + ".sv", body));
        }

        constexpr int NumThreads = 8;
        std::atomic<int> startBarrier{0};
        std::vector<size_t> observedLines(NumThreads, 0);
        std::vector<size_t> observedMem(NumThreads, 0);
        std::vector<int> memMonotonic(NumThreads, 1);
        std::vector<std::thread> threads;
        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1);
                while (startBarrier.load() < NumThreads)
                    std::this_thread::yield();
                if (t % 2 == 0) {
                    observedLines[t] = sm.getLineNumber(
                        SourceLocation(bufs[t % bufs.size()].id, body.size() - 2));
                    observedMem[t] = sm.getMemoryUsage();
                }
                else {
                    size_t beforeMem = sm.getMemoryUsage();
                    observedLines[t] = sm.getLineNumber(
                        SourceLocation(bufs[t % bufs.size()].id, body.size() - 2));
                    size_t afterMem = sm.getMemoryUsage();
                    memMonotonic[t] = (afterMem >= beforeMem) ? 1 : 0;
                    observedMem[t] = afterMem;
                }
            });
        }
        for (auto& th : threads)
            th.join();

        for (int t = 0; t < NumThreads; ++t) {
            CHECK(observedLines[t] == 100);
            CHECK(observedMem[t] > 0);
            CHECK(memMonotonic[t] == 1);
        }
    }
}
#endif

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("SourceManager - local include from stdin resolves relative to CWD") {
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "nested");

    int pipeFds[2] = {-1, -1};
    REQUIRE(::pipe(pipeFds) == 0);
    int savedStdin = ::dup(STDIN_FILENO);
    REQUIRE(savedStdin >= 0);
    ScopeGuard restoreStdin([&]() {
        ::dup2(savedStdin, STDIN_FILENO);
        ::close(savedStdin);
        if (pipeFds[0] >= 0)
            ::close(pipeFds[0]);
        if (pipeFds[1] >= 0)
            ::close(pipeFds[1]);
    });

    const std::string stdinText = "`include \"macro.svh\"\n";
    REQUIRE(::write(pipeFds[1], stdinText.data(), stdinText.size()) ==
            static_cast<ssize_t>(stdinText.size()));
    ::close(pipeFds[1]);
    pipeFds[1] = -1;
    REQUIRE(::dup2(pipeFds[0], STDIN_FILENO) >= 0);
    ::close(pipeFds[0]);
    pipeFds[0] = -1;

    SourceManager sm;
    auto stdinBuf = sm.readSource("-");
    REQUIRE(stdinBuf.has_value());
    auto hdr = sm.readHeader("macro.svh", SourceLocation(stdinBuf->id, 0), nullptr, false, {});
    REQUIRE(hdr.has_value());
    CHECK(hdr->data.find("FOO") != std::string_view::npos);
}
#endif

TEST_CASE("SourceManager - addMacroPrefixMapping anchors relative prefix to baseCwd") {
    fs::path baseDir = fs::path(findTestDir()) / "basepath";
    fs::path otherDir = fs::path(findTestDir()) / "library";
    std::error_code ec;

    ScopedCwd cwdGuard(baseDir);

    SourceManager sm;
    // Move process CWD after SourceManager captured baseCwd, before adding the relative prefix.
    fs::current_path(otherDir, ec);
    REQUIRE(!ec);

    sm.addMacroPrefixMapping("inc", "MAPPED");
    auto buf = sm.readSource("inc/outer_hdr.svh");
    REQUIRE(buf.has_value());
    CHECK(sm.getPathForFileMacro(SourceLocation(buf->id, 0)) ==
          getU8Str(fs::path("MAPPED") / "outer_hdr.svh"));
}

TEST_CASE("SourceManager - getRawFileName strips single-dot segments and preserves ..") {
    // Matches Clang's llvm::sys::path::remove_dots(..., /*remove_dot_dot=*/false):
    // redundant '.' segments are stripped while '..' components are preserved so
    // paths traversing out of symlinks remain valid on POSIX.
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");

    SourceManager sm;
    const std::string expected = getU8Str(fs::path("inner") / "sub_inc" / ".." / "inner_mod.sv");
    auto relBuf = sm.readSource("./inner/./sub_inc/.././inner_mod.sv");
    REQUIRE(relBuf.has_value());
    CHECK(sm.getRawFileName(relBuf->id) == expected);
    CHECK(sm.getFileName(SourceLocation(relBuf->id, 0)) == expected);

    const std::string absInput = getU8Str(cwdGuard.currentPath / "." / "inner" / "." / "sub_inc" /
                                          ".." / "." / "inner_mod.sv");
    auto absBuf = sm.readSource(absInput);
    REQUIRE(absBuf.has_value());
    CHECK(sm.getRawFileName(absBuf->id) == expected);
    CHECK(sm.getFileName(SourceLocation(absBuf->id, 0)) == expected);

    sm.setDisableProximatePaths(true);
    CHECK(sm.getRawFileName(relBuf->id) == "./inner/./sub_inc/.././inner_mod.sv");
    CHECK(sm.getRawFileName(absBuf->id) == absInput);
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("SourceManager - getRawFileName preserves .. across symlinked directories") {
    // Matches Clang's llvm::sys::path::remove_dots(..., /*remove_dot_dot=*/false):
    // collapsing '<symlink>/..' lexically would yield a nonexistent path when the
    // symlink target lives outside the symlink's parent directory.
    TempDir tempDir("slang_sm_symlink_dotdot");
    std::error_code ec;
    fs::path targetAxi = tempDir.path / "shared" / "vip" / "axi";
    fs::path targetCommon = tempDir.path / "shared" / "vip" / "common";
    fs::path wsDir = tempDir.path / "workspace";
    fs::path ipDir = wsDir / "ip";
    REQUIRE(fs::create_directories(targetAxi, ec));
    REQUIRE(fs::create_directories(targetCommon, ec));
    REQUIRE(fs::create_directories(ipDir, ec));

    fs::path hdrFile = targetCommon / "hdr.svh";
    {
        std::ofstream out(hdrFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "`define SYM_DOTDOT_HDR 1\n";
    }
    fs::create_directory_symlink(fs::path("..") / ".." / "shared" / "vip" / "axi", ipDir / "axi",
                                 ec);
    REQUIRE(!ec);

    ScopedCwd cwdGuard(wsDir);
    SourceManager sm;

    auto relBuf = sm.readSource("./ip/./axi/../common/./hdr.svh");
    REQUIRE(relBuf.has_value());
    std::string_view relName = sm.getRawFileName(relBuf->id);
    CHECK(relName == "ip/axi/../common/hdr.svh");
    CHECK(sm.getFileName(SourceLocation(relBuf->id, 0)) == "ip/axi/../common/hdr.svh");
    CHECK(fs::exists(relName, ec));
    CHECK(!fs::exists("ip/common/hdr.svh", ec));
    std::error_code relEc;
    std::error_code hdrEc;
    auto canonRel = fs::weakly_canonical(relName, relEc);
    auto canonHdr = fs::weakly_canonical(hdrFile, hdrEc);
    CHECK(!relEc);
    CHECK(!hdrEc);
    CHECK(canonRel == canonHdr);

    auto absBuf = sm.readSource(
        getU8Str(cwdGuard.currentPath / "ip" / "." / "axi" / ".." / "common" / "." / "hdr.svh"));
    REQUIRE(absBuf.has_value());
    std::string_view absName = sm.getRawFileName(absBuf->id);
    CHECK(absName == "ip/axi/../common/hdr.svh");
    CHECK(sm.getFileName(SourceLocation(absBuf->id, 0)) == "ip/axi/../common/hdr.svh");
    CHECK(fs::exists(absName, ec));
}
#endif

TEST_CASE("SourceManager - assignBuffer strips trailing null and clears source vector") {
    SourceManager sm;
    SmallVector<char> raw;
    std::string_view text = "module ab; endmodule\n";
    raw.insert(raw.end(), text.begin(), text.end());
    raw.push_back('\0');

    auto buf = sm.assignBuffer("assigned_buf.sv", std::move(raw));
    CHECK(raw.empty());
    CHECK(buf.data.size() == text.size() + 1);
    CHECK(buf.data.substr(0, text.size()) == text);
    CHECK(buf.data.back() == '\0');
}

TEST_CASE("SourceManager - addLineDirective proximate and replace_filename resolution") {
    // 1. disableProximatePaths = true preserves parent dir via replace_filename.
    {
        SourceManager sm;
        sm.setDisableProximatePaths(true);
        auto buf = sm.assignText("subdir/top.sv", "line1\nline2\n");
        sm.addLineDirective(SourceLocation(buf.id, 6), 10, "gen.sv", 0);
        CHECK(sm.getFileName(SourceLocation(buf.id, 6)) == "subdir/gen.sv");
    }

    // 2. disableProximatePaths = false applies lexically_proximate against CWD.
    {
        ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");
        fs::path realCwd = cwdGuard.currentPath;

        SourceManager sm;
        auto buf = sm.assignText("top.sv", "line1\nline2\n");
        sm.addLineDirective(SourceLocation(buf.id, 0), 10, getU8Str(realCwd / "inc" / "gen.sv"), 0);
        CHECK(sm.getFileName(SourceLocation(buf.id, 0)) == getU8Str(fs::path("inc") / "gen.sv"));

        auto buf2 = sm.assignText("top2.sv", "line1\nline2\n");
        std::string outsideAbs = getU8Str(realCwd.parent_path() / "outside" / "ext.sv");
        std::string expectedOutside = getU8Str(fs::path(outsideAbs).lexically_proximate(realCwd));
        sm.addLineDirective(SourceLocation(buf2.id, 0), 20, outsideAbs, 0);
        CHECK(sm.getFileName(SourceLocation(buf2.id, 0)) == expectedOutside);
    }
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("SourceManager - resolveHeader inside execute-only 0111 directory") {
    if (::geteuid() != 0) {
        TempDir tempDir("slang_sm_exec_dir_test");
        auto incDir = tempDir.path / "exec_only_inc";
        std::error_code ec;
        fs::create_directories(incDir, ec);
        REQUIRE(!ec);

        auto hdr = incDir / "hdr.svh";
        {
            std::ofstream out(hdr, std::ios::binary);
            out << "localparam int X = 7;\n";
        }

        std::string incDirStr = getU8Str(incDir);
        REQUIRE(::chmod(incDirStr.c_str(), 0111) == 0);
        ScopeGuard restore([&]() { ::chmod(incDirStr.c_str(), 0755); });

        SourceManager sm;
        CHECK(!sm.addUserDirectories(incDirStr));
        auto res = sm.readHeader("hdr.svh", SourceLocation(), nullptr, false);
        REQUIRE(res);
        CHECK(res->data.starts_with("localparam int X = 7;"));
    }
}
#endif

TEST_CASE("SourceManager - virtual headers resolve inside populated include dirs") {
    fs::path baseDir = fs::path(findTestDir()) / "basepath";

    SourceManager sm;
    sm.setDisableProximatePaths(true);
    REQUIRE(!sm.addUserDirectories(getU8Str(baseDir)));
    REQUIRE(!sm.addSystemDirectories(getU8Str(baseDir)));

    std::string virtPath = getU8Str(baseDir / "virt.svh");
    std::string nestedVirtPath = getU8Str(baseDir / "inc" / "nested_virt.svh");
    sm.assignText(virtPath, "int virt_var;\n");
    sm.assignText(nestedVirtPath, "int nested_var;\n");

    auto h1 = sm.readHeader("virt.svh", SourceLocation(), nullptr, false);
    REQUIRE(h1);
#if defined(_MSC_VER)
#    pragma warning(push)
#    pragma warning(disable : 4996)
#elif defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic push
#    pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#endif
    CHECK(sm.getFullPath(h1->id) == virtPath);

    auto h2 = sm.readHeader("inc/nested_virt.svh", SourceLocation(), nullptr, false);
    REQUIRE(h2);
    CHECK(sm.getFullPath(h2->id) == nestedVirtPath);

    auto hSys = sm.readHeader("virt.svh", SourceLocation(), nullptr, true);
    REQUIRE(hSys);
    CHECK(sm.getFullPath(hSys->id) == virtPath);
#if defined(_MSC_VER)
#    pragma warning(pop)
#elif defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic pop
#endif

    CHECK(!sm.readHeader("no_such_virt.svh", SourceLocation(), nullptr, false));

    auto rootBuf = sm.assignText(getU8Str(baseDir / "root.sv"),
                                 "module m;\n`include \"virt.svh\"\n`include "
                                 "\"inc/nested_virt.svh\"\nendmodule\n");
    auto tree = SyntaxTree::fromBuffer(rootBuf, sm);
    CHECK(tree->diagnostics().empty());
    CHECK(tree->getSourceBufferIds().size() == 3);
}

TEST_CASE("SourceManager - local includes from virtual buffers") {
    // 1. Bare virtual buffers including each other
    {
        SourceManager sm;
        auto rootBuf = sm.assignText("fake-include1.svh",
                                     "module m;\n`include \"fake-include2.svh\"\nendmodule\n");
        sm.assignText("fake-include2.svh", "logic x;\n");
        auto tree = SyntaxTree::fromBuffer(rootBuf, sm);
        CHECK(tree->diagnostics().empty());
        REQUIRE(tree->getSourceBufferIds().size() == 2);
        CHECK(sm.getFileEntryRefForID(tree->getSourceBufferIds()[1]).getPath() ==
              "fake-include2.svh");
    }

    // 2. Virtual buffer under non-existent directory including sibling
    {
        SourceManager sm;
        auto rootBuf = sm.assignText("nonexistent_vdir/root.sv",
                                     "module m;\n`include \"hdr.svh\"\nendmodule\n");
        sm.assignText("nonexistent_vdir/hdr.svh", "logic y;\n");
        auto tree = SyntaxTree::fromBuffer(rootBuf, sm);
        CHECK(tree->diagnostics().empty());
        REQUIRE(tree->getSourceBufferIds().size() == 2);
        CHECK(sm.getFileEntryRefForID(tree->getSourceBufferIds()[1]).getPath() ==
              "nonexistent_vdir/hdr.svh");
    }

    // 3. Bare virtual buffer falling back to CWD for relative disk header
    {
        ScopedCwd cwdGuard(fs::path(findTestDir()) / "nested");

        SourceManager sm;
        auto rootBuf = sm.assignText("bare_root.sv",
                                     "module m;\n`include \"macro.svh\"\nendmodule\n");
        auto tree = SyntaxTree::fromBuffer(rootBuf, sm);
        CHECK(tree->diagnostics().empty());
        CHECK(tree->getSourceBufferIds().size() == 2);
    }
}

TEST_CASE("SourceManager - addUserDirectories propagates cached directory lookup "
          "error") {
    TempDir tempDir("slang_sm_adddir_err_test");
    auto lateDir = tempDir.path / "created_later";
    std::string lateDirStr = getU8Str(lateDir);

    SourceManager sm;
    // Pre-cache a negative directory lookup before creating the directory.
    auto pre = slang::detail::SourceManagerTestAccess::fileManager(sm).getDirectoryRef(lateDirStr);
    CHECK(!pre.has_value());

    std::error_code ec;
    fs::create_directories(lateDir, ec);
    REQUIRE(!ec);

    std::error_code addEc = sm.addUserDirectories(lateDirStr);
    CHECK(addEc);
    CHECK(addEc == pre.error());
}

TEST_CASE("SourceManager - virtual additionalIncludePaths, library dirs, and "
          "dot-relative includes") {
    // 1. Virtual-only PreprocessorOptions::additionalIncludePaths
    {
        SourceManager sm;
        sm.assignText("/virtual_inc/vhdr.svh", "`define VIRT_INC_HDR 1\n");
        auto rootBuf = sm.assignText("inc_opt_root.sv",
                                     "module m_opt;\n`include \"vhdr.svh\"\n`include "
                                     "\"./vhdr.svh\"\nint x = `VIRT_INC_HDR;\nendmodule\n");
        Bag options;
        options.insertOrGet<parsing::PreprocessorOptions>().additionalIncludePaths.push_back(
            "/virtual_inc");
        auto tree = SyntaxTree::fromBuffer(rootBuf, sm, options);
        CHECK(tree->diagnostics().empty());
        CHECK(tree->getSourceBufferIds().size() == 3);
    }

    // 2. Virtual-only SourceLibrary::includeDirs
    {
        SourceManager sm;
        SourceLibrary vlib;
        vlib.name = "vlib";
        vlib.includeDirs.push_back("/virtual_lib_inc");
        sm.assignText("/virtual_lib_inc/lib_vhdr.svh", "logic lib_v;\n");
        auto rootBuf = sm.assignText("lib_root.sv",
                                     "module m_lib;\n`include \"lib_vhdr.svh\"\n`include "
                                     "\"./lib_vhdr.svh\"\nendmodule\n",
                                     SourceLocation(), &vlib);
        auto tree = SyntaxTree::fromBuffer(rootBuf, sm);
        CHECK(tree->diagnostics().empty());
        CHECK(tree->getSourceBufferIds().size() == 3);
    }

    // 3. Dot-relative virtual includes (virtual dirs, bare, and inside disk -I)
    {
        SourceManager sm;
        sm.assignText("nonexistent_vdir/hdr.svh", "logic v_hdr;\n");
        sm.assignText("bare_hdr.svh", "logic v_bare;\n");
        auto dotRoot = sm.assignText("nonexistent_vdir/dot_root.sv",
                                     "module m_dot;\n`include \"./hdr.svh\"\nendmodule\n");
        auto parentRoot = sm.assignText("nonexistent_vdir/sub/parent_root.sv",
                                        "module m_parent;\n`include \"../hdr.svh\"\nendmodule\n");
        auto bareRoot = sm.assignText("bare_dot_root.sv",
                                      "module m_bare;\n`include \"./bare_hdr.svh\"\nendmodule\n");
        CHECK(SyntaxTree::fromBuffer(dotRoot, sm)->diagnostics().empty());
        CHECK(SyntaxTree::fromBuffer(parentRoot, sm)->diagnostics().empty());
        CHECK(SyntaxTree::fromBuffer(bareRoot, sm)->diagnostics().empty());

        fs::path baseDir = fs::path(findTestDir()) / "basepath";
        REQUIRE(!sm.addUserDirectories(getU8Str(baseDir)));
        sm.assignText(getU8Str(baseDir / "disk_virt.svh"), "logic dv;\n");
        auto diskVirtRoot = sm.assignText("disk_virt_root.sv",
                                          "module m_dv;\n`include \"./disk_virt.svh\"\n`include "
                                          "\"disk_virt.svh\"\nendmodule\n");
        auto tree = SyntaxTree::fromBuffer(diskVirtRoot, sm);
        CHECK(tree->diagnostics().empty());
        CHECK(tree->getSourceBufferIds().size() == 3);
    }

    // 4. Bare virtual local probe miss does not poison subsequent assignText
    {
        ScopedCwd cwdGuard(fs::path(findTestDir()) / "library");

        SourceManager sm;
        auto missRoot = sm.assignText("late_miss_root.sv",
                                      "module m_miss;\n`include \"late_virtual.svh\"\nendmodule\n");
        auto missTree = SyntaxTree::fromBuffer(missRoot, sm);
        CHECK(!missTree->diagnostics().empty());
        CHECK(!sm.isCached("late_virtual.svh"));

        auto lateBuf = sm.assignText("late_virtual.svh", "logic assigned_later;\n");
        CHECK(lateBuf);
        auto hitRoot = sm.assignText("late_hit_root.sv",
                                     "module m_hit;\n`include \"late_virtual.svh\"\nendmodule\n");
        CHECK(SyntaxTree::fromBuffer(hitRoot, sm)->diagnostics().empty());
    }
}

TEST_CASE("SourceManager - addUserDirectories does not retain partial glob matches "
          "on error") {
    TempDir tempDir("slang_sm_partial_glob_test");
    std::error_code ec;
    fs::path root = tempDir.path / "root";
    fs::path good = root / "good";

    SourceManager sm;
    // Pre-cache a negative directory lookup on `root` while `good` remains
    // uncached. With "..." globbing, `svGlob` emits subdirectory `good` before
    // `root`, so a partial-failure bug would leave `good` in `userDirectories`.
    auto pre = slang::detail::SourceManagerTestAccess::fileManager(sm).getDirectoryRef(
        getU8Str(root));
    REQUIRE(!pre.has_value());

    fs::create_directories(good, ec);
    REQUIRE(!ec);
    {
        std::ofstream out(good / "a.svh", std::ios::binary);
        out << "logic from_good;\n";
    }

    std::error_code addEc = sm.addUserDirectories(getU8Str(root / "..."));
    CHECK(addEc);
    CHECK(addEc == pre.error());
    CHECK(!sm.readHeader("a.svh", SourceLocation(), nullptr, false, {}).has_value());
}

TEST_CASE("SourceManager - resolveHeader finds bare virtual file via -I .") {
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "library");

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories("."));
    auto topBuf = sm.readSource("pkg.sv");
    REQUIRE(topBuf.has_value());

    auto virtHdr = sm.assignText("bare_virt_hdr.svh", "`define BARE_VIRT 1\n");
    REQUIRE(slang::detail::SourceManagerTestAccess::fileManager(sm).hasVirtualFiles());

    auto resolved = sm.readHeader("bare_virt_hdr.svh", SourceLocation(topBuf->id, 0), nullptr,
                                  false, {});
    REQUIRE(resolved.has_value());
    CHECK(resolved->data.data() == virtHdr.data.data());
    CHECK(sm.getFileEntryRefForID(resolved->id).getFileEntry() ==
          sm.getFileEntryRefForID(virtHdr.id).getFileEntry());
}

TEST_CASE("SourceManager - resolveHeader finds virtual headers under existing disk "
          "subdirs") {
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");

    SourceManager sm;
    auto topBuf = sm.readSource("top.sv");
    REQUIRE(topBuf.has_value());

    auto subVirt = sm.assignText("inc/virt.svh", "`define SUB_VIRT 1\n");
    auto resolvedSub = sm.readHeader("inc/virt.svh", SourceLocation(topBuf->id, 0), nullptr, false,
                                     {});
    REQUIRE(resolvedSub.has_value());
    CHECK(resolvedSub->data.data() == subVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolvedSub->id).getFileEntry() ==
          sm.getFileEntryRefForID(subVirt.id).getFileEntry());

    std::string incDirStr = getU8Str(cwdGuard.currentPath);
    REQUIRE(!sm.addUserDirectories(incDirStr));

    auto dotVirt = sm.assignText(incDirStr + "/inc/dot_virt.svh", "`define DOT_VIRT 1\n");
    auto resolvedDot = sm.readHeader("inc/./dot_virt.svh", SourceLocation(topBuf->id, 0), nullptr,
                                     false, {});
    REQUIRE(resolvedDot.has_value());
    CHECK(resolvedDot->data.data() == dotVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolvedDot->id).getFileEntry() ==
          sm.getFileEntryRefForID(dotVirt.id).getFileEntry());

    auto upVirt = sm.assignText(incDirStr + "/up_virt.svh", "`define UP_VIRT 1\n");
    auto resolvedUp = sm.readHeader("inc/../up_virt.svh", SourceLocation(topBuf->id, 0), nullptr,
                                    false, {});
    REQUIRE(resolvedUp.has_value());
    CHECK(resolvedUp->data.data() == upVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolvedUp->id).getFileEntry() ==
          sm.getFileEntryRefForID(upVirt.id).getFileEntry());
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("SourceManager - resolveHeader finds virtual header in execute-only "
          "directory") {
    if (::geteuid() == 0) {
        return;
    }

    TempDir tempDir("slang_sm_exec_only_virtual_test");
    auto execOnlyDir = tempDir.path / "exec_only";
    std::error_code ec;
    fs::create_directories(execOnlyDir, ec);
    REQUIRE(!ec);

    std::string execOnlyStr = getU8Str(execOnlyDir);
    REQUIRE(::chmod(execOnlyStr.c_str(), 0111) == 0);
    ScopeGuard restoreMode([&]() { (void)::chmod(execOnlyStr.c_str(), 0755); });

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories(execOnlyStr));

    // Unnormalized virtual registration resolves via the pre-openCachedRef
    // virtual probe without touching disk or poisoning seenEntries with ENOENT.
    auto execVirt = sm.assignText(execOnlyStr + "/./exec_virt.svh", "`define EXEC_VIRT 1\n");

    auto resolved = sm.readHeader("exec_virt.svh", SourceLocation(), nullptr, false, {});
    REQUIRE(resolved.has_value());
    CHECK(resolved->data.data() == execVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolved->id).getFileEntry() ==
          sm.getFileEntryRefForID(execVirt.id).getFileEntry());
    CHECK(!sm.isCached(execOnlyStr + "/exec_virt.svh"));
}

TEST_CASE("SourceManager - virtual fallbacks ignore unloaded physical entries") {
    if (::geteuid() == 0) {
        return;
    }

    TempDir tempDir("slang_sm_unloaded_phys_test");
    auto secretHdr = tempDir.path / "secret.svh";
    {
        std::ofstream out(secretHdr, std::ios::binary);
        out << "`define SECRET 1\n";
    }
    std::string secretStr = getU8Str(secretHdr);
    REQUIRE(::chmod(secretStr.c_str(), 0000) == 0);
    ScopeGuard restoreMode([&]() { (void)::chmod(secretStr.c_str(), 0644); });

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
    // Register an unrelated virtual file so hasVirtualFiles() is true.
    sm.assignText("/unrelated_vdir/other.svh", "`define OTHER 1\n");

    // Pre-cache an unloaded physical entry (simulating metadata stat or EACCES read error).
    auto meta = slang::detail::SourceManagerTestAccess::fileManager(sm).getFileRef(
        secretStr, /* loadBuffer */ false);
    REQUIRE(meta.has_value());
    CHECK(!meta->isOpen());

    // Absolute and directory-relative header lookups must fail with permission_denied
    // rather than returning an unopened physical FileEntryRef or swallowing EACCES.
    auto absRes = sm.readHeader(secretStr, SourceLocation(), nullptr, false, {});
    CHECK(!absRes.has_value());
    CHECK(absRes.error() == std::errc::permission_denied);

    // Even when a later -I directory holds a readable header of the same name,
    // permission_denied from the earlier directory propagates immediately.
    auto fallbackDir = tempDir.path / "fallback";
    std::error_code ec;
    fs::create_directories(fallbackDir, ec);
    REQUIRE(!ec);
    std::ofstream(fallbackDir / "secret.svh", std::ios::binary) << "`define FALLBACK 1\n";
    REQUIRE(!sm.addUserDirectories(getU8Str(fallbackDir)));

    auto relRes = sm.readHeader("secret.svh", SourceLocation(), nullptr, false, {});
    CHECK(!relRes.has_value());
    CHECK(relRes.error() == std::errc::permission_denied);
}
#endif

TEST_CASE("SourceManager - absolute include of bare-only virtual file") {
    SourceManager sm;
    // Register only a bare virtual filename.
    auto bareHdr = sm.assignText("bare_only_virtual_test.svh", "`define BARE_ONLY_VAL 99\n");
    REQUIRE(bareHdr);
    REQUIRE(slang::detail::SourceManagerTestAccess::fileManager(sm).hasVirtualFiles());

    std::string absBarePath = getU8Str(sm.getWorkingDirectory() / "bare_only_virtual_test.svh");
    auto resolved = sm.resolveHeader(absBarePath, SourceLocation(), nullptr, false);
    REQUIRE(resolved.has_value());
    CHECK(resolved->isVirtualFile());
    CHECK(resolved->getBufferView() == "`define BARE_ONLY_VAL 99\n");
}

TEST_CASE("SourceManager - resolveHeader continues past is_a_directory and not_a_directory") {
    TempDir tempDir("slang_sm_non_enoent_fallthrough");
    std::error_code ec;

    auto firstDir = tempDir.path / "first";
    auto secondDir = tempDir.path / "second";
    fs::create_directories(firstDir / "hdr.svh", ec); // subdirectory colliding with header name
    REQUIRE(!ec);
    fs::create_directories(secondDir / "sub", ec);
    REQUIRE(!ec);
    {
        // Regular file named "sub" in firstDir causes not_a_directory when probing
        // "sub/nested.svh".
        std::ofstream(firstDir / "sub", std::ios::binary) << "blocker\n";
        std::ofstream(secondDir / "hdr.svh", std::ios::binary) << "`define FALLBACK_HDR 1\n";
        std::ofstream(secondDir / "sub" / "nested.svh", std::ios::binary)
            << "`define FALLBACK_NESTED 2\n";
    }

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories(getU8Str(firstDir)));
    REQUIRE(!sm.addUserDirectories(getU8Str(secondDir)));

    auto res1 = sm.resolveHeader("hdr.svh", SourceLocation(), nullptr, false);
    REQUIRE(res1.has_value());
    CHECK(res1->getBufferView() == "`define FALLBACK_HDR 1\n");

    auto res2 = sm.resolveHeader("sub/nested.svh", SourceLocation(), nullptr, false);
    REQUIRE(res2.has_value());
    CHECK(res2->getBufferView() == "`define FALLBACK_NESTED 2\n");
}

TEST_CASE("SourceManager - relative directory probes match absolute virtual headers") {
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");

    SourceManager sm;
    // Register virtual headers by absolute path.
    auto absLocalVirt = sm.getWorkingDirectory() / "inner" / "local_virt.svh";
    auto absExtraVirt = sm.getWorkingDirectory() / "sys" / "extra_virt.svh";
    sm.assignText(getU8Str(absLocalVirt), "`define LOCAL_VIRT 10\n");
    sm.assignText(getU8Str(absExtraVirt), "`define EXTRA_VIRT 20\n");

    // Open physical top via relative path "inner/inner_mod.sv" (directoryRef path is "inner").
    auto topBuf = sm.readSource("inner/inner_mod.sv");
    REQUIRE(topBuf.has_value());

    // Local include from "inner/inner_mod.sv" resolves absolute-registered sibling virtual header.
    auto localRes = sm.resolveHeader("local_virt.svh", SourceLocation(topBuf->id, 0), nullptr,
                                     false);
    REQUIRE(localRes.has_value());
    CHECK(localRes->isVirtualFile());
    CHECK(localRes->getBufferView() == "`define LOCAL_VIRT 10\n");

    // Relative additionalIncludePaths entry "sys" resolves absolute-registered virtual header.
    const std::vector<fs::path> extraInc = {"sys"};
    auto extraRes = sm.resolveHeader("extra_virt.svh", SourceLocation(), nullptr, false, extraInc);
    REQUIRE(extraRes.has_value());
    CHECK(extraRes->isVirtualFile());
    CHECK(extraRes->getBufferView() == "`define EXTRA_VIRT 20\n");
}

TEST_CASE(
    "SourceManager - addUserDirectories anchors to baseCwd and getCanonicalPath invalid loc") {
    std::error_code ec;
    fs::path workA = fs::path(findTestDir()) / "basepath";
    fs::path workB = fs::path(findTestDir()) / "library";

    ScopedCwd cwdGuard(workA);

    SourceManager sm;
    // Move process CWD away after SourceManager captured workA as baseCwd.
    fs::current_path(workB, ec);
    REQUIRE(!ec);

    // Empty pattern remains a no-op (must not append baseCwd).
    REQUIRE(!sm.addUserDirectories(""));
    CHECK(!sm.resolveHeader("base_hdr.svh", SourceLocation(), nullptr, false).has_value());

    // Relative include directory resolves against baseCwd (workA/inc), not workB.
    REQUIRE(!sm.addUserDirectories("inc"));
    auto hdrRes = sm.resolveHeader("outer_hdr.svh", SourceLocation(), nullptr, false);
    REQUIRE(hdrRes.has_value());
    CHECK(hdrRes->getBufferView().starts_with("`define OUTER_VAL 22"));

    // Non-empty relative basePath ("inner") also anchors to baseCwd (workA/inner/sub_inc), not
    // workB.
    REQUIRE(!sm.addUserDirectories("sub_inc", fs::path("inner")));
    auto relHdrRes = sm.resolveHeader("inner_hdr.svh", SourceLocation(), nullptr, false);
    REQUIRE(relHdrRes.has_value());
    CHECK(relHdrRes->getBufferView().starts_with("`define INNER_VAL 11"));

    // Non-zero invalid BufferID returns empty view from getCanonicalPath(SourceLocation)
    // without triggering debug assertions.
    CHECK(sm.getCanonicalPath(SourceLocation(BufferID(999, "invalid"), 0)).empty());
}

TEST_CASE("SourceManager - getCanonicalPath overloads and lazy __FILE__ fast path") {
    fs::path physFile = fs::path(findTestDir()) / "library" / "pkg.sv";

    SourceManager sm;
    CHECK(sm.getCanonicalPath(BufferID()).empty());
    CHECK(sm.getCanonicalPath(SourceLocation::NoLocation).empty());

    auto buf = sm.readSource(getU8Str(physFile));
    REQUIRE(buf);
    auto entryRef = sm.getFileEntryRefForID(buf->id);
    REQUIRE(entryRef);

    // Without macro prefix mappings, getPathForFileMacro() returns the raw/proximate
    // name without triggering OS canonicalization on the underlying FileEntry.
    CHECK(sm.getPathForFileMacro(SourceLocation(buf->id, 0)) == sm.getRawFileName(buf->id));

#if !defined(_WIN32) && !defined(__wasi__)
    {
        TempDir tempDir("slang_sm_canon_overloads_test");
        auto target1 = tempDir.path / "target1.sv";
        auto target2 = tempDir.path / "target2.sv";
        auto linkPath = tempDir.path / "lazy_link.sv";
        std::ofstream(target1, std::ios::binary) << "module t1; endmodule\n";
        std::ofstream(target2, std::ios::binary) << "module t2; endmodule\n";
        std::error_code symEc;
        fs::create_symlink(target1, linkPath, symEc);
        REQUIRE(!symEc);

        auto linkBuf = sm.readSource(getU8Str(linkPath));
        REQUIRE(linkBuf);
        CHECK(sm.getPathForFileMacro(SourceLocation(linkBuf->id, 0)) ==
              sm.getRawFileName(linkBuf->id));

        // Repoint the symlink after getPathForFileMacro(): because canonicalPath
        // was not eagerly populated, the first getCanonicalPath() resolves target2.
        fs::remove(linkPath, symEc);
        REQUIRE(!symEc);
        fs::create_symlink(target2, linkPath, symEc);
        REQUIRE(!symEc);
        CHECK(sm.getCanonicalPath(linkBuf->id) == getU8Str(fs::weakly_canonical(target2, symEc)));
    }
#endif

    // Macro expansion locations resolve to the expansion-site file's canonical path.
    auto defBuf = sm.assignText("macro_defs.svh", "`define X 1\n");
    auto expLoc = sm.createExpansionLoc(
        SourceLocation(defBuf.id, 0),
        SourceRange(SourceLocation(buf->id, 0), SourceLocation(buf->id, 6)), "X"sv);
    std::error_code ec;
    std::string expectedCanon = getU8Str(fs::weakly_canonical(physFile, ec));
    REQUIRE(!ec);
    CHECK(sm.getCanonicalPath(expLoc.buffer()).empty());
    CHECK(sm.getCanonicalPath(expLoc) == expectedCanon);
    CHECK(sm.getCanonicalPath(buf->id) == expectedCanon);
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("SourceManager - concurrent include dirs, getCanonicalPath, and diagnostic directives") {
    std::error_code ec;
    fs::path dataDir = findTestDir();
    fs::path baseDir = dataDir / "basepath";

    const std::vector<fs::path> userDirs = {
        baseDir / "inc",
        baseDir / "inner",
        baseDir / "inner" / "sub_inc",
        baseDir / "a...b",
        baseDir / "a...b" / "dots_inc",
        baseDir / "libs",
    };
    const std::vector<fs::path> sysDirs = {
        baseDir / "sys",    dataDir / "library", dataDir / "nested",
        dataDir / "system", dataDir / "libtest", dataDir / "waivers",
    };

    auto mainFile = baseDir / "top.sv";
    const std::string expectedMainCanon = getU8Str(fs::weakly_canonical(mainFile, ec));
    REQUIRE(!ec);

    SourceManager sm;
    auto mainBuf = sm.readSource(getU8Str(mainFile));
    REQUIRE(mainBuf.has_value());

    constexpr int NumThreads = 12;
    std::atomic<int> startBarrier{0};
    std::vector<uint8_t> threadOk(NumThreads, 1);
    std::vector<std::thread> threads;

    // Seed initial directory so resolveHeader always has work immediately.
    REQUIRE(!sm.addUserDirectories(getU8Str(userDirs[0])));
    REQUIRE(!sm.addSystemDirectories(getU8Str(sysDirs[0])));

    for (int t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                std::this_thread::yield();

            if (t < 2) {
                for (size_t i = 1; i < userDirs.size(); ++i) {
                    if (t == 0) {
                        if (sm.addUserDirectories(getU8Str(userDirs[i])))
                            threadOk[t] = 0;
                    }
                    else {
                        if (sm.addSystemDirectories(getU8Str(sysDirs[i])))
                            threadOk[t] = 0;
                    }
                }
            }
            else if (t < 6) {
                for (int iter = 0; iter < 40; ++iter) {
                    auto uRes = sm.resolveHeader("outer_hdr.svh", SourceLocation(), nullptr, false);
                    auto sRes = sm.resolveHeader("sys_inc.svh", SourceLocation(), nullptr, true);
                    if (!uRes.has_value() || !sRes.has_value())
                        threadOk[t] = 0;
                    if (sm.getCanonicalPath(mainBuf->id) != expectedMainCanon)
                        threadOk[t] = 0;
                }
            }
            else if (t < 9) {
                for (int iter = 0; iter < 30; ++iter) {
                    sm.addDiagnosticDirective(SourceLocation(mainBuf->id,
                                                             static_cast<size_t>(t * 100 + iter)),
                                              "unused", DiagnosticSeverity::Ignored);
                }
            }
            else {
                for (int iter = 0; iter < 30; ++iter) {
                    size_t seen = 0;
                    sm.visitDiagnosticDirectives([&](BufferID buf, const auto& infos) {
                        if (buf == mainBuf->id)
                            seen += infos.size();
                    });
                    (void)seen;
                }
            }
        });
    }

    for (auto& th : threads)
        th.join();

    for (int t = 0; t < NumThreads; ++t) {
        CHECK(threadOk[t] != 0);
    }

    size_t totalDirectives = 0;
    sm.visitDiagnosticDirectives([&](BufferID buf, const auto& infos) {
        if (buf == mainBuf->id)
            totalDirectives += infos.size();
    });
    CHECK(totalDirectives == 90);
}
#endif

TEST_CASE("DiagnosticClient - showAbsPaths preserves virtual paths and "
          "canonicalizes relative files") {
    fs::path baseDir = fs::path(findTestDir()) / "basepath";
    auto relFile = baseDir / "supp.sv";
    auto lineMacroFile = baseDir / "diag_line_macro.sv";
    auto incWarnFile = baseDir / "diag_inc_warn.svh";
    auto incTopFile = baseDir / "diag_inc_top.sv";

    std::error_code ec;
    fs::path canonFile = fs::canonical(relFile, ec);
    REQUIRE(!ec);
    fs::path canonLineMacroFile = fs::canonical(lineMacroFile, ec);
    REQUIRE(!ec);
    fs::path canonIncWarnFile = fs::canonical(incWarnFile, ec);
    REQUIRE(!ec);
    fs::path canonIncTopFile = fs::canonical(incTopFile, ec);
    REQUIRE(!ec);

    ScopedCwd cwdGuard(baseDir);

    SourceManager sm;
    // Verify showAbsPaths(true) overrides setDisableProximatePaths(true) on both
    // TextDiagnosticClient and JsonDiagnosticClient.
    sm.setDisableProximatePaths(true);
    auto virtBuf = sm.assignText("virt_diag.sv",
                                 "module m_virt; logic [3:0] a; logic [1:0] w = a; endmodule\n");
    auto virtTree = SyntaxTree::fromBuffer(virtBuf, sm);
    auto relTreeRes = SyntaxTree::fromFile("supp.sv", sm);
    REQUIRE(relTreeRes.has_value());
    auto lineMacroTreeRes = SyntaxTree::fromFile("diag_line_macro.sv", sm);
    REQUIRE(lineMacroTreeRes.has_value());
    auto incTreeRes = SyntaxTree::fromFile("diag_inc_top.sv", sm);
    REQUIRE(incTreeRes.has_value());

    Compilation comp;
    comp.addSyntaxTree(virtTree);
    comp.addSyntaxTree(*relTreeRes);
    comp.addSyntaxTree(*lineMacroTreeRes);
    comp.addSyntaxTree(*incTreeRes);

    DiagnosticEngine engine(sm);
    const std::vector<std::string> warnOpts = {"width-trunc"};
    CHECK(engine.setWarningOptions(warnOpts).empty());

    auto textClient = std::make_shared<TextDiagnosticClient>();
    textClient->showAbsPaths(true);
    textClient->showColors(false);
    engine.addClient(textClient);

    auto relTextClient = std::make_shared<TextDiagnosticClient>();
    relTextClient->showAbsPaths(false);
    relTextClient->showColors(false);
    engine.addClient(relTextClient);

    JsonWriter jsonWriter;
    jsonWriter.startArray();
    auto jsonClient = std::make_shared<JsonDiagnosticClient>(jsonWriter);
    jsonClient->showAbsPaths(true);
    engine.addClient(jsonClient);

    engine.issue(comp.getAllDiagnostics());
    jsonWriter.endArray();
    CHECK(engine.getNumWarnings() == 5);

    std::string canonStr = getU8Str(canonFile);
    std::string canonLmStr = getU8Str(canonLineMacroFile);
    std::string canonIncWarnStr = getU8Str(canonIncWarnFile);
    std::string canonIncTopStr = getU8Str(canonIncTopFile);
    std::string rendered = textClient->getString();
    CHECK(rendered.find("virt_diag.sv:") != std::string::npos);
    CHECK(rendered.find(canonStr + ":") != std::string::npos);
    // Macro expansion warning resolves to canonical file path (line 3), and `line directive is
    // ignored under showAbsPaths(true) (reports canonical file path instead of remapped_name.sv).
    CHECK(rendered.find(canonLmStr + ":3:") != std::string::npos);
    CHECK(rendered.find(canonLmStr + ":101:") != std::string::npos);
    CHECK(rendered.find("remapped_name.sv:") == std::string::npos);
    // Include stack renders canonical absolute paths under showAbsPaths(true).
    CHECK(rendered.find("in file included from " + canonIncTopStr + ":2:") != std::string::npos);
    CHECK(rendered.find(canonIncWarnStr + ":1:") != std::string::npos);

    // Confirm `line directive is active when showAbsPaths(false).
    CHECK(relTextClient->getString().find("remapped_name.sv:101:") != std::string::npos);

    auto escapeJson = [](std::string_view s) {
        std::string out;
        out.reserve(s.size());
        for (char c : s) {
            if (c == '\\')
                out += "\\\\";
            else
                out += c;
        }
        return out;
    };
    std::string_view jsonOut = jsonWriter.view();
    CHECK(jsonOut.find("\"location\":\"virt_diag.sv:1:") != std::string_view::npos);
    CHECK(jsonOut.find("\"location\":\"" + escapeJson(canonStr) + ":1:") != std::string_view::npos);
    CHECK(jsonOut.find("\"location\":\"" + escapeJson(canonLmStr) + ":3:") !=
          std::string_view::npos);
    CHECK(jsonOut.find("\"location\":\"" + escapeJson(canonLmStr) + ":101:") !=
          std::string_view::npos);
    CHECK(jsonOut.find("\"includeStack\":[\"" + escapeJson(canonIncTopStr) + ":2\"]") !=
          std::string_view::npos);
    CHECK(jsonOut.find("\"macroStack\":[{\"name\":\"EMIT_TRUNC\",\"location\":\"" +
                       escapeJson(canonLmStr) + ":1:") != std::string_view::npos);
    CHECK(jsonOut.find("\"remapped_name.sv\"") == std::string_view::npos);

    // Direct DiagnosticClient::getFileName(macroLoc) with an unexpanded macro SourceLocation
    // expands via getCanonicalPath(location) / getFileName(location) cleanly.
    struct DirectProbeClient : DiagnosticClient {
        void report(const ReportedDiagnostic&) override {}
        std::string_view probeFileName(SourceLocation loc) const { return getFileName(loc); }
    };

    SourceLocation macroLoc;
    for (BufferID bid : sm.getAllBuffers()) {
        SourceLocation candidate(bid, 0);
        if (sm.isMacroLoc(candidate)) {
            macroLoc = candidate;
            break;
        }
    }
    REQUIRE(macroLoc);
    DirectProbeClient probe;
    probe.setEngine(engine);
    probe.showAbsPaths(true);
    CHECK(probe.probeFileName(macroLoc) == canonLmStr);
    probe.showAbsPaths(false);
    CHECK(probe.probeFileName(macroLoc) == "diag_line_macro.sv");
}

TEST_CASE("SourceManager - tryReadUncachedSource after stat-only pre-probe") {
    std::string pathStr = getU8Str(fs::path(findTestDir()) / "library" / "pkg.sv");

    SourceManager sm;
    // Stat-only pre-probe caches FileEntry metadata without opening the buffer.
    auto& fm = slang::detail::SourceManagerTestAccess::fileManager(sm);
    auto metaRef = fm.getFileRef(pathStr, /* loadBuffer */ false);
    REQUIRE(metaRef.has_value());
    CHECK(!metaRef->isOpen());

    // tryReadUncachedSource() must still load and return the SourceBuffer.
    auto loaded = sm.tryReadUncachedSource(pathStr);
    REQUIRE(loaded.has_value());
    CHECK(metaRef->isOpen());
    auto view = metaRef->getBufferView();
    CHECK(view.starts_with("package pkg;"));
    auto srcText = sm.getSourceText(loaded->id);
    CHECK(srcText.size() == view.size() + 1);
    CHECK(srcText.substr(0, view.size()) == view);
    CHECK(srcText.back() == '\0');

    // Once loaded, a second call returns std::nullopt.
    CHECK(!sm.tryReadUncachedSource(pathStr).has_value());
}

TEST_CASE("SourceManager - public boundary guards for empty paths and inputs") {
    SourceManager sm;

    auto emptySrc = sm.readSource("");
    REQUIRE(!emptySrc.has_value());
    CHECK(emptySrc.error() == std::errc::no_such_file_or_directory);

    CHECK(!sm.tryReadUncachedSource("").has_value());
    CHECK(!sm.isCached(""));

    auto emptyHdr = sm.resolveHeader("", SourceLocation(), nullptr, false);
    REQUIRE(!emptyHdr.has_value());
    CHECK(emptyHdr.error() == std::errc::no_such_file_or_directory);

    auto emptyReadHdr = sm.readHeader("", SourceLocation(), nullptr, false);
    REQUIRE(!emptyReadHdr.has_value());
    CHECK(emptyReadHdr.error() == std::errc::no_such_file_or_directory);

    const std::vector<fs::path> emptyExtraInc = {fs::path{}};
    CHECK(!sm.resolveHeader("nonexistent.svh", SourceLocation(), nullptr, false, emptyExtraInc)
               .has_value());

    // Empty oldPrefix is ignored rather than mapping relative paths.
    sm.setDisableProximatePaths(true);
    sm.addMacroPrefixMapping(fs::path{}, "ignored_prefix");
    auto buf = sm.assignText("rel/top.sv", "line1\nline2\n");
    CHECK(sm.getPathForFileMacro(SourceLocation(buf.id, 0)) == "rel/top.sv");

    // Empty `line filename maps cleanly to empty display/macro names without asserting,
    // both when macroPrefixMappings is empty and when non-empty (exercising writtenNameID guard).
    auto bareBuf = sm.assignText("bare.sv", "line1\nline2\n");
    sm.addLineDirective(SourceLocation(bareBuf.id, 0), 10, "", 0);
    CHECK(sm.getFileName(SourceLocation(bareBuf.id, 6)).empty());
    CHECK(sm.getPathForFileMacro(SourceLocation(bareBuf.id, 6)).empty());

    sm.addMacroPrefixMapping("/unused_prefix", "MAPPED");
    CHECK(sm.getPathForFileMacro(SourceLocation(bareBuf.id, 6)).empty());

    // Non-bare buffer with empty `line filename has non-empty displayNameID ("subdir/")
    // and empty writtenNameID; getPathForFileMacro() must return displayName cleanly.
    auto subdirBuf = sm.assignText("subdir/file.sv", "line1\nline2\n");
    sm.addLineDirective(SourceLocation(subdirBuf.id, 0), 20, "", 0);
    std::string_view expectedDisplay = sm.getFileName(SourceLocation(subdirBuf.id, 6));
    CHECK(!expectedDisplay.empty());
    CHECK(sm.getPathForFileMacro(SourceLocation(subdirBuf.id, 6)) == expectedDisplay);
}

TEST_CASE("Preprocessor - skipped include-once avoids extra BufferIDs") {
    TempDir tempDir("slang_pp_inc_once_test");

    auto hdr = tempDir.path / "guarded.svh";
    {
        std::ofstream out(hdr, std::ios::binary);
        REQUIRE(out.is_open());
        out << "`ifndef GUARDED_SVH\n"
               "`define GUARDED_SVH\n"
               "localparam int G = 1;\n"
               "`endif\n";
    }

    auto onceHdr = tempDir.path / "once.svh";
    {
        std::ofstream out(onceHdr, std::ios::binary);
        REQUIRE(out.is_open());
        out << "`pragma once\n"
               "localparam int P = 2;\n";
    }

    auto srcText = "`include \"guarded.svh\"\n"
                   "`include \"guarded.svh\"\n"
                   "`include \"guarded.svh\"\n";

    // 1. Standard `ifndef guard skips repeat inclusions without extra BufferIDs.
    {
        SourceManager sm;
        REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
        BumpAllocator alloc;
        Diagnostics diags;
        Preprocessor pp(sm, alloc, diags);
        pp.pushSource(srcText, "top.sv");
        while (pp.next().kind != TokenKind::EndOfFile) {
        }
        CHECK(diags.empty());
        // 1 top buffer + 1 buffer for first inclusion of guarded.svh; skipped
        // repeat inclusions should not allocate additional BufferIDs.
        CHECK(sm.getAllBuffers().size() == 2);
    }

    // 2. bufferChangeCB still receives skip notifications with valid BufferIDs.
    {
        SourceManager sm;
        REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
        BumpAllocator alloc;
        Diagnostics diags;
        int skipCallbacks = 0;
        Bag opts;
        auto& ppOpts = opts.insertOrGet<PreprocessorOptions>();
        auto cb = [&](BufferID id, bool isBack, bool isSkip) {
            if (isSkip && id && !isBack)
                ++skipCallbacks;
        };
        ppOpts.bufferChangeCB = cb;

        Preprocessor pp(sm, alloc, diags, opts);
        pp.pushSource(srcText, "top.sv");
        while (pp.next().kind != TokenKind::EndOfFile) {
        }
        CHECK(diags.empty());
        CHECK(skipCallbacks == 2);
    }

    // 3. `pragma once skips repeat inclusions without allocating extra BufferIDs.
    {
        SourceManager sm;
        REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
        BumpAllocator alloc;
        Diagnostics diags;
        Preprocessor pp(sm, alloc, diags);
        pp.pushSource("`include \"once.svh\"\n"
                      "`include \"once.svh\"\n"
                      "`include \"once.svh\"\n",
                      "top_once.sv");
        while (pp.next().kind != TokenKind::EndOfFile) {
        }
        CHECK(diags.empty());
        CHECK(sm.getAllBuffers().size() == 2);
    }

    // 4. `undef of the guard macro re-enables inclusion and allocates a new BufferID.
    {
        SourceManager sm;
        REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
        BumpAllocator alloc;
        Diagnostics diags;
        Preprocessor pp(sm, alloc, diags);
        pp.pushSource("`include \"guarded.svh\"\n"
                      "`undef GUARDED_SVH\n"
                      "`include \"guarded.svh\"\n",
                      "top_undef.sv");
        int gIdentCount = 0;
        while (true) {
            Token tok = pp.next();
            if (tok.kind == TokenKind::EndOfFile)
                break;
            if (tok.kind == TokenKind::Identifier && tok.valueText() == "G")
                ++gIdentCount;
        }
        CHECK(diags.empty());
        CHECK(gIdentCount == 2);
        CHECK(sm.getAllBuffers().size() == 3);
    }

    // 5. Distinct path aliases and symlinks targeting the same guarded file deduplicate
    //    via fileRef->getBufferView().data() without allocating extra BufferIDs.
    {
        std::error_code symEc;
        auto symHdr = tempDir.path / "sym_guarded.svh";
        fs::create_symlink(hdr, symHdr, symEc);
        const bool hasSymlink = !symEc;

        std::string aliasSrc = "`include \"guarded.svh\"\n"
                               "`include \"./guarded.svh\"\n";
        if (hasSymlink)
            aliasSrc += "`include \"sym_guarded.svh\"\n";

        SourceManager sm;
        REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
        BumpAllocator alloc;
        Diagnostics diags;
        Preprocessor pp(sm, alloc, diags);
        pp.pushSource(aliasSrc, "top_alias.sv");
        while (pp.next().kind != TokenKind::EndOfFile) {
        }
        CHECK(diags.empty());
        CHECK(sm.getAllBuffers().size() == 2);
    }
}

TEST_CASE("Lexer - NewlineEOF on named virtual buffer vs unnamed buffer") {
    SourceManager sm;
    BumpAllocator alloc;

    auto namedBuf = sm.assignText("named_virtual.sv", "module m; endmodule");
    REQUIRE(namedBuf);
    Diagnostics namedDiags;
    Lexer namedLexer(namedBuf, alloc, namedDiags, sm);
    while (namedLexer.lex().kind != TokenKind::EndOfFile) {
    }
    REQUIRE(namedDiags.size() == 1);
    CHECK(namedDiags[0].code == diag::NewlineEOF);

    auto unnamedBuf = sm.assignText("module m2; endmodule");
    REQUIRE(unnamedBuf);
    Diagnostics unnamedDiags;
    Lexer unnamedLexer(unnamedBuf, alloc, unnamedDiags, sm);
    while (unnamedLexer.lex().kind != TokenKind::EndOfFile) {
    }
    CHECK(unnamedDiags.empty());
}

TEST_CASE("SourceManager - path overloads and setFilesVolatile forwarding") {
    TempDir tempDir("slang_sm_path_volatile_test");
    fs::path srcPath = tempDir.path / "sample.sv";
    const std::string payload(65536 + 123, 'x');
    {
        std::ofstream out(srcPath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out.write(payload.data(), static_cast<std::streamsize>(payload.size()));
        out.close();
    }

    SourceManager sm;
    CHECK(!sm.getFilesVolatile());
    sm.setFilesVolatile(true);
    CHECK(sm.getFilesVolatile());

    std::string strPath = getU8Str(srcPath);
    std::string_view svPath = strPath;
    CHECK(!sm.isCached(srcPath));
    CHECK(!sm.isCached(strPath));
    CHECK(!sm.isCached(svPath));
    CHECK(!sm.isCached("not_cached_literal.sv"));

    auto bufRes = sm.readSource(srcPath);
    REQUIRE(bufRes.has_value());
    CHECK(sm.isCached(srcPath));
    CHECK(sm.isCached(strPath));
    CHECK(sm.isCached(svPath));

    // Verify truncated file on disk does not corrupt or SIGBUS volatile buffer.
    {
        std::ofstream out(srcPath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out << "short";
        out.close();
    }
    slang::detail::SourceManagerTestAccess::fileManager(sm).evictAllPhysicalPages();
    auto text = sm.getSourceText(bufRes->id);
    REQUIRE(text.size() == payload.size() + 1);
    CHECK(text.substr(0, payload.size()) == payload);
    CHECK(text.back() == '\0');

    // Also ensure string literal and std::string readSource overloads compile
    // cleanly without ambiguity.
    auto missLiteral = sm.readSource("missing_literal_path.sv");
    CHECK(!missLiteral.has_value());
    auto hitString = sm.readSource(strPath);
    REQUIRE(hitString.has_value());
    CHECK(hitString->data.data() == bufRes->data.data());
}
