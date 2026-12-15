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
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/parsing/Lexer.h"
#include "slang/text/Glob.h"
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
    auto result = manager.readHeader("X:\\nonsense.txt", SourceLocation(), nullptr, false, {});
    CHECK(!result);
    CHECK(result.error() == std::errc::no_such_file_or_directory);

    // successful load
    auto buffer1 = manager.readHeader(testPath, SourceLocation(), nullptr, false, {});
    REQUIRE(buffer1);
    CHECK(!buffer1->data.empty());

    // next load should be cached
    auto buffer2 = manager.readHeader(testPath, SourceLocation(), nullptr, false, {});
    REQUIRE(buffer2);
    CHECK(!buffer2->data.empty());
    CHECK(buffer1->data.data() == buffer2->data.data());
}

TEST_CASE("Read header (relative)") {
    SourceManager manager;

    // relative to nothing should never return anything
    auto result = manager.readHeader("relative", SourceLocation(), nullptr, false, {});
    CHECK(!result);
    CHECK(result.error() == std::errc::no_such_file_or_directory);

    // get a file ID to load relative to
    auto buffer1 = manager.readHeader(getTestInclude(), SourceLocation(), nullptr, false, {});
    REQUIRE(buffer1);

    // reading the same header by name should return the same data pointer
    auto buffer2 = manager.readHeader("include.svh", SourceLocation(buffer1->id, 0), nullptr, false,
                                      {});
    CHECK(buffer2->data.data() == buffer1->data.data());

    // should be able to load relative
    buffer2 = manager.readHeader("nested/file.svh", SourceLocation(buffer1->id, 0), nullptr, false,
                                 {});
    REQUIRE(buffer2);
    CHECK(!buffer2->data.empty());

    // load another level of relative
    CHECK(
        manager.readHeader("nested_local.svh", SourceLocation(buffer2->id, 0), nullptr, false, {}));
}

TEST_CASE("Read header (include dirs)") {
    SourceManager manager;
    CHECK(!manager.addSystemDirectories(findTestDir()));

    auto buffer = manager.readHeader("include.svh", SourceLocation(), nullptr, true, {});
    REQUIRE(buffer);

    CHECK(!manager.addUserDirectories(findTestDir() + "/nested"));
    buffer = manager.readHeader("../infinite_chain.svh", SourceLocation(buffer->id, 0), nullptr,
                                false, {});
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
                                       false, {});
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
    CHECK(manager.getFullPath(buffer1->id) == expectedCanon);
    CHECK(manager.getFullPath(buffer2->id) == expectedCanon);
    CHECK(manager.getRawFileName(buffer1->id) != manager.getRawFileName(buffer2->id));

    manager.setDisableProximatePaths(true);
    CHECK(manager.getFullPath(buffer2->id) == fs::path(getU8Str(symlinkFile)));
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
