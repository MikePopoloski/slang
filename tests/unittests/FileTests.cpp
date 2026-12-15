// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <atomic>
#include <fstream>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif

#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/text/Glob.h"
#include "slang/text/SourceManager.h"
#include "slang/util/String.h"

std::string getTestInclude() {
    return findTestDir() + "/include.svh";
}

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
    fs::current_path(p, ec);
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
