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

#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/diagnostics/Diagnostics.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/parsing/Lexer.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/text/Glob.h"
#include "slang/text/SourceManager.h"
#include "slang/util/BumpAllocator.h"
#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"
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
    globAndCheck(testDir, testDir + "/.../pkg.sv", GlobMode::Files, GlobRank::SimpleName, {},
                 {"pkg.sv"});
    globAndCheck(testDir, "*??blah", GlobMode::Files, GlobRank::WildcardName, {}, {});
    globAndCheck(testDir, "blah", GlobMode::Files, GlobRank::ExactPath,
                 make_error_code(std::errc::no_such_file_or_directory), {});

    putenv((char*)"BAR#=cmd");
    globAndCheck(testDir, "*${BAR#}.f", GlobMode::Files, GlobRank::WildcardName, {}, {"cmd.f"});
}

TEST_CASE("Directory globbing") {
    auto testDir = findTestDir();
    globAndCheck(testDir, "*st?.sv", GlobMode::Directories, GlobRank::WildcardName, {}, {});
    globAndCheck(testDir, "system", GlobMode::Directories, GlobRank::ExactPath, {}, {"system"});
    globAndCheck(testDir, "system/", GlobMode::Directories, GlobRank::ExactPath, {}, {"system"});
    globAndCheck(testDir, ".../", GlobMode::Directories, GlobRank::Directory, {},
                 {"library", "nested", "system", "data", "libtest", "dirprefix", "dir_a",
                  "waivers"});
    globAndCheck(testDir, testDir + "/library/pkg.sv", GlobMode::Directories, GlobRank::ExactPath,
                 make_error_code(std::errc::not_a_directory), {});
}

TEST_CASE("File glob infinite recursion") {
    std::error_code ec;
    auto originalCwd = fs::current_path(ec);
    auto p = fs::temp_directory_path(ec);
    fs::current_path(p, ec);
    fs::create_directories("sandbox/a/b/c", ec);
    fs::create_directories("sandbox/a/b/d/e", ec);
    std::ofstream("sandbox/a/b/file1.txt");
    fs::create_directory_symlink(fs::absolute("sandbox/a", ec), "sandbox/a/b/c/syma", ec);

    globAndCheck({}, "sandbox/...", GlobMode::Files, GlobRank::Directory, {}, {"file1.txt"});

    fs::remove_all("sandbox", ec);
    if (!originalCwd.empty())
        fs::current_path(originalCwd, ec);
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
    size_t pathPoolBytes = manager.getFileManager().getPathInternerMemoryUsage();

    CHECK(totalBytes > 0);
    CHECK(pathPoolBytes > 0);
}

TEST_CASE("SourceManager Symlink Deduplication") {
    auto tempDir = fs::temp_directory_path();
    auto realFile = tempDir / "slang_real_file.svh";
    auto symlinkFile = tempDir / "slang_link_file.svh";

    std::error_code ec;
    fs::remove(realFile, ec);
    fs::remove(symlinkFile, ec);

    std::ofstream out(realFile);
    REQUIRE(out.is_open());
    out << "module a; endmodule\n";
    out.close();

    fs::create_symlink(realFile, symlinkFile, ec);
    if (ec) {
        fs::remove(realFile, ec);
#if defined(_WIN32)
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

    CHECK(manager.getFilePath(buffer1->id) == getU8Str(realFile));
    CHECK(manager.getFilePath(buffer2->id) == getU8Str(symlinkFile));

    fs::path expectedCanon = fs::weakly_canonical(realFile, ec);
    REQUIRE(!ec);
    CHECK(manager.getFullPath(buffer1->id) == expectedCanon);
    CHECK(manager.getFullPath(buffer2->id) == expectedCanon);
    CHECK(manager.getBufferName(buffer1->id) != manager.getBufferName(buffer2->id));

    manager.setDisableProximatePaths(true);
    CHECK(manager.getFullPath(buffer2->id) == fs::path(getU8Str(symlinkFile)));

    fs::remove(realFile, ec);
    fs::remove(symlinkFile, ec);
}

TEST_CASE("Path utility functions") {
    SECTION("isAbsolute") {
        CHECK(isAbsolute("/usr/bin"));
        CHECK(!isAbsolute("usr/bin"));
        CHECK(!isAbsolute(""));
#if defined(_WIN32)
        CHECK(isAbsolute("C:/foo"));
        CHECK(isAbsolute("d:\\bar"));
        CHECK(isAbsolute("\\\\server\\share"));
        CHECK(isAbsolute("/foo"));
        CHECK(!isAbsolute("C:foo"));
#endif
    }

    SECTION("split") {
        auto checkSplit = [](std::string_view path, std::string_view expectedDir,
                             std::string_view expectedFile) {
            auto [dir, file] = split(path);
            CHECK(dir == expectedDir);
            CHECK(file == expectedFile);
        };

        checkSplit("foo", "", "foo");
        checkSplit("/foo", "/", "foo");
        checkSplit("foo/bar", "foo", "bar");
        checkSplit("/foo/bar", "/foo", "bar");
        checkSplit("foo/", "foo", "");
        checkSplit("/", "/", "");
        checkSplit("", "", "");

#if defined(_WIN32)
        checkSplit("C:/foo", "C:/", "foo");
        checkSplit("C:\\foo", "C:\\", "foo");
        checkSplit("C:", "", "C:");
        checkSplit("C:/", "C:/", "");
#endif
    }

    SECTION("join and removeDotPaths") {
        auto checkResolve = [&](std::string_view dir, std::string_view rel,
                                std::string_view expected) {
            std::string joined = join(dir, rel);
            removeDotPaths(joined);
            CHECK(joined == expected);
        };

        // Basic relative resolution
        checkResolve("foo", "bar", "foo/bar");
        checkResolve("foo/bar", "baz", "foo/bar/baz");

        // Absolute path input
        checkResolve("foo", "/bar", "/bar");
        checkResolve("", "/bar", "/bar");

        // Empty inputs
        checkResolve("", "foo/bar", "foo/bar");
        checkResolve("foo", "", "foo");

        // Dot segments
        checkResolve("foo", "./bar", "foo/bar");
        checkResolve("foo", "bar/.", "foo/bar");
        checkResolve("foo//bar", "baz", "foo/bar/baz");

        // Double dot segments (relative)
        checkResolve("foo/bar", "..", "foo");
        checkResolve("foo/bar", "../..", ".");
        checkResolve("foo/bar", "../../baz", "baz");
        checkResolve("foo", "../../baz", "../baz");

        // Double dot segments (absolute)
        checkResolve("/foo/bar", "..", "/foo");
        checkResolve("/foo/bar", "../..", "/");
        checkResolve("/foo/bar", "../../../baz", "/baz");

#if defined(_WIN32)
        checkResolve("C:/foo", "bar", "C:/foo/bar");
        checkResolve("C:/foo", "../bar", "C:/bar");
        checkResolve("C:/foo", "../../bar",
                     "C:/bar");                     // Cannot backtrack past drive root
        checkResolve("C:/foo", "D:/bar", "D:/bar"); // Different drive letter
#endif
    }

    SECTION("FileManager path interning") {
        FileManager fm;

        auto idEmpty = fm.internPath("");
        CHECK(!idEmpty.has_value());
        CHECK(fm.getInternedPath(PathID()).empty());

        auto id1 = fm.internPath("foo/bar");
        REQUIRE(id1.has_value());
        CHECK(id1->getId() != 0);
        CHECK(fm.getInternedPath(*id1) == "foo/bar");

        auto id2 = fm.internPath("foo/bar");
        REQUIRE(id2.has_value());
        CHECK(*id1 == *id2);

        auto find1 = fm.getPathID("foo/bar");
        REQUIRE(find1);
        CHECK(*find1 == *id1);

        auto find2 = fm.getPathID("nonsense");
        CHECK(!find2);

        CHECK(fm.getInternedPath(PathID()).empty());

        CHECK(fm.getPathInternerMemoryUsage() > 0);
    }
}

TEST_CASE("Out-of-directory compilation CWD") {
    std::error_code ec;
    auto originalCwd = fs::current_path(ec);
    REQUIRE(!ec);

    auto tempDir = fs::temp_directory_path(ec);
    REQUIRE(!ec);

    auto workDir = tempDir / "slang_out_of_dir_work";
    auto srcDir = tempDir / "slang_out_of_dir_src";

    fs::remove_all(workDir, ec);
    fs::remove_all(srcDir, ec);

    fs::create_directories(workDir, ec);
    REQUIRE(!ec);
    fs::create_directories(srcDir, ec);
    REQUIRE(!ec);

    workDir = fs::weakly_canonical(workDir, ec);
    REQUIRE(!ec);
    srcDir = fs::weakly_canonical(srcDir, ec);
    REQUIRE(!ec);

    // Create a source file in srcDir
    auto srcFile = srcDir / "main.sv";
    std::ofstream out(srcFile);
    REQUIRE(out.is_open());
    out << "module top; endmodule\n";
    out.close();

    // Change CWD to workDir (empty directory)
    fs::current_path(workDir, ec);
    REQUIRE(!ec);

    {
        SourceManager manager;
        auto buffer = manager.readSource(getU8Str(srcFile));
        REQUIRE(buffer);

        // Verify that the file path uses lexically_proximate relative to CWD.
        auto fileName = manager.getBufferName(buffer->id);
        std::string expectedSrcProximate = getU8Str(srcFile.lexically_proximate(workDir));
        CHECK(!fileName.empty());
        CHECK(fileName == expectedSrcProximate);

        // getFilePath should be able to resolve it back to absolute
        auto resolvedPath = manager.getFilePath(buffer->id);
        CHECK(resolvedPath == getU8Str(srcFile));

        // Try reading it again by absolute path, should be cached and return same
        // buffer
        auto buffer2 = manager.readSource(getU8Str(srcFile));
        REQUIRE(buffer2);
        CHECK(buffer->data.data() == buffer2->data.data());

        // Create a source file inside workDir
        auto localFile = workDir / "subdir" / "local.sv";
        fs::create_directories(workDir / "subdir", ec);
        REQUIRE(!ec);
        std::ofstream out2(localFile);
        REQUIRE(out2.is_open());
        out2 << "module local; endmodule\n";
        out2.close();

        auto localBuf = manager.readSource(getU8Str(localFile));
        REQUIRE(localBuf);

        // Verify that the file path is proximate (no ".." prefix)
        auto localName = manager.getBufferName(localBuf->id);
        CHECK(localName == getU8Str(fs::path("subdir") / "local.sv"));

        // Disable proximate paths, it should return absolute path
        manager.setDisableProximatePaths(true);
        auto localNameAbs = manager.getBufferName(localBuf->id);
        CHECK(localNameAbs == getU8Str(localFile));
    }

    // Restore CWD
    fs::current_path(originalCwd, ec);
    fs::remove_all(workDir, ec);
    fs::remove_all(srcDir, ec);
}

TEST_CASE("SourceManager missing file read handling") {
    SourceManager manager;
    // Read a non-existent file
    auto buffer = manager.readSource("non_existent_file.sv");
    REQUIRE(!buffer); // should fail

    // Check whether the missing file path is cached
    CHECK(manager.isCached("non_existent_file.sv"));

    // Reading the missing file again should fail with the same error
    auto buffer2 = manager.readSource("non_existent_file.sv");
    REQUIRE(!buffer2);
    CHECK(buffer.error() == buffer2.error());
}

TEST_CASE("slang::split corner cases") {
    auto p1 = split("foo.sv");
    CHECK(p1.first == "");
    CHECK(p1.second == "foo.sv");

    auto p2 = split("/foo.sv");
    CHECK(p2.first == "/");
    CHECK(p2.second == "foo.sv");

    auto p3 = split("/dir/foo.sv");
    CHECK(p3.first == "/dir");
    CHECK(p3.second == "foo.sv");

    auto p4 = split("C:foo.sv");
    CHECK(p4.first == "");
    CHECK(p4.second == "C:foo.sv");

    auto p5 = split("C:\\dir\\foo.sv", /* windowsPaths */ true);
    CHECK(p5.first == "C:\\dir");
    CHECK(p5.second == "foo.sv");

    auto p6 = split("C:\\foo.sv", /* windowsPaths */ true);
    CHECK(p6.first == "C:\\");
    CHECK(p6.second == "foo.sv");
}

namespace {

struct FileTestTempDir {
    fs::path path;

    explicit FileTestTempDir(std::string_view prefix) {
        static std::atomic<unsigned> counter{0};
        std::error_code ec;
        path = fs::temp_directory_path(ec) /
               (std::string(prefix) + "-" + std::to_string(OS::getpid()) + "-" +
                std::to_string(counter.fetch_add(1, std::memory_order_relaxed)));
        fs::remove_all(path, ec);
        fs::create_directories(path, ec);
        REQUIRE(!ec);
    }

    ~FileTestTempDir() {
        std::error_code ec;
        fs::remove_all(path, ec);
    }

    FileTestTempDir(const FileTestTempDir&) = delete;
    FileTestTempDir& operator=(const FileTestTempDir&) = delete;
};

} // namespace

#if defined(SLANG_USE_THREADS)
TEST_CASE("SourceManager - concurrent header, expansion, and line lookups") {
    FileTestTempDir tempDir("slang_sm_concurrent_test");

    auto hdr = tempDir.path / "common.svh";
    std::ofstream(hdr) << "// line 1\n// line 2\n`define VAL 42\n";
    auto top = tempDir.path / "unit.sv";
    std::ofstream(top) << "module u;\n`include \"common.svh\"\nendmodule\n";

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));

    auto rootBuf = sm.readSource(getU8Str(top));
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
                auto h = sm.readHeader("common.svh", SourceLocation(rootBuf->id, 0), nullptr,
                                       false);
                if (!h || h->data.empty()) {
                    ok = false;
                    continue;
                }
                SourceLocation orig(h->id, 10);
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
                if (sm.getLineNumber(SourceLocation(h->id, 20)) != 3)
                    ok = false;
                if (sm.getBufferName(h->id).empty())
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

TEST_CASE("Preprocessor - skipped include-once avoids extra BufferIDs") {
    FileTestTempDir tempDir("slang_pp_inc_once_test");

    auto hdr = tempDir.path / "guarded.svh";
    std::ofstream(hdr) << "`ifndef GUARDED_SVH\n"
                          "`define GUARDED_SVH\n"
                          "localparam int G = 1;\n"
                          "`endif\n";

    auto srcText = "`include \"guarded.svh\"\n"
                   "`include \"guarded.svh\"\n"
                   "`include \"guarded.svh\"\n";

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
}

TEST_CASE("SourceManager and Lexer - physical null sentinel and getSourceLine") {
    FileTestTempDir tempDir("slang_sm_null_sentinel_test");
    auto noNewline = tempDir.path / "no_newline.sv";
    {
        std::ofstream out(noNewline, std::ios::binary);
        out << "module m; endmodule";
    }

    SourceManager sm;
    auto buf = sm.readSource(getU8Str(noNewline));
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

    auto withNewline = tempDir.path / "with_newline.sv";
    {
        std::ofstream out(withNewline, std::ios::binary);
        out << "module m2; endmodule\n";
    }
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

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("SourceManager - resolveHeader inside execute-only 0111 directory") {
    if (::geteuid() != 0) {
        FileTestTempDir tempDir("slang_sm_exec_dir_test");
        auto incDir = tempDir.path / "exec_only_inc";
        std::error_code ec;
        fs::create_directories(incDir, ec);
        REQUIRE(!ec);

        auto hdr = incDir / "hdr.svh";
        {
            std::ofstream out(hdr);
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

TEST_CASE("SourceManager - getRawFileName deprecated alias") {
    SourceManager sm;
    auto buf = sm.assignText("alias_check.sv", "module m; endmodule\n");
    REQUIRE(buf);
#if defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic push
#    pragma GCC diagnostic ignored "-Wdeprecated-declarations"
#elif defined(_MSC_VER)
#    pragma warning(push)
#    pragma warning(disable : 4996)
#endif
    CHECK(sm.getRawFileName(buf.id) == sm.getBufferName(buf.id));
#if defined(__GNUC__) || defined(__clang__)
#    pragma GCC diagnostic pop
#elif defined(_MSC_VER)
#    pragma warning(pop)
#endif
}

TEST_CASE("SourceManager - virtual headers resolve inside populated include dirs") {
    FileTestTempDir tempDir("slang_sm_virt_in_dir_test");
    {
        std::ofstream out(tempDir.path / "disk_hdr.svh");
        out << "`define DISK_HDR 1\n";
    }
    std::error_code ec;
    fs::create_directories(tempDir.path / "sub", ec);
    REQUIRE(!ec);

    SourceManager sm;
    sm.setDisableProximatePaths(true);
    REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
    REQUIRE(!sm.addSystemDirectories(getU8Str(tempDir.path)));

    std::string virtPath = getU8Str(tempDir.path / "virt.svh");
    std::string nestedVirtPath = getU8Str(tempDir.path / "sub" / "nested.svh");
    sm.assignText(virtPath, "int virt_var;\n");
    sm.assignText(nestedVirtPath, "int nested_var;\n");

    auto h1 = sm.readHeader("virt.svh", SourceLocation(), nullptr, false);
    REQUIRE(h1);
    CHECK(sm.getFullPath(h1->id) == virtPath);

    auto h2 = sm.readHeader("sub/nested.svh", SourceLocation(), nullptr, false);
    REQUIRE(h2);
    CHECK(sm.getFullPath(h2->id) == nestedVirtPath);

    auto hSys = sm.readHeader("virt.svh", SourceLocation(), nullptr, true);
    REQUIRE(hSys);
    CHECK(sm.getFullPath(hSys->id) == virtPath);

    CHECK(!sm.readHeader("no_such_virt.svh", SourceLocation(), nullptr, false));

    auto rootBuf = sm.assignText(getU8Str(tempDir.path / "root.sv"),
                                 "module m;\n`include \"virt.svh\"\n`include "
                                 "\"sub/nested.svh\"\nendmodule\n");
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
        CHECK(sm.getFilePath(tree->getSourceBufferIds()[1]) == "fake-include2.svh");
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
        CHECK(sm.getFilePath(tree->getSourceBufferIds()[1]) == "nonexistent_vdir/hdr.svh");
    }

    // 3. Bare virtual buffer falling back to CWD for relative disk header
    {
        FileTestTempDir tempDir("slang_sm_virt_cwd_inc_test");
        {
            std::ofstream out(tempDir.path / "disk_local.svh");
            out << "logic from_cwd;\n";
        }
        std::error_code ec;
        fs::path origCwd = fs::current_path(ec);
        REQUIRE(!ec);
        fs::current_path(tempDir.path, ec);
        REQUIRE(!ec);
        ScopeGuard restoreCwd([&]() {
            std::error_code restoreEc;
            fs::current_path(origCwd, restoreEc);
        });

        SourceManager sm;
        auto rootBuf = sm.assignText("bare_root.sv",
                                     "module m;\n`include \"disk_local.svh\"\nendmodule\n");
        auto tree = SyntaxTree::fromBuffer(rootBuf, sm);
        CHECK(tree->diagnostics().empty());
        CHECK(tree->getSourceBufferIds().size() == 2);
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

TEST_CASE("DiagnosticClient - showAbsPaths preserves virtual paths and "
          "canonicalizes relative files") {
    FileTestTempDir tempDir("slang_dc_abspaths_test");
    auto relFile = tempDir.path / "rel_warn.sv";
    {
        std::ofstream out(relFile, std::ios::binary);
        out << "module m_rel; logic [3:0] a; logic [1:0] w = a; endmodule\n";
    }
    std::error_code ec;
    fs::path canonFile = fs::canonical(relFile, ec);
    REQUIRE(!ec);

    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    fs::current_path(tempDir.path, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

    SourceManager sm;
    auto virtBuf = sm.assignText("virt_diag.sv",
                                 "module m_virt; logic [3:0] a; logic [1:0] w = a; endmodule\n");
    auto virtTree = SyntaxTree::fromBuffer(virtBuf, sm);
    auto relTreeRes = SyntaxTree::fromFile("rel_warn.sv", sm);
    REQUIRE(relTreeRes.has_value());

    Compilation comp;
    comp.addSyntaxTree(virtTree);
    comp.addSyntaxTree(*relTreeRes);

    DiagnosticEngine engine(sm);
    const std::vector<std::string> warnOpts = {"width-trunc"};
    CHECK(engine.setWarningOptions(warnOpts).empty());

    auto client = std::make_shared<TextDiagnosticClient>();
    client->showAbsPaths(true);
    client->showColors(false);
    engine.addClient(client);

    engine.issue(comp.getAllDiagnostics());
    CHECK(engine.getNumWarnings() == 2);
    std::string rendered = client->getString();
    CHECK(rendered.find("virt_diag.sv:") != std::string::npos);
    CHECK(rendered.find(getU8Str(canonFile) + ":") != std::string::npos);
}

TEST_CASE("DiagnosticEngine and WaiverManager - suppress and waive relative file "
          "opens by canonical path") {
    FileTestTempDir tempDir("slang_de_waiver_canon_test");
    std::error_code ec;
    fs::path subDir = tempDir.path / "sub";
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    auto suppFile = subDir / "rel_suppressed.sv";
    auto waivedFile = subDir / "rel_waived.sv";
    auto keptFile = subDir / "rel_kept.sv";
    {
        std::ofstream out1(suppFile);
        out1 << "module m_supp; logic [3:0] src; logic [1:0] dst = src; endmodule\n";
        std::ofstream out2(waivedFile);
        out2 << "module m_waived; logic [3:0] src; logic [1:0] dst = src; "
                "endmodule\n";
        std::ofstream out3(keptFile);
        out3 << "module m_kept; logic [3:0] src; logic [1:0] dst = src; endmodule\n";
    }

    fs::path canonSupp = fs::canonical(suppFile, ec);
    REQUIRE(!ec);
    fs::path canonWaived = fs::canonical(waivedFile, ec);
    REQUIRE(!ec);

    auto waiverToml = tempDir.path / "canon_waivers.toml";
    {
        std::ofstream wout(waiverToml);
        wout << "[[waivers]]\n";
        wout << "file = \"" << canonWaived.generic_string() << "\"\n";
        wout << "diagnostic = \"width-trunc\"\n";
    }

    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    fs::current_path(subDir, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

    SourceManager sm;
    auto suppTree = SyntaxTree::fromFile("rel_suppressed.sv", sm);
    auto waivedTree = SyntaxTree::fromFile("rel_waived.sv", sm);
    auto keptTree = SyntaxTree::fromFile("rel_kept.sv", sm);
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
    CHECK(wm->loadFromFile(waiverToml, engine).empty());
    engine.setWaiverManager(wm);

    auto client = std::make_shared<TextDiagnosticClient>();
    client->showColors(false);
    engine.addClient(client);

    engine.issue(comp.getAllDiagnostics());
    CHECK(engine.getNumWarnings() == 1);
    CHECK(wm->getAppliedCount() == 1);
    CHECK(client->getString().find("rel_kept.sv") != std::string::npos);
}

TEST_CASE("SourceManager - addUserDirectories propagates cached directory lookup "
          "error") {
    FileTestTempDir tempDir("slang_sm_adddir_err_test");
    auto lateDir = tempDir.path / "created_later";
    std::string lateDirStr = getU8Str(lateDir);

    SourceManager sm;
    // Pre-cache a negative directory lookup before creating the directory.
    auto pre = sm.getFileManager().getDirectoryRef(lateDirStr);
    CHECK(!pre.has_value());

    std::error_code ec;
    fs::create_directories(lateDir, ec);
    REQUIRE(!ec);

    std::error_code addEc = sm.addUserDirectories(lateDirStr);
    CHECK(addEc);
    CHECK(addEc == pre.error());
}

TEST_CASE("SourceManager - addLineDirective proximate and replace_filename "
          "resolution") {
    FileTestTempDir tempDir("slang_sm_linedir_test");
    std::error_code ec;
    fs::create_directories(tempDir.path / "in_cwd", ec);
    REQUIRE(!ec);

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
        fs::path origCwd = fs::current_path(ec);
        REQUIRE(!ec);
        fs::current_path(tempDir.path, ec);
        REQUIRE(!ec);
        ScopeGuard restoreCwd([&]() {
            std::error_code restoreEc;
            fs::current_path(origCwd, restoreEc);
        });

        fs::path realCwd = fs::current_path(ec);
        REQUIRE(!ec);

        SourceManager sm;
        auto buf = sm.assignText("top.sv", "line1\nline2\n");
        sm.addLineDirective(SourceLocation(buf.id, 0), 10, getU8Str(realCwd / "in_cwd" / "gen.sv"),
                            0);
        CHECK(sm.getFileName(SourceLocation(buf.id, 0)) == getU8Str(fs::path("in_cwd") / "gen.sv"));

        auto buf2 = sm.assignText("top2.sv", "line1\nline2\n");
        std::string outsideAbs = getU8Str(realCwd.parent_path() / "outside" / "ext.sv");
        std::string expectedOutside = getU8Str(fs::path(outsideAbs).lexically_proximate(realCwd));
        sm.addLineDirective(SourceLocation(buf2.id, 0), 20, outsideAbs, 0);
        CHECK(sm.getFileName(SourceLocation(buf2.id, 0)) == expectedOutside);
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
                    CHECK(afterMem >= beforeMem);
                    observedMem[t] = afterMem;
                }
            });
        }
        for (auto& th : threads)
            th.join();

        for (int t = 0; t < NumThreads; ++t) {
            CHECK(observedLines[t] == 100);
            CHECK(observedMem[t] > 0);
        }
    }
}
#endif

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
        vlib.includeDirs.push_back(sm.internPath("/virtual_lib_inc"));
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

        FileTestTempDir tempDir("slang_sm_disk_virt_dot_test");
        REQUIRE(!sm.addUserDirectories(getU8Str(tempDir.path)));
        sm.assignText(getU8Str(tempDir.path / "disk_virt.svh"), "logic dv;\n");
        auto diskVirtRoot = sm.assignText("disk_virt_root.sv",
                                          "module m_dv;\n`include \"./disk_virt.svh\"\n`include "
                                          "\"disk_virt.svh\"\nendmodule\n");
        auto tree = SyntaxTree::fromBuffer(diskVirtRoot, sm);
        CHECK(tree->diagnostics().empty());
        CHECK(tree->getSourceBufferIds().size() == 3);
    }

    // 4. Bare virtual local probe miss does not poison subsequent assignText
    {
        FileTestTempDir cwdTemp("slang_sm_no_poison_test");
        std::error_code ec;
        fs::path origCwd = fs::current_path(ec);
        REQUIRE(!ec);
        fs::current_path(cwdTemp.path, ec);
        REQUIRE(!ec);
        ScopeGuard restoreCwd([&]() {
            std::error_code restoreEc;
            fs::current_path(origCwd, restoreEc);
        });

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
    FileTestTempDir tempDir("slang_sm_partial_glob_test");
    std::error_code ec;
    fs::path canonParent = fs::weakly_canonical(tempDir.path, ec);
    REQUIRE(!ec);
    fs::path root = canonParent / "root";
    fs::path good = root / "good";

    SourceManager sm;
    // Pre-cache a negative directory lookup on `root` while `good` remains
    // uncached. With "..." globbing, `svGlob` emits subdirectory `good` before
    // `root`, so a partial-failure bug would leave `good` in `userDirectories`.
    auto pre = sm.getFileManager().getDirectoryRef(getU8Str(root));
    REQUIRE(!pre.has_value());

    fs::create_directories(good, ec);
    REQUIRE(!ec);
    {
        std::ofstream out(good / "a.svh");
        out << "logic from_good;\n";
    }

    std::error_code addEc = sm.addUserDirectories(getU8Str(root / "..."));
    CHECK(addEc);
    CHECK(addEc == pre.error());
    CHECK(!sm.readHeader("a.svh", SourceLocation(), nullptr, false, {}).has_value());
}

TEST_CASE("SourceManager - path overloads and setFilesVolatile forwarding") {
    FileTestTempDir tempDir("slang_sm_path_volatile_test");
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
    sm.getFileManager().evictAllPhysicalPages();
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

TEST_CASE("SourceManager - getSortKey shifts default BufferIDs") {
    FileTestTempDir tempDir("slang_sm_sortkey_test");
    fs::path customPath = tempDir.path / "custom.sv";
    {
        std::ofstream out(customPath);
        REQUIRE(out.is_open());
        out << "module custom; wire a; endmodule\n";
    }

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

TEST_CASE("SourceManager - resolveHeader finds bare virtual file via -I .") {
    FileTestTempDir tempDir("slang_sm_bare_virtual_test");
    auto diskTop = tempDir.path / "top.sv";
    {
        std::ofstream out(diskTop);
        REQUIRE(out.is_open());
        out << "`include \"bare_virt_hdr.svh\"\n";
    }

    std::error_code ec;
    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    fs::current_path(tempDir.path, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories("."));
    auto topBuf = sm.readSource("top.sv");
    REQUIRE(topBuf.has_value());

    auto virtHdr = sm.assignText("bare_virt_hdr.svh", "`define BARE_VIRT 1\n");
    REQUIRE(sm.getFileManager().hasVirtualFiles());

    auto resolved = sm.readHeader("bare_virt_hdr.svh", SourceLocation(topBuf->id, 0), nullptr,
                                  false, {});
    REQUIRE(resolved.has_value());
    CHECK(resolved->data.data() == virtHdr.data.data());
    CHECK(sm.getFileEntryRefForID(resolved->id) == sm.getFileEntryRefForID(virtHdr.id));
}

TEST_CASE("SourceManager - resolveHeader finds virtual headers under existing disk "
          "subdirs") {
    FileTestTempDir tempDir("slang_sm_subdir_virtual_test");
    std::error_code ec;
    fs::create_directories(tempDir.path / "sub", ec);
    REQUIRE(!ec);

    auto diskTop = tempDir.path / "top.sv";
    {
        std::ofstream out(diskTop);
        REQUIRE(out.is_open());
        out << "`include \"sub/virt.svh\"\n";
    }

    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    fs::current_path(tempDir.path, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

    SourceManager sm;
    auto topBuf = sm.readSource("top.sv");
    REQUIRE(topBuf.has_value());

    auto subVirt = sm.assignText("sub/virt.svh", "`define SUB_VIRT 1\n");
    auto resolvedSub = sm.readHeader("sub/virt.svh", SourceLocation(topBuf->id, 0), nullptr, false,
                                     {});
    REQUIRE(resolvedSub.has_value());
    CHECK(resolvedSub->data.data() == subVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolvedSub->id) == sm.getFileEntryRefForID(subVirt.id));

    std::string incDirStr = getU8Str(tempDir.path);
    REQUIRE(!sm.addUserDirectories(incDirStr));

    auto dotVirt = sm.assignText(incDirStr + "/sub/dot_virt.svh", "`define DOT_VIRT 1\n");
    auto resolvedDot = sm.readHeader("sub/./dot_virt.svh", SourceLocation(topBuf->id, 0), nullptr,
                                     false, {});
    REQUIRE(resolvedDot.has_value());
    CHECK(resolvedDot->data.data() == dotVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolvedDot->id) == sm.getFileEntryRefForID(dotVirt.id));

    auto upVirt = sm.assignText(incDirStr + "/up_virt.svh", "`define UP_VIRT 1\n");
    auto resolvedUp = sm.readHeader("sub/../up_virt.svh", SourceLocation(topBuf->id, 0), nullptr,
                                    false, {});
    REQUIRE(resolvedUp.has_value());
    CHECK(resolvedUp->data.data() == upVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolvedUp->id) == sm.getFileEntryRefForID(upVirt.id));
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("SourceManager - resolveHeader finds virtual header in execute-only "
          "directory") {
    if (::geteuid() == 0) {
        return;
    }

    FileTestTempDir tempDir("slang_sm_exec_only_virtual_test");
    auto execOnlyDir = tempDir.path / "exec_only";
    std::error_code ec;
    fs::create_directories(execOnlyDir, ec);
    REQUIRE(!ec);

    std::string execOnlyStr = getU8Str(execOnlyDir);
    REQUIRE(::chmod(execOnlyStr.c_str(), 0111) == 0);
    ScopeGuard restoreMode([&]() { (void)::chmod(execOnlyStr.c_str(), 0755); });

    SourceManager sm;
    REQUIRE(!sm.addUserDirectories(execOnlyStr));

    // Unnormalized virtual registration so exact openCachedRef misses and
    // resolution depends on the post-openCachedRef lookupCachedFile fallback.
    auto execVirt = sm.assignText(execOnlyStr + "/./exec_virt.svh", "`define EXEC_VIRT 1\n");

    auto resolved = sm.readHeader("exec_virt.svh", SourceLocation(), nullptr, false, {});
    REQUIRE(resolved.has_value());
    CHECK(resolved->data.data() == execVirt.data.data());
    CHECK(sm.getFileEntryRefForID(resolved->id) == sm.getFileEntryRefForID(execVirt.id));
}
#endif
