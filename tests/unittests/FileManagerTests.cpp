// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstring>
#include <fstream>
#include <stdexcept>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <vector>

#if !defined(_WIN32) && !defined(__wasi__)
#    include <fcntl.h>
#    include <sys/stat.h>
#    include <unistd.h>
#endif

#include "Test.h"

#include "slang/text/ContentCache.h"
#include "slang/text/FileManager.h"
#include "slang/text/Path.h"
#include "slang/text/SourceManager.h"
#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/SegmentedVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

using namespace slang;

namespace {

struct ScopedTempDir {
    fs::path path;

    explicit ScopedTempDir(std::string_view prefix) {
        static std::atomic<unsigned> counter{0};
        std::error_code ec;
        path = fs::temp_directory_path(ec) /
               (std::string(prefix) + "-" + std::to_string(OS::getpid()) + "-" +
                std::to_string(counter.fetch_add(1, std::memory_order_relaxed)));
        fs::remove_all(path, ec);
        fs::create_directories(path, ec);
        REQUIRE(!ec);
    }

    ~ScopedTempDir() {
        std::error_code ec;
        fs::remove_all(path, ec);
    }

    ScopedTempDir(const ScopedTempDir&) = delete;
    ScopedTempDir& operator=(const ScopedTempDir&) = delete;
};

} // namespace

TEST_CASE("FileManager - sharded insertion and lookup") {
    ScopedTempDir tempDir("slang_fm_sharded_test");

#if defined(SLANG_USE_THREADS)
    FileManager fm(16);
#else
    FileManager fm;
#endif

    // Create 100 files to exercise distribution across shards
    std::vector<std::string> filePaths;
    for (int i = 0; i < 100; ++i) {
        auto p = tempDir.path / ("test_file_" + std::to_string(i) + ".sv");
        std::ofstream out(p);
        REQUIRE(out.is_open());
        out << "module m" << i << "; endmodule\n";
        out.close();
        filePaths.push_back(getU8Str(p));
    }

    std::vector<FileEntryRef> refs;
    for (const auto& path : filePaths) {
        auto res = fm.getFileRef(path);
        REQUIRE(res.has_value());
        CHECK(res->getSize() > 0);
        CHECK(res->getBuffer() != nullptr);
        refs.push_back(*res);
    }

    // Lookup same paths again, should return identical FileEntryRef pointers from
    // cache
    for (size_t i = 0; i < filePaths.size(); ++i) {
        auto res2 = fm.getFileRef(filePaths[i]);
        REQUIRE(res2.has_value());
        CHECK(*res2 == refs[i]);
    }

    // Missing file lookup returns consistent error
    auto badPath = getU8Str(tempDir.path / "non_existent_file.sv");
    auto badRes1 = fm.getFileRef(badPath);
    CHECK(!badRes1.has_value());
    CHECK(badRes1.error() == std::errc::no_such_file_or_directory);

    auto badRes2 = fm.getFileRef(badPath);
    CHECK(!badRes2.has_value());
    CHECK(badRes2.error() == badRes1.error());

    // Symlink deduplication via uniqueShards
    std::error_code ec;
    auto realPath = filePaths[0];
    auto linkPath = tempDir.path / "test_file_0_symlink.sv";
    fs::create_symlink(realPath, linkPath, ec);
    if (!ec) {
        auto linkRes = fm.getFileRef(getU8Str(linkPath));
        REQUIRE(linkRes.has_value());
        CHECK(*linkRes == refs[0]); // Identical canonical FileEntry pointer
    }
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("FileManager - Single-flight read coalescing") {
    ScopedTempDir tempDir("slang_fm_coalesce_test");

    auto p = tempDir.path / "shared_concurrent.sv";
    std::ofstream out(p);
    REQUIRE(out.is_open());
    out << "module shared; endmodule\n";
    out.close();
    std::string filePath = getU8Str(p);

    FileManager fm;
    constexpr int NumThreads = 32;
    std::vector<std::thread> threads;
    std::vector<std::optional<FileEntryRef>> results(NumThreads);
    std::atomic<int> startBarrier{0};

    for (int i = 0; i < NumThreads; ++i) {
        threads.emplace_back([&, i]() {
            startBarrier.fetch_add(1);
            while (startBarrier.load() < NumThreads) {
                std::this_thread::yield();
            }
            auto res = fm.getFileRef(filePath);
            if (res.has_value()) {
                results[i] = *res;
            }
        });
    }

    for (auto& th : threads) {
        th.join();
    }

    REQUIRE(results[0].has_value());
    FileEntryRef expectedRef = *results[0];
    CHECK(expectedRef.getBuffer() != nullptr);

    for (int i = 1; i < NumThreads; ++i) {
        REQUIRE(results[i].has_value());
        CHECK(*results[i] == expectedRef);
    }

    CHECK(fm.getTotalAllocatedBytes() > 0);
}
#endif

TEST_CASE("FileManager - null termination and page eviction") {
    ScopedTempDir tempDir("slang_fm_nullbytes_test");

    // 1. Small file (< 16 KB, uses heap buffer)
    auto p1 = tempDir.path / "content.sv";
    std::string content = "0123456789"; // exactly 10 bytes
    {
        std::ofstream out1(p1, std::ios::binary);
        REQUIRE(out1.is_open());
        out1 << content;
    }

    FileManager fm;
    auto res1 = fm.getFileRef(getU8Str(p1));
    REQUIRE(res1.has_value());
    const char* buf1 = res1->getBuffer();
    REQUIRE(buf1 != nullptr);
    CHECK(res1->getBufferView() == content);
    CHECK(res1->getBufferViewWithNull().size() == 11);
    CHECK(res1->getBufferViewWithNull().back() == '\0');
    CHECK(buf1[10] == '\0');

    // 2. Large non-page-multiple file (>= 16 KB, uses file-backed mmap on POSIX)
    auto pLarge = tempDir.path / "large_mmap.sv";
    std::string largeContent(20000, 'a');
    for (size_t i = 0; i < largeContent.size(); ++i) {
        largeContent[i] = static_cast<char>('a' + (i % 26));
    }
    {
        std::ofstream outLarge(pLarge, std::ios::binary);
        REQUIRE(outLarge.is_open());
        outLarge.write(largeContent.data(), largeContent.size());
    }

    auto resLarge = fm.getFileRef(getU8Str(pLarge));
    REQUIRE(resLarge.has_value());
    const char* bufLarge = resLarge->getBuffer();
    REQUIRE(bufLarge != nullptr);
    CHECK(resLarge->getBufferView() == largeContent);
    CHECK(bufLarge[largeContent.size()] == '\0');

    // 3. Exact 16384-byte page-multiple file (>= 16 KB, falls back to heap read)
    auto pPage = tempDir.path / "exact_page.sv";
    std::string pageContent(16384, 'a');
    for (size_t i = 0; i < pageContent.size(); ++i) {
        pageContent[i] = static_cast<char>('a' + (i % 26));
    }
    {
        std::ofstream outPage(pPage, std::ios::binary);
        REQUIRE(outPage.is_open());
        outPage.write(pageContent.data(), pageContent.size());
    }

    auto resPage = fm.getFileRef(getU8Str(pPage));
    REQUIRE(resPage.has_value());
    const char* bufPage = resPage->getBuffer();
    REQUIRE(bufPage != nullptr);
    CHECK(resPage->getBufferView() == pageContent);
    CHECK(bufPage[16384] == '\0');

    // 4. Empty file (0 bytes)
    auto p2 = tempDir.path / "empty.sv";
    {
        std::ofstream out2(p2, std::ios::binary);
        REQUIRE(out2.is_open());
    }

    auto res2 = fm.getFileRef(getU8Str(p2));
    REQUIRE(res2.has_value());
    const char* buf2 = res2->getBuffer();
    REQUIRE(buf2 != nullptr);
    CHECK(buf2[0] == '\0');
    CHECK(res2->getBufferViewWithNull().size() == 1);

    // 5. Virtual file (SmallVector and string_view overloads)
    std::string virtContent = "module virt_evict; endmodule\n";
    SmallVector<char> virtVec;
    virtVec.insert(virtVec.end(), virtContent.begin(), virtContent.end());
    virtVec.push_back('\0');
    auto virtRes = fm.createVirtualFile("virt_evict.sv", std::move(virtVec));
    REQUIRE(virtRes.has_value());
    CHECK(virtRes->getSize() == virtContent.size());
    CHECK(virtRes->getBufferView() == virtContent);
    CHECK(virtRes->getBufferViewWithNull().size() == virtContent.size() + 1);
    const char* bufVirt = virtRes->getBuffer();
    REQUIRE(bufVirt != nullptr);
    CHECK(bufVirt[virtContent.size()] == '\0');

    // Evict physical pages and verify all buffer contents and trailing null
    // terminators remain intact.
    fm.evictAllPhysicalPages();
    CHECK(std::string_view(buf1, 10) == content);
    CHECK(buf1[10] == '\0');
    CHECK(std::string_view(bufLarge, largeContent.size()) == largeContent);
    CHECK(bufLarge[largeContent.size()] == '\0');
    CHECK(std::string_view(bufPage, 16384) == pageContent);
    CHECK(bufPage[16384] == '\0');
    CHECK(buf2[0] == '\0');
    CHECK(std::string_view(bufVirt, virtContent.size()) == virtContent);
    CHECK(bufVirt[virtContent.size()] == '\0');
}

TEST_CASE("FileManager and SourceManager API checks") {
    FileManager fm;
    std::string content = "module clang_compat; endmodule\n";
    SmallVector<char> buffer;
    buffer.insert(buffer.end(), content.begin(), content.end());

    auto virtRef = fm.createVirtualFile("clang_virt.sv", std::move(buffer));
    REQUIRE(virtRef.has_value());
    CHECK(virtRef->isOpen());
    CHECK(fm.getCanonicalName(*virtRef) == "clang_virt.sv");
    CHECK(virtRef->getRealPath() == "clang_virt.sv");

    auto virtSvRef = fm.createVirtualFile("clang_virt_sv.sv", content);
    REQUIRE(virtSvRef.has_value());
    CHECK(virtSvRef->isOpen());
    CHECK(virtSvRef->getBufferView() == content);
    CHECK(virtSvRef->getBufferViewWithNull().size() == content.size() + 1);
    CHECK(virtSvRef->getBufferViewWithNull().back() == '\0');

    auto pathIdRes = fm.getPathID("clang_virt.sv");
    REQUIRE(pathIdRes.has_value());
    CHECK(*pathIdRes != PathID());
    auto nonExistentPathId = fm.getPathID("non_existent.sv");
    CHECK(!nonExistentPathId.has_value());

    auto dirRef = fm.getDirectoryRef(".");
    REQUIRE(dirRef.has_value());
    auto dirRef2 = fm.getDirectoryRef(".");
    REQUIRE(dirRef2.has_value());
    CHECK(dirRef->getDirEntry() == dirRef2->getDirEntry());

    std::error_code canonEc;
    std::string expectedCanonDir = getU8Str(fs::canonical(".", canonEc));
    REQUIRE(!canonEc);
    CHECK(fm.getCanonicalName(*dirRef) == expectedCanonDir);

    // Virtual file canonical name must not resolve against same-named disk files.
    ScopedTempDir virtTestDir("slang_fm_virt_canon_test");
    std::error_code ec;
    fs::create_directories(virtTestDir.path / "sub", ec);
    REQUIRE(!ec);
    {
        std::ofstream out(virtTestDir.path / "shadow.sv");
        REQUIRE(out.is_open());
        out << "module disk_shadow; endmodule\n";
    }
    std::string uncanonVirtPath = getU8Str(virtTestDir.path / "sub" / ".." / "shadow.sv");
    auto shadowRef = fm.createVirtualFile(uncanonVirtPath, "module virt_shadow; endmodule\n"sv);
    REQUIRE(shadowRef.has_value());
    CHECK(fm.getCanonicalName(*shadowRef) == uncanonVirtPath);

    SourceManager sm;
    auto smBuf = sm.assignText("sm_compat.sv", content);
    CHECK(sm.getFileName(SourceLocation(smBuf.id, 0)) == "sm_compat.sv");
    CHECK(sm.getSourceText(smBuf.id).starts_with(content));
}

TEST_CASE("Path - split, join, isAbsolute, and removeDotPaths") {
    SECTION("split") {
        auto checkSplit = [](std::string_view path, bool windowsPaths, std::string_view expectedDir,
                             std::string_view expectedFile) {
            auto [dir, file] = split(path, windowsPaths);
            CHECK(dir == expectedDir);
            CHECK(file == expectedFile);
        };
        checkSplit("foo.sv", false, "", "foo.sv");
        checkSplit("/foo.sv", false, "/", "foo.sv");
        checkSplit("foo/bar.sv", false, "foo", "bar.sv");
        checkSplit("/dir/foo.sv", false, "/dir", "foo.sv");
        checkSplit("foo:/bar.sv", false, "foo:", "bar.sv");
        checkSplit("a:/foo.sv", false, "a:", "foo.sv");
        checkSplit("foo\\bar.sv", false, "", "foo\\bar.sv");
        checkSplit("C:foo.sv", false, "", "C:foo.sv");

        checkSplit("a:/foo.sv", true, "a:/", "foo.sv");
        checkSplit("C:foo.sv", true, "", "C:foo.sv");
        checkSplit("C:/foo.sv", true, "C:/", "foo.sv");
        checkSplit("C:\\foo.sv", true, "C:\\", "foo.sv");
        checkSplit("C:\\dir\\foo.sv", true, "C:\\dir", "foo.sv");
    }

    SECTION("join") {
        CHECK(join("foo", "bar") == "foo/bar");
        CHECK(join("foo/", "bar") == "foo/bar");
        CHECK(join("", "foo/bar") == "foo/bar");
        CHECK(join("foo", "") == "foo");
        CHECK(join("foo", "/bar") == "/bar");
        CHECK(join("foo\\", "bar", false) == "foo\\/bar");
        CHECK(join("foo\\", "bar", true) == "foo\\bar");
        CHECK(join("C:", "foo", true) == "C:foo");
        CHECK(join("C:/", "foo", true) == "C:/foo");
        CHECK(join("C:\\", "foo", true) == "C:\\foo");
        CHECK(join("C:", "D:/bar", true) == "D:/bar");
        CHECK(join("C:", "D:bar", true) == "D:bar");
        CHECK(join("C:/foo", "D:bar", true) == "D:bar");
        CHECK(join("foo", "D:bar", true) == "D:bar");
        CHECK(join("C:", "C:bar", true) == "C:bar");
        CHECK(join("C:/foo", "c:bar", true) == "C:/foo/bar");
        CHECK(join("C:", "foo", false) == "C:/foo");
    }

    SECTION("isAbsolute") {
        CHECK(isAbsolute("/usr/bin", false));
        CHECK(!isAbsolute("usr/bin", false));
        CHECK(!isAbsolute("", false));
        CHECK(!isAbsolute("C:/foo", false));

        CHECK(isAbsolute("C:/foo", true));
        CHECK(isAbsolute("d:\\bar", true));
        CHECK(isAbsolute("\\\\server\\share", true));
        CHECK(isAbsolute("/foo", true));
        CHECK(!isAbsolute("C:foo", true));
        CHECK(!isAbsolute("relative\\path", true));
    }

    SECTION("removeDotPaths") {
        auto testRemove = [](std::string path, bool removeDotDot = true,
                             bool windowsPaths = false) {
            removeDotPaths(path, removeDotDot, windowsPaths);
            return path;
        };

        CHECK(testRemove("foo/bar/../baz") == "foo/baz");
        CHECK(testRemove("foo/bar/../baz", false) == "foo/bar/../baz");
        CHECK(testRemove("/foo/../../bar") == "/bar");
        CHECK(testRemove("foo/./bar/./baz") == "foo/bar/baz");
        CHECK(testRemove("./") == ".");
        CHECK(testRemove("../foo/bar") == "../foo/bar");
        CHECK(testRemove("../../foo/bar") == "../../foo/bar");
        CHECK(testRemove("\\foo", true, false) == "\\foo");
        CHECK(testRemove("\\", true, false) == "\\");
        CHECK(testRemove("\\foo\\bar\\..", true, false) == "\\foo\\bar\\..");

        // Windows drive-relative tight buffer (must not corrupt or overflow)
        char tightBuf[4] = "C:a";
        size_t tightLen = 3;
        removeDotPaths(tightBuf, tightLen, /* removeDotDot */ true,
                       /* windowsPaths */ true);
        CHECK(tightLen == 3);
        CHECK(std::string_view(tightBuf, tightLen) == "C:a");

        CHECK(testRemove("C:a/./../b", true, true) == "C:b");
        CHECK(testRemove("C:./../b", true, true) == "C:../b");
        CHECK(testRemove("C:./hdr.svh", true, true) == "C:hdr.svh");
        CHECK(testRemove("C:.", true, true) == "C:");
        CHECK(testRemove("C:/a/../b", true, true) == "C:/b");
        CHECK(testRemove("C:/../../b", true, true) == "C:/b");
        CHECK(testRemove("\\\\server\\share\\a\\..\\b", true, true) == "//server/share/b");
        CHECK(testRemove("\\\\server\\share\\..\\..\\x", true, true) == "//server/share/x");
        CHECK(testRemove("///foo/bar/..", true, true) == "/foo");
        CHECK(testRemove("\\\\\\foo\\bar\\..", true, true) == "/foo");
        CHECK(testRemove("//server/share/dir/..", true, true) == "//server/share");
        CHECK(testRemove("//", true, true) == "//");
    }

    SECTION("getFirstPathComponent") {
        CHECK(getFirstPathComponent("foo/bar/baz.svh", false) == "foo");
        CHECK(getFirstPathComponent("file.svh", false) == "file.svh");
        CHECK(getFirstPathComponent("abc\\def", false) == "abc\\def");
        CHECK(getFirstPathComponent("abc\\def", true) == "abc");
        CHECK(getFirstPathComponent("\\foo", false) == "\\foo");
        CHECK(getFirstPathComponent("\\foo/bar", false) == "\\foo");
        CHECK(getFirstPathComponent("\\foo", true) == "\\");
        CHECK(getFirstPathComponent("/foo/bar/baz.svh", false) == "/");
        CHECK(getFirstPathComponent("/", false) == "/");
        CHECK(getFirstPathComponent("", false) == "");
        CHECK(getFirstPathComponent("C:\\foo\\bar.svh", true) == "C:\\");
        CHECK(getFirstPathComponent("C:foo\\bar.svh", true) == "C:");
    }
}

TEST_CASE("FileManager - Seen file stores fileSize before loading buffer") {
    ScopedTempDir tempDir("slang_fm_seen_size_test");

    auto p = tempDir.path / "seen_test.sv";
    std::ofstream out(p);
    REQUIRE(out.is_open());
    std::string fileContent = "module seen_test; endmodule\n";
    out << fileContent;
    out.close();

    FileManager fm;
    std::string pathStr = getU8Str(p);

    // 1. Stat/see file without loading buffer (loadBuffer = false)
    auto refRes = fm.getFileRef(pathStr, /* loadBuffer */ false);
    REQUIRE(refRes.has_value());
    FileEntryRef ref = *refRes;

    // Verify buffer is NOT yet loaded
    CHECK(!ref.isOpen());
    CHECK(ref.getBuffer() == nullptr);

    // Verify fileSize is already populated from initial stat
    CHECK(ref.getSize() == fileContent.size());

    // 2. Later load buffer on the previously seen entry
    auto bufRes = fm.getBufferForFile(ref);
    REQUIRE(bufRes.has_value());
    CHECK(ref.isOpen());
    CHECK(ref.getSize() == fileContent.size());
    CHECK(std::string_view(ref.getBuffer(), ref.getSize()) == fileContent);
}

TEST_CASE("FileManager - Directory pre-population and containment checks") {
    ScopedTempDir tempDir("slang_fm_dir_index_test");

    // Create test files
    auto f1 = tempDir.path / "test_a.svh";
    auto f2 = tempDir.path / "test_b.svh";
    auto subDir = tempDir.path / "subdir";
    std::error_code ec;
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    std::ofstream(f1) << "\n";
    std::ofstream(f2) << "\n";

    FileManager fm;
    auto dirRefRes = fm.getDirectoryRef(getU8Str(tempDir.path));
    REQUIRE(dirRefRes.has_value());
    DirectoryEntryRef dirRef = *dirRefRes;

    ec = fm.populateDirectory(dirRef);
    REQUIRE(!ec);
    CHECK(dirRef->isIndexAvailable());

    CHECK(dirRef->contains("test_a.svh"));
    CHECK(dirRef->contains("test_b.svh"));
    CHECK(dirRef->contains("subdir"));
    CHECK(!dirRef->contains("test_c.svh"));
}

TEST_CASE("FileManager - Directory cache hits and negative lookup caching") {
    ScopedTempDir tempDir("slang_fm_dir_cache_test");
    std::error_code ec;
    auto cachedSubdir = tempDir.path / "cached_subdir";
    fs::create_directories(cachedSubdir, ec);
    REQUIRE(!ec);

    FileManager fm;

    // Missing directory lookups are cached without repeatedly querying the OS.
    auto missingPath = getU8Str(tempDir.path / "does_not_exist");
    auto missing1 = fm.getDirectoryRef(missingPath);
    CHECK(!missing1.has_value());
    auto missing2 = fm.getDirectoryRef(missingPath);
    CHECK(!missing2.has_value());
    CHECK(missing1.error() == missing2.error());

    // Existing directory lookups remain served from cache even if deleted on
    // disk.
    std::string subdirPath = getU8Str(cachedSubdir);
    auto d1 = fm.getDirectoryRef(subdirPath);
    REQUIRE(d1.has_value());
    fs::remove_all(tempDir.path, ec);
    auto d2 = fm.getDirectoryRef(subdirPath);
    REQUIRE(d2.has_value());
    CHECK(d1->getDirEntry() == d2->getDirEntry());
}

TEST_CASE("OS - getFileStatus directory, missing file, and modTime") {
    ScopedTempDir tempDir("slang_os_status_test");
    auto filePath = tempDir.path / "sample.sv";
    {
        std::ofstream out(filePath, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module s; endmodule\n";
    }

    FileStatus dirStatus;
    REQUIRE(!OS::getFileStatus(tempDir.path, dirStatus));
    CHECK(dirStatus.isDirectory);
    CHECK(!dirStatus.isRegular);
    CHECK(dirStatus.fileSize == 0);

    FileStatus fileStatus;
    REQUIRE(!OS::getFileStatus(filePath, fileStatus));
    CHECK(!fileStatus.isDirectory);
    CHECK(fileStatus.isRegular);
    CHECK(fileStatus.fileSize == 20);

    std::error_code ec;
    auto fsModTime = fs::last_write_time(filePath, ec);
    REQUIRE(!ec);
    auto diff = fileStatus.modTime >= fsModTime ? (fileStatus.modTime - fsModTime)
                                                : (fsModTime - fileStatus.modTime);
    auto diffSecs = std::chrono::duration_cast<std::chrono::seconds>(diff).count();
    CHECK(diffSecs <= 2);

    FileStatus missingStatus;
    auto missingEc = OS::getFileStatus(tempDir.path / "missing.sv", missingStatus);
    CHECK(missingEc == std::errc::no_such_file_or_directory);
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("FileManager - stdin, FIFO, directories, and permissions") {
    ScopedTempDir tempDir("slang_fm_posix_edge_test");

    // 1. Directory passed to getFileRef yields is_a_directory
    {
        FileManager fm;
        auto dirRes = fm.getFileRef(getU8Str(tempDir.path));
        CHECK(!dirRes.has_value());
        CHECK(dirRes.error() == std::errc::is_a_directory);
    }

    // 2. Stdin ("-") reading via redirected pipe on STDIN_FILENO
    {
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

        std::string stdinText = "module from_stdin; endmodule";
        ssize_t written = ::write(pipeFds[1], stdinText.data(), stdinText.size());
        REQUIRE(written == static_cast<ssize_t>(stdinText.size()));
        ::close(pipeFds[1]);
        pipeFds[1] = -1;

        REQUIRE(::dup2(pipeFds[0], STDIN_FILENO) >= 0);
        ::close(pipeFds[0]);
        pipeFds[0] = -1;

        FileManager fm;
        auto stdinRes = fm.getFileRef("-");
        REQUIRE(stdinRes.has_value());
        CHECK(!stdinRes->isVirtualFile());
        CHECK(stdinRes->getBufferView() == stdinText);
        CHECK(stdinRes->getBufferViewWithNull().size() == stdinText.size() + 1);
        CHECK(stdinRes->getBufferViewWithNull().back() == '\0');
    }

#    if defined(SLANG_USE_THREADS)
    // 3. Named FIFO (mkfifo) non-regular streaming
    {
        auto fifoPath = tempDir.path / "input.fifo";
        std::string fifoPathStr = getU8Str(fifoPath);
        REQUIRE(::mkfifo(fifoPathStr.c_str(), 0644) == 0);

        std::string fifoPayload = "module from_fifo; endmodule\n";
        std::thread writer([&]() {
            int wfd = ::open(fifoPathStr.c_str(), O_WRONLY);
            if (wfd >= 0) {
                size_t sent = 0;
                while (sent < fifoPayload.size()) {
                    ssize_t n = ::write(wfd, fifoPayload.data() + sent, fifoPayload.size() - sent);
                    if (n <= 0)
                        break;
                    sent += static_cast<size_t>(n);
                }
                ::close(wfd);
            }
        });

        FileManager fm;
        auto fifoRes = fm.getFileRef(fifoPathStr);
        writer.join();
        REQUIRE(fifoRes.has_value());
        CHECK(!fifoRes->isVirtualFile());
        CHECK(fifoRes->getBufferView() == fifoPayload);
        CHECK(fifoRes->getBufferViewWithNull().back() == '\0');
    }
#    endif

    // 4. Execute-only (0111) directory and unreadable (0000) file (non-root only)
    if (::geteuid() != 0) {
        auto execOnlyDir = tempDir.path / "exec_only";
        std::error_code ec;
        fs::create_directories(execOnlyDir, ec);
        REQUIRE(!ec);

        auto innerFile = execOnlyDir / "inner.svh";
        {
            std::ofstream out(innerFile);
            out << "`define INNER_OK 1\n";
        }
        auto unreadableFile = tempDir.path / "unreadable.sv";
        {
            std::ofstream out(unreadableFile);
            out << "module secret; endmodule\n";
        }

        std::string execOnlyStr = getU8Str(execOnlyDir);
        std::string unreadableStr = getU8Str(unreadableFile);
        REQUIRE(::chmod(execOnlyStr.c_str(), 0111) == 0);
        REQUIRE(::chmod(unreadableStr.c_str(), 0000) == 0);
        ScopeGuard restorePerms([&]() {
            ::chmod(execOnlyStr.c_str(), 0755);
            ::chmod(unreadableStr.c_str(), 0644);
        });

        FileManager fm;
        auto dirRef = fm.getDirectoryRef(execOnlyStr);
        REQUIRE(dirRef.has_value());
        std::error_code popEc = fm.populateDirectory(*dirRef);
        CHECK(popEc == std::errc::permission_denied);
        CHECK(!(*dirRef)->isIndexAvailable());

        // Retrying populateDirectory preserves failure without throwing or marking
        // empty index available, and files inside the 0111 dir remain readable.
        CHECK(fm.populateDirectory(*dirRef) == popEc);
        auto innerRes = fm.getFileRef(getU8Str(innerFile));
        REQUIRE(innerRes.has_value());
        CHECK(innerRes->getBufferView() == "`define INNER_OK 1\n");

        auto unread1 = fm.getFileRef(unreadableStr, /* loadBuffer */ true);
        CHECK(!unread1.has_value());
        CHECK(unread1.error() == std::errc::permission_denied);
        CHECK(fm.isCached(unreadableStr));
        auto unread2 = fm.getFileRef(unreadableStr, /* loadBuffer */ true);
        CHECK(!unread2.has_value());
        CHECK(unread2.error() == std::errc::permission_denied);
    }
}
#endif

TEST_CASE("SegmentedVector, ConcurrentIndexedVector, and MemoryBuffer checks") {
    // Move semantics on MemoryBuffer
    auto mb1 = MemoryBuffer::createVirtual("abc"sv);
    REQUIRE(mb1 != nullptr);
    const char* origPtr = mb1->getBufferStart();
    MemoryBuffer mb2(std::move(*mb1));
    CHECK(mb1->getBufferStart() == nullptr);
    CHECK(mb2.getBufferStart() == origPtr);
    CHECK(mb2.getBufferView() == "abc");
    CHECK(mb2.getBufferViewWithNull().size() == 4);
    CHECK(mb2.getBufferViewWithNull().back() == '\0');

    MemoryBuffer mb3;
    mb3 = std::move(mb2);
    CHECK(mb2.getBufferStart() == nullptr);
    CHECK(mb3.getBufferStart() == origPtr);
    CHECK(mb3.getBufferView() == "abc");

    // Capacity overflow throws std::length_error even in release builds
    SegmentedVector<int, 4, 2> smallVec;
    for (int i = 0; i < 8; ++i) {
        smallVec.push_back(i);
    }
    CHECK(smallVec.size() == 8);
    CHECK(smallVec.find(999) == nullptr);

    ConcurrentIndexedVector<int, 4, 2> smallIdxVec;
    CHECK(smallIdxVec.emplace(7, 77) == 77);
    CHECK(smallIdxVec.find(999) == nullptr);

#if __cpp_exceptions
    CHECK_THROWS_AS(smallVec.push_back(99), std::length_error);
    CHECK_THROWS_AS(smallIdxVec.emplace(8, 88), std::length_error);
#endif
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("SegmentedVector - concurrent emplace_back_indexed and find") {
    SegmentedVector<int, 64, 64> vec;
    constexpr int NumThreads = 16;
    constexpr int ItemsPerThread = 200;

    std::vector<std::vector<int>> recorded(NumThreads, std::vector<int>(ItemsPerThread, -1));
    std::atomic<int> startBarrier{0};
    std::vector<std::thread> threads;
    for (int t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1);
            while (startBarrier.load() < NumThreads)
                std::this_thread::yield();
            for (int k = 0; k < ItemsPerThread; ++k) {
                int val = t * 1000 + k;
                auto [idx, ref] = vec.emplace_back_indexed(val);
                const int* found = vec.find(idx);
                if (ref == val && found != nullptr && *found == val) {
                    recorded[t][k] = static_cast<int>(idx);
                }
            }
        });
    }
    for (auto& th : threads)
        th.join();

    CHECK(vec.size() == NumThreads * ItemsPerThread);
    std::vector<bool> seenIdx(NumThreads * ItemsPerThread, false);
    for (int t = 0; t < NumThreads; ++t) {
        for (int k = 0; k < ItemsPerThread; ++k) {
            int idx = recorded[t][k];
            REQUIRE(idx >= 0);
            REQUIRE(idx < NumThreads * ItemsPerThread);
            CHECK(!seenIdx[idx]);
            seenIdx[idx] = true;
            const int* found = vec.find(idx);
            REQUIRE(found != nullptr);
            CHECK(*found == t * 1000 + k);
        }
    }
}

TEST_CASE("ConcurrentIndexedVector - sparse and racing emplace") {
    ConcurrentIndexedVector<int, 16, 256> vec;
    constexpr int NumThreads = 16;
    constexpr size_t SharedHighIdx = 513;

    std::atomic<int> startBarrier{0};
    std::vector<int> winners(NumThreads, -1);
    std::vector<std::thread> threads;
    for (int t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1);
            while (startBarrier.load() < NumThreads)
                std::this_thread::yield();
            winners[t] = vec.emplace(SharedHighIdx, t + 100);
            vec.emplace(static_cast<size_t>(t) * 37, t + 1);
        });
    }
    for (auto& th : threads)
        th.join();

    const int* shared = vec.find(SharedHighIdx);
    REQUIRE(shared != nullptr);
    for (int t = 0; t < NumThreads; ++t) {
        CHECK(winners[t] == *shared);
        const int* unique = vec.find(static_cast<size_t>(t) * 37);
        REQUIRE(unique != nullptr);
        CHECK(*unique == t + 1);
    }
    CHECK(vec.find(999999) == nullptr);
}

TEST_CASE("FileManager - racing createVirtualFile returns file_exists to losers") {
    FileManager fm;
    constexpr int NumThreads = 16;
    std::atomic<int> startBarrier{0};
    std::atomic<int> successes{0};
    std::atomic<int> existsErrors{0};
    std::vector<std::thread> threads;

    for (int t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1);
            while (startBarrier.load() < NumThreads)
                std::this_thread::yield();
            std::string text = "module race_" + std::to_string(t) + "; endmodule";
            auto res = fm.createVirtualFile("virtual_race_shared.sv", text);
            if (res.has_value()) {
                successes.fetch_add(1);
            }
            else if (res.error() == std::errc::file_exists) {
                existsErrors.fetch_add(1);
            }
        });
    }
    for (auto& th : threads)
        th.join();

    CHECK(successes.load() == 1);
    CHECK(existsErrors.load() == NumThreads - 1);
}

TEST_CASE("FileManager - TLS path cache instance isolation and shared lookup") {
    ScopedTempDir tempDir("slang_fm_tls_isolation_test");

    auto fShared = tempDir.path / "shared_hdr.svh";
    std::ofstream(fShared) << "`define SHARED_HDR 1\n";
    std::string sharedPath = getU8Str(fShared);

    // Create and destroy two FileManagers at the same aligned storage address to
    // verify TLS path cache entries are isolated by instanceId rather than
    // address.
    alignas(FileManager) unsigned char storage[sizeof(FileManager)];
    PathID firstId;
    {
        auto* fm1 = new (storage) FileManager();
        auto idRes = fm1->internPath(sharedPath);
        REQUIRE(idRes.has_value());
        firstId = *idRes;
        CHECK(fm1->getFileRef(sharedPath).has_value());
        fm1->~FileManager();
    }
    {
        auto* fm2 = new (storage) FileManager();
        CHECK(!fm2->getPathID(sharedPath).has_value());
        auto idRes2 = fm2->internPath("other_only_in_fm2.svh");
        REQUIRE(idRes2.has_value());
        CHECK(*idRes2 == firstId);
        fm2->~FileManager();
    }

    // Cross-thread TLS isolation: worker populates TLS on fm1; main destroys
    // fm1 (clearing only main's TLS) and constructs fm2 at the same address
    // before the worker queries fm2.
    {
        alignas(FileManager) unsigned char crossStorage[sizeof(FileManager)];
        auto* fm1 = new (crossStorage) FileManager();
        auto* fm2Ptr = static_cast<FileManager*>(nullptr);
        std::atomic<int> workerReady{0};
        std::atomic<int> fm2Ready{0};
        bool crossThreadOk = false;

        std::thread crossWorker([&]() {
            auto id1 = fm1->internPath(sharedPath);
            auto ref1 = fm1->getFileRef(sharedPath);
            workerReady.store(1, std::memory_order_release);
            while (fm2Ready.load(std::memory_order_acquire) == 0) {
                std::this_thread::yield();
            }
            bool miss = !fm2Ptr->getPathID(sharedPath).has_value();
            auto id2 = fm2Ptr->internPath("worker_only_in_fm2.svh");
            crossThreadOk = id1.has_value() && ref1.has_value() && miss && id2.has_value() &&
                            fm2Ptr->getInternedPath(*id2) == "worker_only_in_fm2.svh";
        });

        while (workerReady.load(std::memory_order_acquire) == 0) {
            std::this_thread::yield();
        }
        fm1->~FileManager();
        auto* fm2 = new (crossStorage) FileManager();
        fm2Ptr = fm2;
        fm2Ready.store(1, std::memory_order_release);
        crossWorker.join();

        REQUIRE(crossThreadOk);
        fm2->~FileManager();
    }

    FileManager fm;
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
            for (int iter = 0; iter < 50; ++iter) {
                auto ref = fm.getFileRef(sharedPath);
                if (!ref.has_value() || ref->getBuffer() == nullptr)
                    ok = false;
            }
            auto idRes = fm.getPathID(sharedPath);
            if (!idRes.has_value() || fm.getInternedPath(*idRes) != sharedPath) {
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

    ContentCache cc(MemoryBuffer::createVirtual("a\nb\n"sv));
    auto compute = [](std::string_view buf, std::vector<size_t>& offsets) {
        offsets.push_back(0);
        for (size_t i = 0; i < buf.size(); ++i) {
            if (buf[i] == '\n')
                offsets.push_back(i + 1);
        }
    };
    constexpr int OffsetThreads = 8;
    std::atomic<int> offsetBarrier{0};
    std::vector<size_t> offsetSizes(OffsetThreads, 0);
    std::vector<std::thread> offsetThreads;
    for (int t = 0; t < OffsetThreads; ++t) {
        offsetThreads.emplace_back([&, t]() {
            offsetBarrier.fetch_add(1);
            while (offsetBarrier.load() < OffsetThreads)
                std::this_thread::yield();
            offsetSizes[t] = cc.ensureLineOffsets(compute).size();
        });
    }
    for (auto& th : offsetThreads)
        th.join();
    for (int t = 0; t < OffsetThreads; ++t) {
        CHECK(offsetSizes[t] == 3);
    }
}
#endif

TEST_CASE("FileManager - lookupCachedFile and hasVirtualFilesInDirectories") {
    FileManager fm;
    CHECK(!fm.hasVirtualFiles());
    CHECK(!fm.hasVirtualFilesInDirectories());

    // Bare virtual filename has no directory component.
    auto bare = fm.createVirtualFile("bare_only.svh", "`define BARE 1\n"sv);
    REQUIRE(bare.has_value());
    CHECK(fm.hasVirtualFiles());
    CHECK(!fm.hasVirtualFilesInDirectories());

    auto foundBare = fm.lookupCachedFile("", "bare_only.svh");
    REQUIRE(foundBare.has_value());
    CHECK(*foundBare == *bare);

    // Virtual file with directory component flips the fast flag.
    auto nested = fm.createVirtualFile("/vdir/hdr.svh", "`define VHDR 1\n"sv);
    REQUIRE(nested.has_value());
    CHECK(fm.hasVirtualFiles());
    CHECK(fm.hasVirtualFilesInDirectories());

    auto foundNested = fm.lookupCachedFile("/vdir", "hdr.svh");
    REQUIRE(foundNested.has_value());
    CHECK(*foundNested == *nested);

    // Cache miss must neither touch disk nor intern the probe path.
    CHECK(!fm.lookupCachedFile("/vdir", "missing.svh").has_value());
    CHECK(!fm.getPathID("/vdir/missing.svh").has_value());

    // Absolute relPath overrides dir argument.
    auto foundAbsOverride = fm.lookupCachedFile("/ignored_dir", "/vdir/hdr.svh");
    REQUIRE(foundAbsOverride.has_value());
    CHECK(*foundAbsOverride == *nested);

    // Dot-relative virtual paths normalize on miss without interning probe keys.
    auto foundDotCurrent = fm.lookupCachedFile("/vdir", "./hdr.svh");
    REQUIRE(foundDotCurrent.has_value());
    CHECK(*foundDotCurrent == *nested);
    CHECK(!fm.getPathID("/vdir/./hdr.svh").has_value());

    auto foundDotParent = fm.lookupCachedFile("/vdir/sub", "../hdr.svh");
    REQUIRE(foundDotParent.has_value());
    CHECK(*foundDotParent == *nested);
    CHECK(!fm.getPathID("/vdir/sub/../hdr.svh").has_value());

    auto foundBareDot = fm.lookupCachedFile("", "./bare_only.svh");
    REQUIRE(foundBareDot.has_value());
    CHECK(*foundBareDot == *bare);

    // Dotfile names must neither trigger normalization allocations on miss nor
    // break exact or dot-relative lookups.
    CHECK(!fm.lookupCachedFile("/vdir", ".hidden.svh").has_value());
    CHECK(!fm.getPathID("/vdir/.hidden.svh").has_value());
    auto dotfile = fm.createVirtualFile("/vdir/.hidden.svh", "`define DH 1\n"sv);
    auto dotdotfile = fm.createVirtualFile("/vdir/..hidden.svh", "`define DDH 1\n"sv);
    REQUIRE(dotfile.has_value());
    REQUIRE(dotdotfile.has_value());
    CHECK(fm.lookupCachedFile("/vdir", ".hidden.svh") == *dotfile);
    CHECK(fm.lookupCachedFile("/vdir", "./.hidden.svh") == *dotfile);
    CHECK(fm.lookupCachedFile("/vdir/sub", "../.hidden.svh") == *dotfile);
    CHECK(fm.lookupCachedFile("/vdir", "..hidden.svh") == *dotdotfile);
    CHECK(fm.lookupCachedFile("/vdir/sub", "../..hidden.svh") == *dotdotfile);

    // Unnormalized virtual registrations keep their caller spelling while
    // resolving normalized probes without interning probe keys.
    auto unnorm = fm.createVirtualFile("/unnorm/sub/../hdr.svh", "`define UNNORM_V 1\n"sv);
    REQUIRE(unnorm.has_value());
    CHECK(unnorm->getPath() == "/unnorm/sub/../hdr.svh");
    CHECK(fm.getCanonicalName(*unnorm) == "/unnorm/sub/../hdr.svh");
    CHECK(fm.lookupCachedFile("/unnorm", "hdr.svh") == *unnorm);
    CHECK(fm.lookupCachedFile("/unnorm", "./hdr.svh") == *unnorm);
    CHECK(fm.lookupCachedFile("/unnorm/other", "../hdr.svh") == *unnorm);
    CHECK(!fm.getPathID("/unnorm/hdr.svh").has_value());

    // Duplicate slashes in virtual registrations resolve collapsed lookups.
    auto dupSlash = fm.createVirtualFile("/dup//hdr.svh", "`define DUP_V 1\n"sv);
    REQUIRE(dupSlash.has_value());
    CHECK(fm.lookupCachedFile("/dup", "hdr.svh") == *dupSlash);
    CHECK(!fm.getPathID("/dup/hdr.svh").has_value());

    // Virtual paths whose normalized form retains leading `..` still resolve
    // when probed with the normalized spelling.
    auto relVirt = fm.createVirtualFile("./../rel_virt.svh", "`define REL_V 1\n"sv);
    REQUIRE(relVirt.has_value());
    CHECK(fm.lookupCachedFile("", "../rel_virt.svh") == *relVirt);
    CHECK(fm.lookupCachedFile("", "sub/../../rel_virt.svh") == *relVirt);
    CHECK(!fm.getPathID("../rel_virt.svh").has_value());

    // Exact virtual keys take precedence over normalized aliases.
    auto precAlias = fm.createVirtualFile("/prec/sub/../hdr.svh", "`define PREC_A 1\n"sv);
    auto precExact = fm.createVirtualFile("/prec/hdr.svh", "`define PREC_E 1\n"sv);
    REQUIRE(precAlias.has_value());
    REQUIRE(precExact.has_value());
    CHECK(fm.lookupCachedFile("/prec", "hdr.svh") == *precExact);
    CHECK(fm.lookupCachedFile("/prec", "./hdr.svh") == *precExact);

#if defined(_WIN32)
    auto winDriveRel = fm.createVirtualFile("C:hdr.svh", "`define WIN_DRIVE_REL 1\n"sv);
    REQUIRE(winDriveRel.has_value());
    auto foundDriveDot = fm.lookupCachedFile("C:", "./hdr.svh");
    REQUIRE(foundDriveDot.has_value());
    CHECK(*foundDriveDot == *winDriveRel);
    auto foundDriveParent = fm.lookupCachedFile("C:", "sub/../hdr.svh");
    REQUIRE(foundDriveParent.has_value());
    CHECK(*foundDriveParent == *winDriveRel);

    auto winBackslash = fm.createVirtualFile("C:\\vdir\\win_bs.svh", "`define WIN_BS 1\n"sv);
    REQUIRE(winBackslash.has_value());
    CHECK(winBackslash->getPath() == "C:\\vdir\\win_bs.svh");
    CHECK(fm.lookupCachedFile("C:\\vdir", "win_bs.svh") == *winBackslash);
    CHECK(fm.lookupCachedFile("C:/vdir", "win_bs.svh") == *winBackslash);
    CHECK(fm.lookupCachedFile("C:\\vdir\\sub", "..\\win_bs.svh") == *winBackslash);
#endif

    // Cached negative lookup error returns nullopt.
    ScopedTempDir tempDir("slang_fm_lookup_cached_err_test");
    std::string missingPhysical = getU8Str(tempDir.path / "missing_cached.sv");
    CHECK(!fm.getFileRef(missingPhysical).has_value());
    CHECK(!fm.lookupCachedFile(getU8Str(tempDir.path), "missing_cached.sv").has_value());

    // Cached physical files match directly, but dot-normalized fallback applies
    // only to virtual files so `..` never bypasses on-disk symlinks.
    auto physPath = tempDir.path / "phys.sv";
    {
        std::ofstream out(physPath);
        out << "module phys; endmodule\n";
    }
    auto physRef = fm.getFileRef(getU8Str(physPath));
    REQUIRE(physRef.has_value());
    CHECK(fm.lookupCachedFile(getU8Str(tempDir.path), "phys.sv").has_value());
    CHECK(!fm.lookupCachedFile(getU8Str(tempDir.path / "sub"), "../phys.sv").has_value());
}

TEST_CASE("FileManager - getCanonicalName leaves stdin verbatim") {
    ScopedTempDir tempDir("slang_fm_stdin_canon_test");
    {
        std::ofstream out(tempDir.path / "-");
        REQUIRE(out.is_open());
        out << "module dash_file; endmodule\n";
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

    FileManager fm;
    auto stdinRef = fm.getFileRef("-", /* loadBuffer */ false);
    REQUIRE(stdinRef.has_value());
    CHECK(fm.getCanonicalName(*stdinRef) == "-");
}

TEST_CASE("FileManager - createVirtualFile returns file_exists after cached error") {
    ScopedTempDir tempDir("slang_fm_virt_after_err_test");
    std::string missingPath = getU8Str(tempDir.path / "missing_first.sv");

    FileManager fm;
    auto first = fm.getFileRef(missingPath);
    CHECK(!first.has_value());
    CHECK(first.error() == std::errc::no_such_file_or_directory);

    auto virt = fm.createVirtualFile(missingPath, "module v; endmodule\n"sv);
    CHECK(!virt.has_value());
    CHECK(virt.error() == std::errc::file_exists);
}

TEST_CASE("FileManager - deferred load failure is cached across retries") {
    ScopedTempDir tempDir("slang_fm_deferred_err_test");
    auto target = tempDir.path / "ephemeral.sv";
    {
        std::ofstream out(target);
        REQUIRE(out.is_open());
        out << "module eph; endmodule\n";
    }
    std::string targetStr = getU8Str(target);

    FileManager fm;
    auto refRes = fm.getFileRef(targetStr, /* loadBuffer */ false);
    REQUIRE(refRes.has_value());
    FileEntryRef ref = *refRes;
    CHECK(!ref.isOpen());

    std::error_code ec;
    REQUIRE(fs::remove(target, ec));
    REQUIRE(!ec);

    auto buf1 = fm.getBufferForFile(ref);
    CHECK(!buf1.has_value());
    CHECK(buf1.error() == std::errc::no_such_file_or_directory);

    // Recreate the file on disk and verify permanent failure caching holds.
    {
        std::ofstream out(target);
        REQUIRE(out.is_open());
        out << "module eph_recreated; endmodule\n";
    }
    auto buf2 = fm.getBufferForFile(ref);
    CHECK(!buf2.has_value());
    CHECK(buf2.error() == buf1.error());
    CHECK(!ref.isOpen());
}

TEST_CASE("FileManager - evictAllPhysicalPages across mixed buffer types") {
    ScopedTempDir tempDir("slang_fm_mixed_evict_test");

    auto writeBinaryFile = [&](std::string_view name, const std::string& data) {
        auto p = tempDir.path / name;
        std::ofstream out(p, std::ios::binary);
        REQUIRE(out.is_open());
        if (!data.empty()) {
            out.write(data.data(), static_cast<std::streamsize>(data.size()));
        }
        return getU8Str(p);
    };

    auto makePattern = [](size_t len, char seed) {
        std::string s(len, seed);
        for (size_t i = 0; i < len; ++i) {
            s[i] = static_cast<char>('a' + ((i + static_cast<size_t>(seed)) % 26));
        }
        return s;
    };

    std::string smallData = makePattern(100, 1);
    std::string page4kData = makePattern(4096, 3);
    std::string mmapData = makePattern(20000, 5);
    std::string virtData = makePattern(250, 7);

    FileManager fm;
    auto emptyRef = fm.getFileRef(writeBinaryFile("empty.sv", ""));
    auto smallRef = fm.getFileRef(writeBinaryFile("small.sv", smallData));
    auto page4kRef = fm.getFileRef(writeBinaryFile("page4k.sv", page4kData));
    auto mmapRef = fm.getFileRef(writeBinaryFile("mmap20k.sv", mmapData));
    auto virtRef = fm.createVirtualFile("mixed_virt.sv", virtData);

    REQUIRE(emptyRef.has_value());
    REQUIRE(smallRef.has_value());
    REQUIRE(page4kRef.has_value());
    REQUIRE(mmapRef.has_value());
    REQUIRE(virtRef.has_value());

    fm.evictAllPhysicalPages();

    CHECK(emptyRef->getBufferView().empty());
    CHECK(emptyRef->getBufferViewWithNull() == std::string_view("\0", 1));
    CHECK(smallRef->getBufferView() == smallData);
    CHECK(smallRef->getBufferViewWithNull().back() == '\0');
    CHECK(page4kRef->getBufferView() == page4kData);
    CHECK(page4kRef->getBufferViewWithNull().back() == '\0');
    CHECK(mmapRef->getBufferView() == mmapData);
    CHECK(mmapRef->getBufferViewWithNull().back() == '\0');
    CHECK(virtRef->getBufferView() == virtData);
    CHECK(virtRef->getBufferViewWithNull().back() == '\0');
}

TEST_CASE("SegmentedVector and ConcurrentIndexedVector - L1 chunk directory growth") {
    constexpr size_t Count = 300; // Crosses L2Size = 256 boundary.
    SegmentedVector<int, 1, 512> segVec;
    for (size_t i = 0; i < Count; ++i) {
        segVec.push_back(static_cast<int>(i * 3 + 1));
    }
    CHECK(segVec.size() == Count);
    for (size_t i = 0; i < Count; ++i) {
        const int* val = segVec.find(i);
        REQUIRE(val != nullptr);
        CHECK(*val == static_cast<int>(i * 3 + 1));
    }
    CHECK(segVec.find(Count) == nullptr);

    ConcurrentIndexedVector<int, 1, 512> idxVec;
    const std::vector<size_t> sparseIndices = {0, 255, 256, 257, 300, 511};
    for (size_t idx : sparseIndices) {
        idxVec.emplace(idx, static_cast<int>(idx + 42));
    }
    for (size_t idx : sparseIndices) {
        const int* val = idxVec.find(idx);
        REQUIRE(val != nullptr);
        CHECK(*val == static_cast<int>(idx + 42));
    }
    CHECK(idxVec.find(1) == nullptr);
    CHECK(idxVec.find(258) == nullptr);
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("ContentCache - concurrent ensureLineOffsets and "
          "getLineOffsetsMemoryUsage") {
    std::string text;
    for (int i = 0; i < 64; ++i) {
        text += "line " + std::to_string(i) + "\n";
    }

    auto compute = [](std::string_view buf, std::vector<size_t>& offsets) {
        offsets.push_back(0);
        for (size_t i = 0; i < buf.size(); ++i) {
            if (buf[i] == '\n')
                offsets.push_back(i + 1);
        }
    };

    ContentCache expectedCache(MemoryBuffer::createVirtual(text));
    expectedCache.ensureLineOffsets(compute);
    const size_t expectedBytes = expectedCache.getLineOffsetsMemoryUsage();
    REQUIRE(expectedBytes > 0);

    constexpr int NumThreads = 12;
    for (int iter = 0; iter < 5; ++iter) {
        ContentCache cc(MemoryBuffer::createVirtual(text));
        std::atomic<int> startBarrier{0};
        std::vector<size_t> observedUsage(NumThreads, 0);
        std::vector<int> unexpectedUsage(NumThreads, 0);
        std::vector<std::thread> threads;

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1);
                while (startBarrier.load() < NumThreads)
                    std::this_thread::yield();
                if (t % 2 == 0) {
                    (void)cc.ensureLineOffsets(compute);
                    size_t used = cc.getLineOffsetsMemoryUsage();
                    if (used != expectedBytes)
                        unexpectedUsage[t] = 1;
                }
                else {
                    size_t used = cc.getLineOffsetsMemoryUsage();
                    if (used != 0 && used != expectedBytes)
                        unexpectedUsage[t] = 1;
                    (void)cc.ensureLineOffsets(compute);
                }
                observedUsage[t] = cc.getLineOffsetsMemoryUsage();
            });
        }
        for (auto& th : threads)
            th.join();

        for (int t = 0; t < NumThreads; ++t) {
            CHECK(unexpectedUsage[t] == 0);
            CHECK(observedUsage[t] == expectedBytes);
        }
    }
}

TEST_CASE("FileManager - racing createVirtualFile and getFileRef serialize") {
    // 1. Race against a missing disk file
    {
        ScopedTempDir tempDir("slang_fm_race_missing_test");
        std::string target = getU8Str(tempDir.path / "race_missing.sv");

        FileManager fm;
        constexpr int NumThreads = 12;
        std::atomic<int> startBarrier{0};
        std::vector<std::thread> threads;
        std::atomic<int> virtWins{0};
        std::atomic<int> badCreateErr{0};

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1);
                while (startBarrier.load() < NumThreads)
                    std::this_thread::yield();
                if (t == 0) {
                    auto res = fm.createVirtualFile(target, "virtual_payload"sv);
                    if (res.has_value()) {
                        virtWins.fetch_add(1);
                    }
                    else if (res.error() != std::errc::file_exists) {
                        badCreateErr.fetch_add(1);
                    }
                }
                else {
                    (void)fm.getFileRef(target, /* loadBuffer */ true);
                }
            });
        }
        for (auto& th : threads)
            th.join();
        CHECK(badCreateErr.load() == 0);

        auto after = fm.getFileRef(target, /* loadBuffer */ true);
        if (virtWins.load() == 1) {
            REQUIRE(after.has_value());
            CHECK(after->isVirtualFile());
            CHECK(after->getBufferView() == "virtual_payload");
        }
        else {
            CHECK(!after.has_value());
            CHECK(after.error() == std::errc::no_such_file_or_directory);
        }
    }

    // 2. Race against an existing disk file
    {
        ScopedTempDir tempDir("slang_fm_race_disk_test");
        auto targetPath = tempDir.path / "race_disk.sv";
        {
            std::ofstream out(targetPath);
            REQUIRE(out.is_open());
            out << "disk_payload";
        }
        std::string target = getU8Str(targetPath);

        FileManager fm;
        constexpr int NumThreads = 12;
        std::atomic<int> startBarrier{0};
        std::vector<std::thread> threads;
        std::atomic<int> virtWins{0};
        std::atomic<int> badCreateErr{0};
        std::atomic<int> failedDiskReads{0};

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1);
                while (startBarrier.load() < NumThreads)
                    std::this_thread::yield();
                if (t == 0) {
                    auto res = fm.createVirtualFile(target, "virtual_payload"sv);
                    if (res.has_value()) {
                        virtWins.fetch_add(1);
                    }
                    else if (res.error() != std::errc::file_exists) {
                        badCreateErr.fetch_add(1);
                    }
                }
                else {
                    auto res = fm.getFileRef(target, /* loadBuffer */ true);
                    if (!res.has_value()) {
                        failedDiskReads.fetch_add(1);
                    }
                }
            });
        }
        for (auto& th : threads)
            th.join();
        CHECK(badCreateErr.load() == 0);
        CHECK(failedDiskReads.load() == 0);

        auto after = fm.getFileRef(target, /* loadBuffer */ true);
        REQUIRE(after.has_value());
        if (virtWins.load() == 1) {
            CHECK(after->isVirtualFile());
            CHECK(after->getBufferView() == "virtual_payload");
        }
        else {
            CHECK(!after->isVirtualFile());
            CHECK(after->getBufferView() == "disk_payload");
        }
    }
}

TEST_CASE("FileManager - hasVirtualFilesInDirectories visible before seenEntries "
          "publication") {
    constexpr int NumIters = 100;
    for (int iter = 0; iter < NumIters; ++iter) {
        FileManager fm;
        std::atomic<bool> stop{false};
        std::atomic<bool> sawInconsistent{false};

        std::thread reader([&]() {
            while (!stop.load(std::memory_order_acquire)) {
                if (fm.lookupCachedFile("", "bare_sync.svh").has_value() && !fm.hasVirtualFiles()) {
                    sawInconsistent.store(true, std::memory_order_relaxed);
                    break;
                }
            }
        });

        REQUIRE(fm.createVirtualFile("bare_sync.svh", "`define BARE_SYNC 1\n"sv).has_value());
        stop.store(true, std::memory_order_release);
        reader.join();
        CHECK(!sawInconsistent.load(std::memory_order_relaxed));
        CHECK(fm.hasVirtualFiles());
        CHECK(!fm.hasVirtualFilesInDirectories());
    }

    for (int iter = 0; iter < NumIters; ++iter) {
        FileManager fm;
        std::atomic<bool> stop{false};
        std::atomic<bool> sawInconsistent{false};

        std::thread reader([&]() {
            while (!stop.load(std::memory_order_acquire)) {
                if (fm.lookupCachedFile("/vdir_sync", "hdr.svh").has_value() &&
                    (!fm.hasVirtualFiles() || !fm.hasVirtualFilesInDirectories())) {
                    sawInconsistent.store(true, std::memory_order_relaxed);
                    break;
                }
            }
        });

        REQUIRE(fm.createVirtualFile("/vdir_sync/hdr.svh", "`define SYNC 1\n"sv).has_value());
        stop.store(true, std::memory_order_release);
        reader.join();
        CHECK(!sawInconsistent.load(std::memory_order_relaxed));
        CHECK(fm.hasVirtualFiles());
        CHECK(fm.hasVirtualFilesInDirectories());
    }

    for (int iter = 0; iter < NumIters; ++iter) {
        FileManager fm;
        std::atomic<bool> stop{false};
        std::atomic<bool> sawMissingFlag{false};
        std::atomic<bool> sawMissingNormalized{false};

        std::thread reader([&]() {
            while (!stop.load(std::memory_order_acquire)) {
                if (fm.lookupCachedFile("/vdir_sync_unnorm", "hdr.svh").has_value() &&
                    (!fm.hasVirtualFiles() || !fm.hasVirtualFilesInDirectories())) {
                    sawMissingFlag.store(true, std::memory_order_relaxed);
                    break;
                }
                if (fm.lookupCachedFile("/vdir_sync_unnorm/sub/..", "hdr.svh").has_value() &&
                    !fm.lookupCachedFile("/vdir_sync_unnorm", "hdr.svh").has_value()) {
                    sawMissingNormalized.store(true, std::memory_order_relaxed);
                    break;
                }
            }
        });

        REQUIRE(
            fm.createVirtualFile("/vdir_sync_unnorm/sub/../hdr.svh", "`define SYNC_UNNORM 1\n"sv)
                .has_value());
        stop.store(true, std::memory_order_release);
        reader.join();
        CHECK(!sawMissingFlag.load(std::memory_order_relaxed));
        CHECK(!sawMissingNormalized.load(std::memory_order_relaxed));
        CHECK(fm.hasVirtualFiles());
        CHECK(fm.hasVirtualFilesInDirectories());
    }
}

#    if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("FileManager - concurrent inFlightUIDs coalescing across links") {
    ScopedTempDir tempDir("slang_fm_uid_coalesce_test");
    auto origPath = tempDir.path / "canonical_target.sv";
    std::string payload = "module link_coalesce; logic a; endmodule\n";
    {
        std::ofstream out(origPath, std::ios::binary);
        REQUIRE(out.is_open());
        out << payload;
    }

    std::vector<std::string> aliases;
    aliases.push_back(getU8Str(origPath));
    std::error_code ec;
    for (int i = 0; i < 6; ++i) {
        auto sym = tempDir.path / ("sym_" + std::to_string(i) + ".sv");
        fs::create_symlink(origPath, sym, ec);
        REQUIRE(!ec);
        aliases.push_back(getU8Str(sym));

        auto hard = tempDir.path / ("hard_" + std::to_string(i) + ".sv");
        fs::create_hard_link(origPath, hard, ec);
        REQUIRE(!ec);
        aliases.push_back(getU8Str(hard));
    }

    FileManager fm;
    const size_t numThreads = aliases.size();
    std::atomic<int> startBarrier{0};
    std::vector<std::optional<FileEntryRef>> results(numThreads);
    std::vector<std::thread> threads;
    for (size_t t = 0; t < numThreads; ++t) {
        threads.emplace_back([&, t]() {
            startBarrier.fetch_add(1);
            while (startBarrier.load() < static_cast<int>(numThreads)) {
                std::this_thread::yield();
            }
            auto res = fm.getFileRef(aliases[t], /* loadBuffer */ true);
            if (res.has_value()) {
                results[t] = *res;
            }
        });
    }
    for (auto& th : threads)
        th.join();

    REQUIRE(results[0].has_value());
    const FileEntry* expectedEntry = results[0]->getFileEntry();
    const char* expectedBuf = results[0]->getBuffer();
    REQUIRE(expectedEntry != nullptr);
    REQUIRE(expectedBuf != nullptr);

    for (size_t t = 0; t < numThreads; ++t) {
        REQUIRE(results[t].has_value());
        CHECK(results[t]->getFileEntry() == expectedEntry);
        CHECK(results[t]->getBuffer() == expectedBuf);
        CHECK(results[t]->getBufferView() == payload);
    }
}

TEST_CASE("FileManager - deferred FIFO buffer load via getBufferForFile") {
    ScopedTempDir tempDir("slang_fm_deferred_fifo_test");
    auto fifoPath = tempDir.path / "deferred.fifo";
    std::string fifoPathStr = getU8Str(fifoPath);
    REQUIRE(::mkfifo(fifoPathStr.c_str(), 0644) == 0);

    FileManager fm;
    // loadBuffer=false stats without opening/blocking on the FIFO.
    auto refRes = fm.getFileRef(fifoPathStr, /* loadBuffer */ false);
    REQUIRE(refRes.has_value());
    CHECK(!refRes->isOpen());
    CHECK(refRes->getBuffer() == nullptr);

    std::string fifoPayload = "module deferred_fifo; endmodule\n";
    std::thread writer([&]() {
        int wfd = ::open(fifoPathStr.c_str(), O_WRONLY);
        if (wfd >= 0) {
            size_t sent = 0;
            while (sent < fifoPayload.size()) {
                ssize_t n = ::write(wfd, fifoPayload.data() + sent, fifoPayload.size() - sent);
                if (n <= 0)
                    break;
                sent += static_cast<size_t>(n);
            }
            ::close(wfd);
        }
    });

    auto bufRes = fm.getBufferForFile(*refRes);
    writer.join();
    REQUIRE(bufRes.has_value());
    CHECK(refRes->isOpen());
    CHECK(refRes->getBufferView() == fifoPayload);
    CHECK(refRes->getBufferViewWithNull().back() == '\0');
}
#    endif
#endif

TEST_CASE("FileManager - forEachEntry and getTotalAllocatedBytes accounting") {
    ScopedTempDir tempDir("slang_fm_accounting_test");

    auto writeBinary = [&](std::string_view name, const std::string& data) {
        auto p = tempDir.path / name;
        std::ofstream out(p, std::ios::binary);
        REQUIRE(out.is_open());
        if (!data.empty()) {
            out.write(data.data(), static_cast<std::streamsize>(data.size()));
        }
        return p;
    };

    constexpr size_t UnloadedLen = 64;
    constexpr size_t SmallLen = 100;
    constexpr size_t Page4kLen = 4096;
    constexpr size_t VirtLen = 250;
    size_t largeLen = 20000;
#if !defined(_WIN32) && !defined(__wasi__)
    long rawPageSize = ::sysconf(_SC_PAGESIZE);
    size_t pageSize = rawPageSize > 0 ? static_cast<size_t>(rawPageSize) : size_t(4096);
    largeLen = std::max<size_t>(20000, pageSize + 123);
    if (largeLen % pageSize == 0)
        ++largeLen;
#endif

    fs::path unloadedPath = writeBinary("unloaded.sv", std::string(UnloadedLen, 'u'));
    fs::path smallPath = writeBinary("small.sv", std::string(SmallLen, 's'));
    fs::path page4kPath = writeBinary("page4k.sv", std::string(Page4kLen, 'p'));
    fs::path largePath = writeBinary("large.sv", std::string(largeLen, 'l'));

    FileManager fm;
    auto unloadedRef = fm.getFileRef(getU8Str(unloadedPath), false);
    auto smallRef = fm.getFileRef(getU8Str(smallPath), true);
    auto page4kRef = fm.getFileRef(getU8Str(page4kPath), true);
    auto largeRef = fm.getFileRef(getU8Str(largePath), true);
    auto virtRef = fm.createVirtualFile("acct_virt.sv", std::string(VirtLen, 'v'));

    REQUIRE(unloadedRef.has_value());
    REQUIRE(smallRef.has_value());
    REQUIRE(page4kRef.has_value());
    REQUIRE(largeRef.has_value());
    REQUIRE(virtRef.has_value());

    CHECK(smallRef->getFileEntry()->getContentCache()->buffer->getAllocatedSize() == SmallLen + 1);
    CHECK(page4kRef->getFileEntry()->getContentCache()->buffer->getAllocatedSize() ==
          Page4kLen + 1);
#if !defined(_WIN32) && !defined(__wasi__)
    const size_t expectedLargeAlloc = largeLen;
#else
    const size_t expectedLargeAlloc = largeLen + 1;
#endif
    CHECK(largeRef->getFileEntry()->getContentCache()->buffer->getAllocatedSize() ==
          expectedLargeAlloc);
    CHECK(virtRef->getFileEntry()->getContentCache()->buffer->getAllocatedSize() == VirtLen + 1);

    const size_t expectedTotal = (SmallLen + 1) + (Page4kLen + 1) + expectedLargeAlloc +
                                 (VirtLen + 1);
    CHECK(fm.getTotalAllocatedBytes() == expectedTotal);

#if !defined(_WIN32) && !defined(__wasi__)
    auto symlinkPath = tempDir.path / "small_alias.sv";
    std::error_code ec;
    fs::create_symlink(smallPath, symlinkPath, ec);
    REQUIRE(!ec);
    auto aliasRef = fm.getFileRef(getU8Str(symlinkPath), true);
    REQUIRE(aliasRef.has_value());
    CHECK(aliasRef->getFileEntry() == smallRef->getFileEntry());
    CHECK(fm.getTotalAllocatedBytes() == expectedTotal);
#endif

    std::vector<const FileEntry*> seen;
    fm.forEachEntry([&](const FileEntry& entry) { seen.push_back(&entry); });
    CHECK(seen.size() == 5);
    auto containsEntry = [&](const FileEntry* target) {
        return std::find(seen.begin(), seen.end(), target) != seen.end();
    };
    CHECK(containsEntry(unloadedRef->getFileEntry()));
    CHECK(containsEntry(smallRef->getFileEntry()));
    CHECK(containsEntry(page4kRef->getFileEntry()));
    CHECK(containsEntry(largeRef->getFileEntry()));
    CHECK(containsEntry(virtRef->getFileEntry()));
}

#if defined(__linux__)
TEST_CASE("OS and FileManager - mapFile reads Linux /proc zero-size regular file") {
    std::error_code ec;
    if (!fs::exists("/proc/self/stat", ec))
        return;

    FileStatus status;
    REQUIRE(!OS::getFileStatus("/proc/self/stat", status));
    CHECK(status.isRegular);
    CHECK(status.fileSize == 0);

    const char* address = nullptr;
    size_t size = 0;
    size_t allocSize = 0;
    bool isFileMapped = false;
    REQUIRE(!OS::mapFile("/proc/self/stat", address, size, allocSize, isFileMapped));
    REQUIRE(address != nullptr);
    CHECK(size > 0);
    CHECK(allocSize == size + 1);
    CHECK(!isFileMapped);
    CHECK(address[size] == '\0');
    OS::freeMappedBuffer(address, allocSize, isFileMapped);

    FileManager fm;
    auto ref = fm.getFileRef("/proc/self/stat", /* loadBuffer */ true);
    REQUIRE(ref.has_value());
    CHECK(!ref->isVirtualFile());
    CHECK(!ref->getBufferView().empty());
    CHECK(ref->getBufferViewWithNull().back() == '\0');
}
#endif

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("FileManager - deferred stdin load and cached repeat lookup") {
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

    std::string payload = "module deferred_stdin; endmodule\n";
    ssize_t written = ::write(pipeFds[1], payload.data(), payload.size());
    REQUIRE(written == static_cast<ssize_t>(payload.size()));
    ::close(pipeFds[1]);
    pipeFds[1] = -1;

    REQUIRE(::dup2(pipeFds[0], STDIN_FILENO) >= 0);
    ::close(pipeFds[0]);
    pipeFds[0] = -1;

    FileManager fm;
    auto ref1 = fm.getFileRef("-", /* loadBuffer */ false);
    REQUIRE(ref1.has_value());
    CHECK(!ref1->isOpen());
    CHECK(ref1->getBuffer() == nullptr);

    auto buf = fm.getBufferForFile(*ref1);
    REQUIRE(buf.has_value());
    CHECK(ref1->isOpen());
    CHECK(ref1->getBufferView() == payload);
    CHECK(ref1->getBufferViewWithNull().back() == '\0');

    auto ref2 = fm.getFileRef("-", /* loadBuffer */ true);
    REQUIRE(ref2.has_value());
    CHECK(*ref2 == *ref1);
    CHECK(ref2->getBuffer() == ref1->getBuffer());
    CHECK(ref2->getBufferView() == payload);
}
#endif

TEST_CASE("OS - mapFile resets output parameters on error") {
    ScopedTempDir tempDir("slang_os_mapfile_err_reset_test");
    static constexpr char kSentinel = 'x';

    const char* address = &kSentinel;
    size_t size = 123;
    size_t allocSize = 456;
    bool isFileMapped = true;
    std::error_code ec = OS::mapFile(tempDir.path / "does_not_exist.sv", address, size, allocSize,
                                     isFileMapped);
    CHECK(ec);
    CHECK(address == nullptr);
    CHECK(size == 0);
    CHECK(allocSize == 0);
    CHECK(!isFileMapped);

    address = &kSentinel;
    size = 123;
    allocSize = 456;
    isFileMapped = true;
    ec = OS::mapFile(tempDir.path, address, size, allocSize, isFileMapped);
    CHECK(ec == std::errc::is_a_directory);
    CHECK(address == nullptr);
    CHECK(size == 0);
    CHECK(allocSize == 0);
    CHECK(!isFileMapped);
}

TEST_CASE("FileManager - setFilesVolatile bypasses mmap and survives in-place "
          "truncation") {
    ScopedTempDir tempDir("slang_fm_volatile_test");

    // Exceed max(16 KB, pageSize) even on 64 KB-page hosts, with a non-page
    // multiple size so non-volatile POSIX loads use mmap.
    const std::string payload(65536 + 123, 'v');
    auto filePath = tempDir.path / "volatile_large.sv";
    {
        std::ofstream out(filePath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out.write(payload.data(), static_cast<std::streamsize>(payload.size()));
        out.close();
    }

    FileManager fmDefault;
    CHECK(!fmDefault.getFilesVolatile());
#if !defined(_WIN32) && !defined(__wasi__)
    {
        auto defRef = fmDefault.getFileRef(getU8Str(filePath));
        REQUIRE(defRef.has_value());
        ContentCache* cache = defRef->getFileEntry()->getContentCache();
        REQUIRE(cache != nullptr);
        REQUIRE(cache->buffer != nullptr);
        CHECK(cache->buffer->isMemoryMapped());
    }
#endif

    FileManager fm;
    fm.setFilesVolatile(true);
    CHECK(fm.getFilesVolatile());

    auto volRef = fm.getFileRef(getU8Str(filePath));
    REQUIRE(volRef.has_value());
    ContentCache* volCache = volRef->getFileEntry()->getContentCache();
    REQUIRE(volCache != nullptr);
    REQUIRE(volCache->buffer != nullptr);
    CHECK(!volCache->buffer->isMemoryMapped());
    CHECK(volRef->getBufferView() == payload);
    CHECK(volRef->getBufferViewWithNull().back() == '\0');

    // Truncate and overwrite on disk, then trigger page eviction; the heap
    // buffer must stay intact without SIGBUS or torn bytes.
    {
        std::ofstream out(filePath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out << "truncated";
        out.close();
    }
    fm.evictAllPhysicalPages();
    CHECK(volRef->getBufferView() == payload);
    CHECK(volRef->getBufferViewWithNull().back() == '\0');
}

TEST_CASE("FileManager - getCanonicalName uses weakly_canonical and baseCwd anchor") {
    ScopedTempDir tempDir("slang_fm_canon_anchor_test");
    auto subDir = tempDir.path / "sub";
    std::error_code ec;
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    auto deletedTarget = subDir / "ephemeral.sv";
    {
        std::ofstream out(deletedTarget);
        out << "module ephemeral; endmodule\n";
    }

    auto origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    auto otherDir = tempDir.path / "other_cwd";
    fs::create_directories(otherDir, ec);
    REQUIRE(!ec);

    fs::path expectedTargetCanon = fs::weakly_canonical(deletedTarget, ec);
    REQUIRE(!ec);

    // Anchor FileManager in tempDir.path, open relative path and a deleted file
    // before moving CWD elsewhere, then lazily query getCanonicalName().
    fs::current_path(tempDir.path, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

    FileManager fm;
    auto relRef = fm.getFileRef("sub/ephemeral.sv");
    REQUIRE(relRef.has_value());

    auto virtRef = fm.createVirtualFile("virt/in_mem.sv", "module v; endmodule\n"sv);
    REQUIRE(virtRef.has_value());

    // Delete file from disk and move process CWD before first getCanonicalName().
    fs::remove(deletedTarget, ec);
    REQUIRE(!ec);
    fs::current_path(otherDir, ec);
    REQUIRE(!ec);

    CHECK(fm.getCanonicalName(*relRef) == getU8Str(expectedTargetCanon));
    CHECK(fm.getCanonicalName(relRef->getDir()) == getU8Str(expectedTargetCanon.parent_path()));
    CHECK(fm.getCanonicalName(*virtRef) == "virt/in_mem.sv");
}

#if __cpp_exceptions
TEST_CASE("SegmentedVector, ConcurrentIndexedVector, and ContentCache exception "
          "safety") {
    struct ThrowProbe {
        int value = 0;
        std::atomic<int>* dtors = nullptr;

        ThrowProbe(int v, bool shouldThrow, std::atomic<int>* dtorCounter) :
            value(v), dtors(dtorCounter) {
            if (shouldThrow) {
                throw std::runtime_error("boom");
            }
        }
        ~ThrowProbe() {
            if (dtors) {
                dtors->fetch_add(1, std::memory_order_relaxed);
            }
        }
    };

    // 1. SegmentedVector leaves failed slot unpublished and skips ~T().
    {
        std::atomic<int> dtors{0};
        {
            SegmentedVector<ThrowProbe, 4, 4> vec;
            auto [idx0, ref0] = vec.emplace_back_indexed(10, false, &dtors);
            CHECK(idx0 == 0);
            CHECK(ref0.value == 10);

            CHECK_THROWS_AS(vec.emplace_back_indexed(20, true, &dtors), std::runtime_error);
            CHECK(vec.find(1) == nullptr);

            auto [idx2, ref2] = vec.emplace_back_indexed(30, false, &dtors);
            CHECK(idx2 == 2);
            CHECK(ref2.value == 30);
            CHECK(vec.size() == 3);
            REQUIRE(vec.find(0) != nullptr);
            CHECK(vec.find(0)->value == 10);
            CHECK(vec.find(1) == nullptr);
            REQUIRE(vec.find(2) != nullptr);
            CHECK(vec.find(2)->value == 30);
        }
        CHECK(dtors.load() == 2);
    }

    // 2. ConcurrentIndexedVector rolls state back to empty on throw so retry
    // succeeds.
    {
        std::atomic<int> dtors{0};
        {
            ConcurrentIndexedVector<ThrowProbe, 4, 4> idxVec;
            CHECK_THROWS_AS(idxVec.emplace(1, 99, true, &dtors), std::runtime_error);
            CHECK(idxVec.find(1) == nullptr);

            const auto& published = idxVec.emplace(1, 42, false, &dtors);
            CHECK(published.value == 42);
            REQUIRE(idxVec.find(1) != nullptr);
            CHECK(idxVec.find(1)->value == 42);
        }
        CHECK(dtors.load() == 1);
    }

    // 3. ContentCache::ensureLineOffsets isolates partial results on throw.
    {
        ContentCache cc(MemoryBuffer::createVirtual("line1\nline2\n"sv));
        auto throwingCompute = [](std::string_view, std::vector<size_t>& out) {
            out.push_back(999);
            throw std::runtime_error("compute failed");
        };
        CHECK_THROWS_AS(cc.ensureLineOffsets(throwingCompute), std::runtime_error);
        CHECK(cc.getLineOffsetsMemoryUsage() == 0);

        auto validCompute = [](std::string_view buf, std::vector<size_t>& out) {
            out.push_back(0);
            for (size_t i = 0; i < buf.size(); ++i) {
                if (buf[i] == '\n')
                    out.push_back(i + 1);
            }
        };
        const auto& offsets = cc.ensureLineOffsets(validCompute);
        REQUIRE(offsets.size() == 3);
        CHECK(offsets[0] == 0);
        CHECK(offsets[1] == 6);
        CHECK(offsets[2] == 12);
        CHECK(cc.getLineOffsetsMemoryUsage() >= offsets.size() * sizeof(size_t));
    }
}

#    if defined(SLANG_USE_THREADS)
TEST_CASE("ConcurrentIndexedVector - contender progresses when winner ctor throws") {
    struct ContendProbe {
        int value = 0;
        std::atomic<int>* dtors = nullptr;

        ContendProbe(int v, bool shouldThrow, std::atomic<int>* dtorCounter,
                     std::atomic<bool>* entered, std::atomic<bool>* releaseThrow) :
            value(v), dtors(dtorCounter) {
            if (shouldThrow) {
                entered->store(true, std::memory_order_release);
                while (!releaseThrow->load(std::memory_order_acquire)) {
                    std::this_thread::yield();
                }
                throw std::runtime_error("winner aborted");
            }
        }
        ~ContendProbe() {
            if (dtors) {
                dtors->fetch_add(1, std::memory_order_relaxed);
            }
        }
    };

    std::atomic<int> dtors{0};
    {
        ConcurrentIndexedVector<ContendProbe, 16, 16> vec;
        std::atomic<bool> entered{false};
        std::atomic<bool> releaseThrow{false};
        std::atomic<bool> winnerThrew{false};
        std::atomic<int> contenderValue{0};

        std::thread winner([&]() {
            try {
                (void)vec.emplace(5, 111, true, &dtors, &entered, &releaseThrow);
            }
            catch (const std::runtime_error&) {
                winnerThrew.store(true, std::memory_order_release);
            }
        });

        while (!entered.load(std::memory_order_acquire)) {
            std::this_thread::yield();
        }

        std::thread contender([&]() {
            const auto& val = vec.emplace(5, 222, false, &dtors, &entered, &releaseThrow);
            contenderValue.store(val.value, std::memory_order_release);
        });

        std::this_thread::sleep_for(std::chrono::milliseconds(5));
        releaseThrow.store(true, std::memory_order_release);

        winner.join();
        contender.join();

        CHECK(winnerThrew.load());
        CHECK(contenderValue.load() == 222);
        REQUIRE(vec.find(5) != nullptr);
        CHECK(vec.find(5)->value == 222);
    }
    CHECK(dtors.load() == 1);
}
#    endif
#endif

#if defined(_WIN32) || defined(__APPLE__)
TEST_CASE("DirectoryEntry - case-insensitive ASCII contains on macOS/Windows") {
    ScopedTempDir tempDir("slang_de_case_test");
    auto target = tempDir.path / "MixedCase.svh";
    {
        std::ofstream out(target);
        REQUIRE(out.is_open());
        out << "`define MIXED 1\n";
    }

    FileManager fm;
    auto dirRef = fm.getDirectoryRef(getU8Str(tempDir.path));
    REQUIRE(dirRef.has_value());
    REQUIRE(!fm.populateDirectory(*dirRef));

    CHECK((*dirRef)->contains("MixedCase.svh"));
    CHECK((*dirRef)->contains("mixedcase.svh"));
    CHECK((*dirRef)->contains("MIXEDCASE.SVH"));
}
#endif

#if defined(_WIN32)
TEST_CASE("FileManager - Windows lowercase drive symlink and root-relative baseCwd") {
    ScopedTempDir tempDir("slang_fm_win_canon_test");
    auto canonTemp = fs::weakly_canonical(tempDir.path);
    auto subDir = canonTemp / "sub";
    std::error_code ec;
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    auto target = subDir / "real.sv";
    {
        std::ofstream out(target);
        REQUIRE(out.is_open());
        out << "module real_mod; endmodule\n";
    }
    auto link = subDir / "link.sv";
    fs::create_symlink(target, link, ec);
    if (!ec) {
        std::string lowerLink = getU8Str(link);
        if (lowerLink.size() >= 2 && lowerLink[1] == ':' && lowerLink[0] >= 'A' &&
            lowerLink[0] <= 'Z') {
            lowerLink[0] = static_cast<char>(lowerLink[0] - 'A' + 'a');
        }
        FileManager fm;
        auto linkRef = fm.getFileRef(lowerLink);
        REQUIRE(linkRef.has_value());
        CHECK(fm.getCanonicalName(*linkRef) == getU8Str(fs::weakly_canonical(target)));
    }

    // Root-relative path without drive letter (\...) anchors against baseCwd.
    std::string targetStr = getU8Str(target);
    if (targetStr.size() >= 3 && targetStr[1] == ':') {
        auto origCwd = fs::current_path(ec);
        REQUIRE(!ec);
        fs::current_path(canonTemp, ec);
        REQUIRE(!ec);
        ScopeGuard restoreCwd([&]() {
            std::error_code restoreEc;
            fs::current_path(origCwd, restoreEc);
        });

        FileManager fm;
        std::string rootRel = targetStr.substr(2);
        auto relRef = fm.getFileRef(rootRel);
        REQUIRE(relRef.has_value());
        auto subRelRef = fm.getFileRef("sub\\real.sv");
        REQUIRE(subRelRef.has_value());

        // Move process CWD away after opening to prove baseCwd anchoring holds.
        fs::current_path(subDir, ec);
        REQUIRE(!ec);
        CHECK(fm.getCanonicalName(*relRef) == getU8Str(fs::weakly_canonical(target)));
        CHECK(fm.getCanonicalName(*subRelRef) == getU8Str(fs::weakly_canonical(target)));
    }
}
#endif
