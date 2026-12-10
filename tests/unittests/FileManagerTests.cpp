// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <memory>
#include <string>
#include <string_view>
#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif
#include <type_traits>
#include <vector>

#if !defined(_WIN32) && !defined(__wasi__)
#    include <fcntl.h>
#    include <sys/stat.h>
#    include <unistd.h>
#endif

#include "text/FileManager.h"

#include "slang/text/DirectoryEntry.h"
#include "slang/text/FileEntry.h"
#include "slang/text/MemoryBuffer.h"
#include "slang/text/Path.h"
#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/String.h"

TEST_CASE("DirectoryEntry - metadata and comparator") {
    static_assert(sizeof(DirectoryEntryRef) == sizeof(void*));
    static_assert(std::is_trivially_copyable_v<DirectoryEntryRef>);
    static_assert(sizeof(FileEntryRef) ==
                  sizeof(const FileEntry*) + sizeof(std::string_view) + sizeof(DirectoryEntryRef));
    static_assert(std::is_trivially_copyable_v<FileEntryRef>);

    DirectoryEntryRef nullRef;
    CHECK(!nullRef);
    CHECK(nullRef.getDirectoryEntry() == nullptr);

    UniqueID dirUid{11, 22};
    auto dirModTime = std::filesystem::file_time_type(std::chrono::seconds(654321));
    DirectoryEntry dirA(dirUid, dirModTime);
    CHECK(dirA.getUniqueID() == dirUid);
    CHECK(bool(dirA.getModificationTime() == dirModTime));
    CHECK(!dirA.isIndexAvailable());

    DirectoryEntryRef::MapEntry mapEntryA{"/workspace/inc", &dirA};
    DirectoryEntryRef::MapEntry mapEntryAlias{"/workspace/inc_link", &dirA};
    DirectoryEntryRef refA(&mapEntryA);
    DirectoryEntryRef refAlias(&mapEntryAlias);
    CHECK(static_cast<bool>(refA));
    CHECK(refA.getDirectoryEntry() == &dirA);
    CHECK(refAlias.getDirectoryEntry() == &dirA);
    CHECK(refA.getPath() == "/workspace/inc");
    CHECK(refAlias.getPath() == "/workspace/inc_link");
    CHECK(refA->getUniqueID() == dirUid);
    CHECK(bool(refA->getModificationTime() == dirModTime));
    CHECK(!refA->isIndexAvailable());

    std::vector<std::string_view> names = {"Gamma.svh", "Alpha.svh", "beta.svh", "ab",
                                           "a",         "_a.svh",    "A.svh"};
    std::ranges::sort(names, slang::detail::PathEntryLess{});
    CHECK(std::ranges::binary_search(names, "Alpha.svh", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "beta.svh", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "Gamma.svh", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "a", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "ab", slang::detail::PathEntryLess{}));
    CHECK(std::ranges::binary_search(names, "_a.svh", slang::detail::PathEntryLess{}));
    CHECK(!std::ranges::binary_search(names, "missing.svh", slang::detail::PathEntryLess{}));

    slang::detail::PathEntryLess less;
    CHECK(less("a", "ab"));
    CHECK(!less("ab", "a"));
    CHECK(!less("a", "a"));
    // High-bit unsigned byte ordering: 0x7F < 0x80.
    CHECK(less("\x7F", "\x80"));
    CHECK(!less("\x80", "\x7F"));
    // Punctuation around ASCII letter boundaries: '@' (0x40), '[' (0x5B), '_' (0x5F),
    // '`' (0x60), '{' (0x7B).
    CHECK(less("@", "["));
    CHECK(less("[", "`"));
    CHECK(less("`", "{"));
#if defined(_WIN32) || defined(__APPLE__)
    CHECK(less("_a.svh", "A.svh"));
    CHECK(less("@", "A"));
    CHECK(less("[", "a"));
    CHECK(less("`", "A"));
    CHECK(less("Z", "{"));
    CHECK(!less("Alpha.svh", "alpha.svh"));
    CHECK(!less("alpha.svh", "Alpha.svh"));
    CHECK(std::ranges::binary_search(names, "alpha.svh", less));
    CHECK(std::ranges::binary_search(names, "BETA.SVH", less));
    CHECK(std::ranges::binary_search(names, "gamma.SVH", less));
    CHECK(DirectoryEntry::canFilterName("header.svh"));
    CHECK(DirectoryEntry::canFilterName(".hidden.svh"));
    CHECK(DirectoryEntry::canFilterName("\x7F"));
    CHECK(!DirectoryEntry::canFilterName("\x80"));
    CHECK(!DirectoryEntry::canFilterName("caf\xC3\xA9.svh"));
#else
    CHECK(less("A.svh", "_a.svh"));
    CHECK(less("@", "A"));
    CHECK(less("Z", "["));
    CHECK(less("`", "a"));
    CHECK(less("z", "{"));
    CHECK(less("Alpha.svh", "alpha.svh"));
    CHECK(!less("alpha.svh", "Alpha.svh"));
    CHECK(!std::ranges::binary_search(names, "alpha.svh", less));
    CHECK(!std::ranges::binary_search(names, "BETA.SVH", less));
    CHECK(DirectoryEntry::canFilterName("header.svh"));
    CHECK(DirectoryEntry::canFilterName(".hidden.svh"));
    CHECK(DirectoryEntry::canFilterName("\x7F"));
    CHECK(DirectoryEntry::canFilterName("\x80"));
    CHECK(DirectoryEntry::canFilterName("caf\xC3\xA9.svh"));
#endif
    CHECK(!DirectoryEntry::canFilterName(""));
    CHECK(!DirectoryEntry::canFilterName("."));
    CHECK(!DirectoryEntry::canFilterName(".."));
    CHECK(!DirectoryEntry::canFilterName("/"));
    CHECK(!DirectoryEntry::canFilterName("a/b"));
    CHECK(!DirectoryEntry::canFilterName(std::string_view("a\0b", 3)));
#if defined(_WIN32)
    CHECK(!DirectoryEntry::canFilterName("\\"));
    CHECK(!DirectoryEntry::canFilterName("\\\\"));
    CHECK(!DirectoryEntry::canFilterName("a\\b"));
    CHECK(!DirectoryEntry::canFilterName("C:"));
    CHECK(!DirectoryEntry::canFilterName("C:\\"));
    CHECK(!DirectoryEntry::canFilterName("file.sv:stream"));
    CHECK(!DirectoryEntry::canFilterName("header.svh."));
    CHECK(!DirectoryEntry::canFilterName("header.svh "));
    CHECK(!DirectoryEntry::canFilterName("HEADER~1.SVH"));
#else
    CHECK(DirectoryEntry::canFilterName("header.svh."));
    CHECK(DirectoryEntry::canFilterName("header.svh "));
    CHECK(DirectoryEntry::canFilterName("HEADER~1.SVH"));
    CHECK(DirectoryEntry::canFilterName("a\\b"));
    CHECK(DirectoryEntry::canFilterName("foo:bar"));
#endif
}

TEST_CASE("FileEntry and FileEntryRef - metadata and handle accessors") {
    FileEntryRef nullRef;
    CHECK(!nullRef);
    CHECK(nullRef.getFileEntry() == nullptr);

    DirectoryEntry dir;
    DirectoryEntryRef::MapEntry dirAlias{"/src", &dir};
    UniqueID uidA{7, 42};
    auto modTime = std::filesystem::file_time_type(std::chrono::seconds(123456));
    constexpr uint64_t LargeFileSize = (uint64_t(1) << 33) + 7;
    FileEntry entryA(uidA, modTime, LargeFileSize);
    CHECK(entryA.getUniqueID() == uidA);
    CHECK(bool(entryA.getModificationTime() == modTime));
    CHECK(entryA.getContentCache() == nullptr);
    CHECK(entryA.getSize() == LargeFileSize);

    FileEntryRef refA(&entryA, "src/a.sv", DirectoryEntryRef(&dirAlias));
    FileEntryRef refAlias(&entryA, "src/link_a.sv", DirectoryEntryRef(&dirAlias));
    FileEntryRef refNoDir(&entryA, "bare.sv");
    CHECK(static_cast<bool>(refA));
    CHECK(refA.getPath() == "src/a.sv");
    CHECK(refAlias.getPath() == "src/link_a.sv");
    CHECK(refA.getFileEntry() == &entryA);
    CHECK(refA->getUniqueID() == uidA);
    CHECK(bool(refA->getModificationTime() == modTime));
    CHECK(refA->getContentCache() == nullptr);
    CHECK(refAlias.getFileEntry() == &entryA);
    CHECK(refA.getDirectory().getDirectoryEntry() == &dir);
    CHECK(!refNoDir.getDirectory());
    CHECK(refNoDir.getPath() == "bare.sv");
    CHECK(refA.getSize() == LargeFileSize);
    CHECK(!refA.isOpen());
    CHECK(!refA.isVirtualFile());
}

TEST_CASE("FileManager - path interning and memory accounting") {
    FileManager fm;

    PathID id1 = fm.internPath("foo/bar");
    REQUIRE(id1);
    CHECK(id1.getId() != 0);
    CHECK(fm.getInternedPath(id1) == "foo/bar");

    PathID id2 = fm.internPath("foo/bar");
    REQUIRE(id2);
    CHECK(id1 == id2);

    PathID find1 = fm.lookupPathID("foo/bar");
    REQUIRE(find1);
    CHECK(find1 == id1);

    PathID find2 = fm.lookupPathID("nonsense");
    CHECK(!find2);

    std::string transient = "baz/qux.sv";
    std::string_view interned1 = fm.getInternedPath(transient);
    REQUIRE(interned1 == "baz/qux.sv");
    CHECK(interned1.data() != transient.data());
    CHECK(interned1.data()[interned1.size()] == '\0');
    std::string_view interned2 = fm.getInternedPath("baz/qux.sv");
    CHECK(interned1.data() == interned2.data());
    PathID find3 = fm.lookupPathID("baz/qux.sv");
    REQUIRE(find3);
    CHECK(fm.getInternedPath(find3).data() == interned1.data());

    CHECK(fm.getPathInternerMemoryUsage() > 0);
}

TEST_CASE("FileManager - sharded insertion and lookup") {
    TempDir tempDir("slang_fm_sharded_test");

    FileManager fm(16);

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
        CHECK(res->getBufferView().data() != nullptr);
        refs.push_back(*res);
    }

    // Lookup same paths again, should return identical FileEntryRef pointers from
    // cache
    for (size_t i = 0; i < filePaths.size(); ++i) {
        auto res2 = fm.getFileRef(filePaths[i]);
        REQUIRE(res2.has_value());
        CHECK(res2->getFileEntry() == refs[i].getFileEntry());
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
        CHECK(linkRes->getFileEntry() ==
              refs[0].getFileEntry()); // Identical canonical FileEntry pointer
    }
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("FileManager - Single-flight read coalescing") {
    std::string filePath = getU8Str(fs::path(findTestDir()) / "library" / "pkg.sv");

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
    CHECK(expectedRef.getBufferView().data() != nullptr);

    for (int i = 1; i < NumThreads; ++i) {
        REQUIRE(results[i].has_value());
        CHECK(results[i]->getFileEntry() == expectedRef.getFileEntry());
    }

    CHECK(fm.getMemoryUsage() > 0);
}
#endif

TEST_CASE("FileManager - null termination and page eviction") {
    TempDir tempDir("slang_fm_nullbytes_test");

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
    const char* buf1 = res1->getBufferView().data();
    REQUIRE(buf1 != nullptr);
    CHECK(res1->getBufferView() == content);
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
        outLarge.write(largeContent.data(), static_cast<std::streamsize>(largeContent.size()));
    }

    auto resLarge = fm.getFileRef(getU8Str(pLarge));
    REQUIRE(resLarge.has_value());
    const char* bufLarge = resLarge->getBufferView().data();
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
        outPage.write(pageContent.data(), static_cast<std::streamsize>(pageContent.size()));
    }

    auto resPage = fm.getFileRef(getU8Str(pPage));
    REQUIRE(resPage.has_value());
    const char* bufPage = resPage->getBufferView().data();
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
    const char* buf2 = res2->getBufferView().data();
    REQUIRE(buf2 != nullptr);
    CHECK(buf2[0] == '\0');

    // 5. Virtual file (including trailing null stripping)
    std::string virtContent = "module virt_evict; endmodule\n";
    std::string virtWithNull = virtContent;
    virtWithNull.push_back('\0');
    auto virtRes = fm.createVirtualFile("virt_evict.sv", virtWithNull);
    REQUIRE(virtRes.has_value());
    CHECK(virtRes->isOpen());
    CHECK(virtRes->isVirtualFile());
    CHECK(virtRes->getSize() == virtContent.size());
    CHECK(virtRes->getBufferView() == virtContent);
    const char* bufVirt = virtRes->getBufferView().data();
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

TEST_CASE("FileManager - virtual file, directory cache, and path ID API checks") {
    FileManager fm;
    std::string content = "module clang_compat; endmodule\n";

    auto virtRef = fm.createVirtualFile("clang_virt.sv", content);
    REQUIRE(virtRef.has_value());
    CHECK(virtRef->isOpen());
    CHECK(virtRef->isVirtualFile());
    CHECK(virtRef->getSize() == content.size());
    CHECK(fm.getCanonicalPath(*virtRef) == "clang_virt.sv");

    auto virtSvRef = fm.createVirtualFile("clang_virt_sv.sv", content);
    REQUIRE(virtSvRef.has_value());
    CHECK(virtSvRef->isOpen());
    CHECK(virtSvRef->isVirtualFile());
    auto virtSvView = virtSvRef->getBufferView();
    CHECK(virtSvView == content);
    REQUIRE(virtSvView.data() != nullptr);
    CHECK(virtSvView.data()[virtSvView.size()] == '\0');

    PathID pathId = fm.lookupPathID("clang_virt.sv");
    REQUIRE(pathId);
    CHECK(pathId != PathID());
    PathID nonExistentPathId = fm.lookupPathID("non_existent.sv");
    CHECK(!nonExistentPathId);

    auto dirRef = fm.getDirectoryRef(".");
    REQUIRE(dirRef.has_value());
    auto dirRef2 = fm.getDirectoryRef(".");
    REQUIRE(dirRef2.has_value());
    CHECK(dirRef->getDirectoryEntry() == dirRef2->getDirectoryEntry());

    // Virtual file canonical path must not resolve against same-named disk files.
    std::string uncanonVirtPath = getU8Str(fs::path(findTestDir()) / "nested" / ".." / "test.sv");
    auto shadowRef = fm.createVirtualFile(uncanonVirtPath, "module virt_shadow; endmodule\n"sv);
    REQUIRE(shadowRef.has_value());
    CHECK(fm.getCanonicalPath(*shadowRef) == uncanonVirtPath);
}

TEST_CASE("FileManager - Seen file stores fileSize before loading buffer") {
    fs::path p = fs::path(findTestDir()) / "library" / "pkg.sv";
    std::error_code ec;
    auto expectedSize = fs::file_size(p, ec);
    REQUIRE(!ec);
    REQUIRE(expectedSize > 0);

    FileManager fm;
    std::string pathStr = getU8Str(p);

    // 1. Stat/see file without loading buffer (loadBuffer = false)
    auto refRes = fm.getFileRef(pathStr, /* loadBuffer */ false);
    REQUIRE(refRes.has_value());
    FileEntryRef ref = *refRes;

    // Verify buffer is NOT yet loaded
    CHECK(!ref.isOpen());

    // Verify fileSize is already populated from initial stat
    CHECK(ref.getSize() == expectedSize);

    // 2. Later load buffer on the previously seen entry via getFileRef(..., true)
    auto loadedRes = fm.getFileRef(pathStr, /* loadBuffer */ true);
    REQUIRE(loadedRes.has_value());
    CHECK(loadedRes->getFileEntry() == ref.getFileEntry());
    CHECK(ref.isOpen());
    CHECK(ref.getSize() == expectedSize);
    CHECK(ref.getBufferView().size() == expectedSize);
    CHECK(ref.getBufferView().starts_with("package pkg;"));
}

TEST_CASE("FileManager - Directory pre-population and containment checks") {
    fs::path baseDir = fs::path(findTestDir()) / "basepath";

    FileManager fm;
    auto dirRefRes = fm.getDirectoryRef(getU8Str(baseDir));
    REQUIRE(dirRefRes.has_value());
    DirectoryEntryRef dirRef = *dirRefRes;

    CHECK(fm.populateDirectory(dirRef));
    CHECK(dirRef->isIndexAvailable());

    CHECK(dirRef->contains("top.sv"));
    CHECK(dirRef->contains("files.f"));
    CHECK(dirRef->contains("inc"));
    CHECK(!dirRef->contains("nonexistent_entry.svh"));
#if defined(_WIN32) || defined(__APPLE__)
    CHECK(dirRef->contains("TOP.SV"));
    CHECK(dirRef->contains("Files.F"));
    CHECK(dirRef->contains("Inc"));
#else
    CHECK(!dirRef->contains("TOP.SV"));
    CHECK(!dirRef->contains("Files.F"));
    CHECK(!dirRef->contains("Inc"));
#endif
}

TEST_CASE("FileManager - Directory cache hits and negative lookup caching") {
    TempDir tempDir("slang_fm_dir_cache_test");
    std::error_code ec;
    auto cachedSubdir = tempDir.path / "cached_subdir";
    fs::create_directories(cachedSubdir, ec);
    REQUIRE(!ec);
    auto regularFile = tempDir.path / "not_a_dir.sv";
    std::ofstream(regularFile) << "module m; endmodule\n";

    FileManager fm;

    // Missing directory lookups return no_such_file_or_directory and are cached.
    auto missingPath = getU8Str(tempDir.path / "does_not_exist");
    auto missing1 = fm.getDirectoryRef(missingPath);
    CHECK(!missing1.has_value());
    CHECK(missing1.error() == std::errc::no_such_file_or_directory);
    auto missing2 = fm.getDirectoryRef(missingPath);
    CHECK(!missing2.has_value());
    CHECK(missing1.error() == missing2.error());

    // Existing non-directory paths return not_a_directory.
    auto fileAsDir = fm.getDirectoryRef(getU8Str(regularFile));
    CHECK(!fileAsDir.has_value());
    CHECK(fileAsDir.error() == std::errc::not_a_directory);

    // Existing directory lookups remain served from cache even if deleted on
    // disk.
    std::string subdirPath = getU8Str(cachedSubdir);
    auto d1 = fm.getDirectoryRef(subdirPath);
    REQUIRE(d1.has_value());
    fs::remove_all(tempDir.path, ec);
    auto d2 = fm.getDirectoryRef(subdirPath);
    REQUIRE(d2.has_value());
    CHECK(d1->getDirectoryEntry() == d2->getDirectoryEntry());
}

TEST_CASE("FileManager - getFileRef rejects directory on all platforms") {
    FileManager fm;
    auto dirRes = fm.getFileRef(getU8Str(fs::path(findTestDir()) / "library"));
    CHECK(!dirRes.has_value());
    CHECK(dirRes.error() == std::errc::is_a_directory);
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("FileManager - stdin, FIFO, directories, and permissions") {
    TempDir tempDir("slang_fm_posix_edge_test");

    // 1. Stdin ("-") reading via redirected pipe on STDIN_FILENO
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
        auto stdinView = stdinRes->getBufferView();
        CHECK(stdinView == stdinText);
        REQUIRE(stdinView.data() != nullptr);
        CHECK(stdinView.data()[stdinView.size()] == '\0');
    }

#    if defined(SLANG_USE_THREADS)
    // 2. Named FIFO (mkfifo) non-regular streaming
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
        auto fifoView = fifoRes->getBufferView();
        CHECK(fifoView == fifoPayload);
        REQUIRE(fifoView.data() != nullptr);
        CHECK(fifoView.data()[fifoView.size()] == '\0');
    }
#    endif

    // 3. Execute-only (0111) directory and unreadable (0000) file (non-root only)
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
        CHECK(!fm.populateDirectory(*dirRef));
        CHECK(!(*dirRef)->isIndexAvailable());

        // Retrying populateDirectory preserves failure without throwing or marking
        // empty index available, and files inside the 0111 dir remain readable.
        CHECK(!fm.populateDirectory(*dirRef));
        CHECK(!(*dirRef)->isIndexAvailable());
        auto innerRes = fm.getFileRef(getU8Str(innerFile));
        REQUIRE(innerRes.has_value());
        CHECK(innerRes->getBufferView() == "`define INNER_OK 1\n");

        auto unread1 = fm.getFileRef(unreadableStr, /* loadBuffer */ true);
        CHECK(!unread1.has_value());
        CHECK(unread1.error() == std::errc::permission_denied);
        CHECK(fm.isCached(unreadableStr));
        // Metadata-only lookup still succeeds because stat succeeded and ref was published.
        auto unreadMeta = fm.getFileRef(unreadableStr, /* loadBuffer */ false);
        REQUIRE(unreadMeta.has_value());
        CHECK(!unreadMeta->isOpen());
        auto unread2 = fm.getFileRef(unreadableStr, /* loadBuffer */ true);
        CHECK(!unread2.has_value());
        CHECK(unread2.error() == std::errc::permission_denied);
    }
}
#endif

#if defined(SLANG_USE_THREADS)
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
    std::string sharedPath = getU8Str(fs::path(findTestDir()) / "nested" / "macro.svh");

    // Create and destroy two FileManagers at the same aligned storage address to
    // verify TLS path cache entries are isolated by instanceId rather than
    // address.
    alignas(FileManager) unsigned char storage[sizeof(FileManager)];
    PathID firstId;
    {
        auto* fm1 = new (storage) FileManager();
        ScopeGuard destroyFm1([&]() { fm1->~FileManager(); });
        PathID idRes = fm1->internPath(sharedPath);
        REQUIRE(idRes);
        firstId = idRes;
        CHECK(fm1->getFileRef(sharedPath).has_value());
    }
    {
        auto* fm2 = new (storage) FileManager();
        ScopeGuard destroyFm2([&]() { fm2->~FileManager(); });
        CHECK(!fm2->lookupPathID(sharedPath));
        PathID idRes2 = fm2->internPath("other_only_in_fm2.svh");
        REQUIRE(idRes2);
        CHECK(idRes2 == firstId);
    }

    // Cross-thread TLS isolation: worker populates TLS on fm1; main destroys
    // fm1 and constructs fm2 at the same address before the worker queries fm2.
    {
        alignas(FileManager) unsigned char crossStorage[sizeof(FileManager)];
        FileManager* liveFm = new (crossStorage) FileManager();
        ScopeGuard destroyLiveFm([&]() {
            if (liveFm)
                liveFm->~FileManager();
        });
        auto* fm2Ptr = static_cast<FileManager*>(nullptr);
        std::atomic<int> workerReady{0};
        std::atomic<int> fm2Ready{0};
        bool crossThreadOk = false;

        std::thread crossWorker([&]() {
            PathID id1 = liveFm->internPath(sharedPath);
            auto ref1 = liveFm->getFileRef(sharedPath);
            workerReady.store(1, std::memory_order_release);
            while (fm2Ready.load(std::memory_order_acquire) == 0) {
                std::this_thread::yield();
            }
            bool miss = !fm2Ptr->lookupPathID(sharedPath);
            PathID id2 = fm2Ptr->internPath("worker_only_in_fm2.svh");
            crossThreadOk = id1 && ref1.has_value() && miss && id2 &&
                            fm2Ptr->getInternedPath(id2) == "worker_only_in_fm2.svh";
        });

        while (workerReady.load(std::memory_order_acquire) == 0) {
            std::this_thread::yield();
        }
        liveFm->~FileManager();
        liveFm = nullptr;
        liveFm = new (crossStorage) FileManager();
        fm2Ptr = liveFm;
        fm2Ready.store(1, std::memory_order_release);
        crossWorker.join();

        REQUIRE(crossThreadOk);
    }

    // Two concurrently live FileManagers interleaved on the same thread + >64 path TLS evictions.
    {
        FileManager fmA;
        FileManager fmB;
        std::vector<std::pair<std::string, PathID>> idsA;
        std::vector<std::pair<std::string, PathID>> idsB;
        for (int i = 0; i < 128; ++i) {
            std::string pA = "/tls_evict_a/file_" + std::to_string(i) + ".svh";
            std::string pB = "/tls_evict_b/file_" + std::to_string(i) + ".svh";
            PathID idA = fmA.internPath(pA);
            PathID idB = fmB.internPath(pB);
            REQUIRE(idA);
            REQUIRE(idB);
            CHECK(!fmA.lookupPathID(pB));
            CHECK(!fmB.lookupPathID(pA));
            idsA.emplace_back(std::move(pA), idA);
            idsB.emplace_back(std::move(pB), idB);
        }
        for (size_t i = 0; i < idsA.size(); ++i) {
            CHECK(fmA.lookupPathID(idsA[i].first) == idsA[i].second);
            CHECK(fmA.getInternedPath(idsA[i].second) == idsA[i].first);
            CHECK(fmB.lookupPathID(idsB[i].first) == idsB[i].second);
            CHECK(fmB.getInternedPath(idsB[i].second) == idsB[i].first);
        }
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
                if (!ref.has_value() || !ref->isOpen())
                    ok = false;
            }
            PathID idRes = fm.lookupPathID(sharedPath);
            if (!idRes || fm.getInternedPath(idRes) != sharedPath) {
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

TEST_CASE("FileManager - lookupVirtualFile and virtual alias resolution") {
    FileManager fm;
    CHECK(!fm.hasVirtualFiles());

    // Bare virtual filename has no directory component.
    auto bare = fm.createVirtualFile("bare_only.svh", "`define BARE 1\n"sv);
    REQUIRE(bare.has_value());
    CHECK(fm.hasVirtualFiles());

    auto foundBare = fm.lookupVirtualFile("", "bare_only.svh");
    REQUIRE(foundBare.has_value());
    CHECK(foundBare->getFileEntry() == bare->getFileEntry());

    auto nested = fm.createVirtualFile("/vdir/hdr.svh", "`define VHDR 1\n"sv);
    REQUIRE(nested.has_value());
    CHECK(fm.hasVirtualFiles());

    auto foundNested = fm.lookupVirtualFile("/vdir", "hdr.svh");
    REQUIRE(foundNested.has_value());
    CHECK(foundNested->getFileEntry() == nested->getFileEntry());

    // Cache miss must neither touch disk nor intern the probe path.
    CHECK(!fm.lookupVirtualFile("/vdir", "missing.svh").has_value());
    CHECK(!fm.lookupPathID("/vdir/missing.svh"));

    // Absolute relPath overrides dir argument.
    auto foundAbsOverride = fm.lookupVirtualFile("/ignored_dir", "/vdir/hdr.svh");
    REQUIRE(foundAbsOverride.has_value());
    CHECK(foundAbsOverride->getFileEntry() == nested->getFileEntry());

    // Dot-relative virtual paths normalize on miss without interning probe keys.
    auto foundDotCurrent = fm.lookupVirtualFile("/vdir", "./hdr.svh");
    REQUIRE(foundDotCurrent.has_value());
    CHECK(foundDotCurrent->getFileEntry() == nested->getFileEntry());
    CHECK(!fm.lookupPathID("/vdir/./hdr.svh"));

    auto foundDotParent = fm.lookupVirtualFile("/vdir/sub", "../hdr.svh");
    REQUIRE(foundDotParent.has_value());
    CHECK(foundDotParent->getFileEntry() == nested->getFileEntry());
    CHECK(!fm.lookupPathID("/vdir/sub/../hdr.svh"));

    auto foundBareDot = fm.lookupVirtualFile("", "./bare_only.svh");
    REQUIRE(foundBareDot.has_value());
    CHECK(foundBareDot->getFileEntry() == bare->getFileEntry());

    // Dotfile names must neither intern probe keys on miss nor break lookups.
    CHECK(!fm.lookupVirtualFile("/vdir", ".hidden.svh").has_value());
    CHECK(!fm.lookupPathID("/vdir/.hidden.svh"));
    auto dotfile = fm.createVirtualFile("/vdir/.hidden.svh", "`define DH 1\n"sv);
    auto dotdotfile = fm.createVirtualFile("/vdir/..hidden.svh", "`define DDH 1\n"sv);
    REQUIRE(dotfile.has_value());
    REQUIRE(dotdotfile.has_value());
    CHECK(fm.lookupVirtualFile("/vdir", ".hidden.svh")->getFileEntry() == dotfile->getFileEntry());
    CHECK(fm.lookupVirtualFile("/vdir", "./.hidden.svh")->getFileEntry() ==
          dotfile->getFileEntry());
    CHECK(fm.lookupVirtualFile("/vdir/sub", "../.hidden.svh")->getFileEntry() ==
          dotfile->getFileEntry());
    CHECK(fm.lookupVirtualFile("/vdir", "..hidden.svh")->getFileEntry() ==
          dotdotfile->getFileEntry());
    CHECK(fm.lookupVirtualFile("/vdir/sub", "../..hidden.svh")->getFileEntry() ==
          dotdotfile->getFileEntry());

    // Unnormalized virtual registrations keep their caller spelling while
    // resolving normalized probes without interning probe keys.
    auto unnorm = fm.createVirtualFile("/unnorm/sub/../hdr.svh", "`define UNNORM_V 1\n"sv);
    REQUIRE(unnorm.has_value());
    CHECK(unnorm->getPath() == "/unnorm/sub/../hdr.svh");
    CHECK(fm.getCanonicalPath(*unnorm) == "/unnorm/sub/../hdr.svh");
    CHECK(fm.lookupVirtualFile("/unnorm", "hdr.svh")->getFileEntry() == unnorm->getFileEntry());
    CHECK(fm.lookupVirtualFile("/unnorm", "./hdr.svh")->getFileEntry() == unnorm->getFileEntry());
    CHECK(fm.lookupVirtualFile("/unnorm/other", "../hdr.svh")->getFileEntry() ==
          unnorm->getFileEntry());
    CHECK(!fm.lookupPathID("/unnorm/hdr.svh"));

    // Duplicate slashes in virtual registrations resolve collapsed lookups.
    auto dupSlash = fm.createVirtualFile("/dup//hdr.svh", "`define DUP_V 1\n"sv);
    REQUIRE(dupSlash.has_value());
    CHECK(fm.lookupVirtualFile("/dup", "hdr.svh")->getFileEntry() == dupSlash->getFileEntry());
    CHECK(!fm.lookupPathID("/dup/hdr.svh"));

    // Virtual paths whose normalized form retains leading `..` still resolve
    // when probed with the normalized spelling.
    auto relVirt = fm.createVirtualFile("./../rel_virt.svh", "`define REL_V 1\n"sv);
    REQUIRE(relVirt.has_value());
    CHECK(fm.lookupVirtualFile("", "../rel_virt.svh")->getFileEntry() == relVirt->getFileEntry());
    CHECK(fm.lookupVirtualFile("", "sub/../../rel_virt.svh")->getFileEntry() ==
          relVirt->getFileEntry());
    CHECK(!fm.lookupPathID("../rel_virt.svh"));

    // Exact virtual keys take precedence over normalized aliases.
    auto precAlias = fm.createVirtualFile("/prec/sub/../hdr.svh", "`define PREC_A 1\n"sv);
    auto precExact = fm.createVirtualFile("/prec/hdr.svh", "`define PREC_E 1\n"sv);
    REQUIRE(precAlias.has_value());
    REQUIRE(precExact.has_value());
    CHECK(fm.lookupVirtualFile("/prec", "hdr.svh")->getFileEntry() == precExact->getFileEntry());
    CHECK(fm.lookupVirtualFile("/prec", "./hdr.svh")->getFileEntry() == precExact->getFileEntry());

    // Colliding normalized virtual aliases use first-writer-wins while keeping both exact keys.
    auto dupNormA = fm.createVirtualFile("/dup_norm/a/../hdr.svh", "`define DUP_A 1\n"sv);
    auto dupNormB = fm.createVirtualFile("/dup_norm/b/../hdr.svh", "`define DUP_B 2\n"sv);
    REQUIRE(dupNormA.has_value());
    REQUIRE(dupNormB.has_value());
    CHECK(fm.lookupVirtualFile("/dup_norm", "hdr.svh")->getFileEntry() == dupNormA->getFileEntry());
    CHECK(fm.lookupVirtualFile("", "/dup_norm/a/../hdr.svh")->getFileEntry() ==
          dupNormA->getFileEntry());
    CHECK(fm.lookupVirtualFile("", "/dup_norm/b/../hdr.svh")->getFileEntry() ==
          dupNormB->getFileEntry());

    // Virtual file directoryRef populates for existing physical parents and stays null otherwise.
    CHECK(!bare->getDirectory());
    CHECK(!nested->getDirectory());
    {
        ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");

        FileManager localFm;
        auto absVirtPath = localFm.getWorkingDirectory() / "inc" / "abs_virt.svh";
        auto virtWithParent = localFm.createVirtualFile(getU8Str(absVirtPath), "`define AV 1\n"sv);
        REQUIRE(virtWithParent.has_value());
        REQUIRE(static_cast<bool>(virtWithParent->getDirectory()));
        CHECK(virtWithParent->getDirectory().getPath() ==
              getU8Str(localFm.getWorkingDirectory() / "inc"));

        // Relative directory probe matches virtual file registered under its absolute path.
        auto relProbe = localFm.lookupVirtualFile("inc", "abs_virt.svh");
        REQUIRE(relProbe.has_value());
        CHECK(relProbe->getFileEntry() == virtWithParent->getFileEntry());
    }

#if defined(_WIN32)
    auto winDriveRel = fm.createVirtualFile("C:hdr.svh", "`define WIN_DRIVE_REL 1\n"sv);
    REQUIRE(winDriveRel.has_value());
    auto foundDriveDot = fm.lookupVirtualFile("C:", "./hdr.svh");
    REQUIRE(foundDriveDot.has_value());
    CHECK(foundDriveDot->getFileEntry() == winDriveRel->getFileEntry());
    auto foundDriveParent = fm.lookupVirtualFile("C:", "sub/../hdr.svh");
    REQUIRE(foundDriveParent.has_value());
    CHECK(foundDriveParent->getFileEntry() == winDriveRel->getFileEntry());

    auto winBackslash = fm.createVirtualFile("C:\\vdir\\win_bs.svh", "`define WIN_BS 1\n"sv);
    REQUIRE(winBackslash.has_value());
    CHECK(winBackslash->getPath() == "C:\\vdir\\win_bs.svh");
    CHECK(fm.lookupVirtualFile("C:\\vdir", "win_bs.svh")->getFileEntry() ==
          winBackslash->getFileEntry());
    CHECK(fm.lookupVirtualFile("C:/vdir", "win_bs.svh")->getFileEntry() ==
          winBackslash->getFileEntry());
    CHECK(fm.lookupVirtualFile("C:\\vdir\\sub", "..\\win_bs.svh")->getFileEntry() ==
          winBackslash->getFileEntry());
#endif

    // Cached negative lookup error returns nullopt.
    fs::path baseDir = fs::path(findTestDir()) / "basepath";
    std::string missingPhysical = getU8Str(baseDir / "missing_cached_nonexistent.sv");
    CHECK(!fm.getFileRef(missingPhysical).has_value());
    CHECK(!fm.lookupVirtualFile(getU8Str(baseDir), "missing_cached_nonexistent.sv").has_value());

    // Physical files are never returned by lookupVirtualFile(), and a cached physical
    // file at dir/top.sv must not shadow a normalized virtual alias at dir/./top.sv.
    auto physPath = baseDir / "top.sv";
    auto physRef = fm.getFileRef(getU8Str(physPath));
    REQUIRE(physRef.has_value());
    CHECK(!fm.lookupVirtualFile(getU8Str(baseDir), "top.sv").has_value());
    CHECK(!fm.lookupVirtualFile(getU8Str(baseDir / "inc"), "../top.sv").has_value());

    std::string shadowVirtPath = getU8Str(baseDir / "." / "top.sv");
    auto shadowVirt = fm.createVirtualFile(shadowVirtPath, "module virt_phys; endmodule\n"sv);
    REQUIRE(shadowVirt.has_value());
    auto foundShadow = fm.lookupVirtualFile(getU8Str(baseDir), "top.sv");
    REQUIRE(foundShadow.has_value());
    CHECK(foundShadow->getFileEntry() == shadowVirt->getFileEntry());
}

TEST_CASE("FileManager - getCanonicalPath leaves stdin verbatim and assigns CWD directory") {
    TempDir tempDir("slang_fm_stdin_canon_test");
    {
        std::ofstream out(tempDir.path / "-");
        REQUIRE(out.is_open());
        out << "module dash_file; endmodule\n";
    }

    ScopedCwd cwdGuard(tempDir.path);

    FileManager fm;
    auto stdinRef = fm.getFileRef("-", /* loadBuffer */ false);
    REQUIRE(stdinRef.has_value());
    CHECK(fm.getCanonicalPath(*stdinRef) == "-");
    auto cwdDir = fm.getWorkingDirectoryRef();
    REQUIRE(cwdDir.has_value());
    REQUIRE(static_cast<bool>(stdinRef->getDirectory()));
    CHECK(stdinRef->getDirectory().getDirectoryEntry() == cwdDir->getDirectoryEntry());
}

TEST_CASE("FileManager - createVirtualFile returns file_exists after cached error") {
    std::string missingPath = getU8Str(fs::path(findTestDir()) / "missing_first_nonexistent.sv");

    FileManager fm;
    auto first = fm.getFileRef(missingPath);
    CHECK(!first.has_value());
    CHECK(first.error() == std::errc::no_such_file_or_directory);

    auto virt = fm.createVirtualFile(missingPath, "module v; endmodule\n"sv);
    CHECK(!virt.has_value());
    CHECK(virt.error() == std::errc::file_exists);
}

TEST_CASE("FileManager - deferred load failure is cached across retries") {
    TempDir tempDir("slang_fm_deferred_err_test");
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

    auto buf1 = fm.getFileRef(targetStr, /* loadBuffer */ true);
    CHECK(!buf1.has_value());
    CHECK(buf1.error() == std::errc::no_such_file_or_directory);

    // Recreate the file on disk and verify permanent failure caching holds.
    {
        std::ofstream out(target);
        REQUIRE(out.is_open());
        out << "module eph_recreated; endmodule\n";
    }
    auto buf2 = fm.getFileRef(targetStr, /* loadBuffer */ true);
    CHECK(!buf2.has_value());
    CHECK(buf2.error() == buf1.error());
    CHECK(!ref.isOpen());
}

TEST_CASE("FileManager - evictAllPhysicalPages across mixed buffer types") {
    TempDir tempDir("slang_fm_mixed_evict_test");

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

    auto emptyView = emptyRef->getBufferView();
    CHECK(emptyView.empty());
    REQUIRE(emptyView.data() != nullptr);
    CHECK(emptyView.data()[0] == '\0');
    auto smallView = smallRef->getBufferView();
    CHECK(smallView == smallData);
    CHECK(smallView.data()[smallView.size()] == '\0');
    auto page4kView = page4kRef->getBufferView();
    CHECK(page4kView == page4kData);
    CHECK(page4kView.data()[page4kView.size()] == '\0');
    auto mmapView = mmapRef->getBufferView();
    CHECK(mmapView == mmapData);
    CHECK(mmapView.data()[mmapView.size()] == '\0');
    auto virtView = virtRef->getBufferView();
    CHECK(virtView == virtData);
    CHECK(virtView.data()[virtView.size()] == '\0');
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("FileManager - racing createVirtualFile and getFileRef serialize") {
    // 1. Race against a missing disk file
    {
        std::string target = getU8Str(fs::path(findTestDir()) / "race_missing_nonexistent.sv");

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
        std::string target = getU8Str(fs::path(findTestDir()) / "library" / "pkg.sv");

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
            CHECK(after->getBufferView().starts_with("package pkg;"));
        }
    }
}

TEST_CASE("FileManager - virtualFileFlags and normalized aliases visible before seenEntries "
          "publication") {
    constexpr int NumIters = 100;
    for (int iter = 0; iter < NumIters; ++iter) {
        FileManager fm;
        std::atomic<bool> stop{false};
        std::atomic<bool> sawInconsistent{false};

        // Probe seenEntries directly via isCached() without gating on hasVirtualFiles() so
        // reversing virtualFileFlags publication and cacheFileEntry() is caught immediately.
        std::thread reader([&]() {
            while (!stop.load(std::memory_order_acquire)) {
                if (fm.isCached("bare_sync.svh")) {
                    if (!fm.hasVirtualFiles() ||
                        !fm.lookupVirtualFile("", "bare_sync.svh").has_value()) {
                        sawInconsistent.store(true, std::memory_order_relaxed);
                    }
                    break;
                }
            }
        });
        ScopeGuard joinReader([&]() {
            stop.store(true, std::memory_order_release);
            if (reader.joinable())
                reader.join();
        });

        REQUIRE(fm.createVirtualFile("bare_sync.svh", "`define BARE_SYNC 1\n"sv).has_value());
        stop.store(true, std::memory_order_release);
        reader.join();
        CHECK(!sawInconsistent.load(std::memory_order_relaxed));
        CHECK(fm.hasVirtualFiles());
    }

    for (int iter = 0; iter < NumIters; ++iter) {
        FileManager fm;
        std::atomic<bool> stop{false};
        std::atomic<bool> sawMissingFlag{false};
        std::atomic<bool> sawMissingNormalized{false};

        std::thread reader([&]() {
            while (!stop.load(std::memory_order_acquire)) {
                if (fm.isCached("/vdir_sync_unnorm/sub/../hdr.svh")) {
                    if (!fm.hasVirtualFiles())
                        sawMissingFlag.store(true, std::memory_order_relaxed);
                    if (!fm.lookupVirtualFile("/vdir_sync_unnorm", "hdr.svh").has_value())
                        sawMissingNormalized.store(true, std::memory_order_relaxed);
                    break;
                }
            }
        });
        ScopeGuard joinReader([&]() {
            stop.store(true, std::memory_order_release);
            if (reader.joinable())
                reader.join();
        });

        REQUIRE(
            fm.createVirtualFile("/vdir_sync_unnorm/sub/../hdr.svh", "`define SYNC_UNNORM 1\n"sv)
                .has_value());
        stop.store(true, std::memory_order_release);
        reader.join();
        CHECK(!sawMissingFlag.load(std::memory_order_relaxed));
        CHECK(!sawMissingNormalized.load(std::memory_order_relaxed));
        CHECK(fm.hasVirtualFiles());
    }
}

#    if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("FileManager - concurrent inFlightUIDs coalescing across links") {
    TempDir tempDir("slang_fm_uid_coalesce_test");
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
    const char* expectedBuf = results[0]->getBufferView().data();
    REQUIRE(expectedEntry != nullptr);
    REQUIRE(expectedBuf != nullptr);

    for (size_t t = 0; t < numThreads; ++t) {
        REQUIRE(results[t].has_value());
        CHECK(results[t]->getFileEntry() == expectedEntry);
        CHECK(results[t]->getBufferView().data() == expectedBuf);
        CHECK(results[t]->getBufferView() == payload);
    }
}

TEST_CASE("FileManager - deferred FIFO buffer load via getFileRef") {
    TempDir tempDir("slang_fm_deferred_fifo_test");
    auto fifoPath = tempDir.path / "deferred.fifo";
    std::string fifoPathStr = getU8Str(fifoPath);
    REQUIRE(::mkfifo(fifoPathStr.c_str(), 0644) == 0);

    FileManager fm;
    // loadBuffer=false stats without opening/blocking on the FIFO.
    auto refRes = fm.getFileRef(fifoPathStr, /* loadBuffer */ false);
    REQUIRE(refRes.has_value());
    CHECK(!refRes->isOpen());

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

    auto loadedRes = fm.getFileRef(fifoPathStr, /* loadBuffer */ true);
    writer.join();
    REQUIRE(loadedRes.has_value());
    CHECK(loadedRes->getFileEntry() == refRes->getFileEntry());
    CHECK(refRes->isOpen());
    auto resView = refRes->getBufferView();
    CHECK(resView == fifoPayload);
    REQUIRE(resView.data() != nullptr);
    CHECK(resView.data()[resView.size()] == '\0');
}
#    endif
#endif

TEST_CASE("FileManager - getMemoryUsage accounting") {
    TempDir tempDir("slang_fm_accounting_test");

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

    const size_t expectedBufferBytes = (SmallLen + 1) + (Page4kLen + 1) + expectedLargeAlloc +
                                       (VirtLen + 1);
    CHECK(fm.getMemoryUsage() == expectedBufferBytes + fm.getPathInternerMemoryUsage());

    // Populating line offsets on a FileManager-owned ContentCache is reflected in getMemoryUsage().
    auto* smallCache = smallRef->getFileEntry()->getContentCache();
    REQUIRE(smallCache != nullptr);
    (void)smallCache->ensureLineOffsets(
        [](std::string_view, std::vector<size_t>& offsets) { offsets = {0, 10, 20, 30, 40, 50}; });
    const size_t lineOffsetBytes = smallCache->getLineOffsetsMemoryUsage();
    CHECK(lineOffsetBytes > 0);
    CHECK(fm.getMemoryUsage() ==
          expectedBufferBytes + lineOffsetBytes + fm.getPathInternerMemoryUsage());

#if !defined(_WIN32) && !defined(__wasi__)
    auto symlinkPath = tempDir.path / "small_alias.sv";
    std::error_code ec;
    fs::create_symlink(smallPath, symlinkPath, ec);
    REQUIRE(!ec);
    auto aliasRef = fm.getFileRef(getU8Str(symlinkPath), true);
    REQUIRE(aliasRef.has_value());
    CHECK(aliasRef->getFileEntry() == smallRef->getFileEntry());
    CHECK(fm.getMemoryUsage() ==
          expectedBufferBytes + lineOffsetBytes + fm.getPathInternerMemoryUsage());
#endif
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("FileManager - POSIX symlink canonicalization, failure recovery, and baseCwdError") {
    TempDir tempDir("slang_fm_posix_canon_test");
    std::error_code ec;

    // 1. POSIX symlink getCanonicalPath resolves to canonical target.
    auto realFile = tempDir.path / "real_target.sv";
    {
        std::ofstream out(realFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module real_target; endmodule\n";
    }
    auto symFile = tempDir.path / "sym_target.sv";
    fs::create_symlink(realFile, symFile, ec);
    REQUIRE(!ec);
    fs::path expectedCanon = fs::weakly_canonical(realFile, ec);
    REQUIRE(!ec);

    {
        FileManager fm;
        auto symRef = fm.getFileRef(getU8Str(symFile), /* loadBuffer */ true);
        REQUIRE(symRef.has_value());
        CHECK(fm.getCanonicalPath(*symRef) == getU8Str(expectedCanon));

        // Cyclic symlink returns an error from canonicalizePath().
        auto loopLink = tempDir.path / "loop_link.sv";
        fs::create_symlink("loop_link.sv", loopLink, ec);
        REQUIRE(!ec);
        CHECK(!fm.canonicalizePath(loopLink).has_value());
    }

    // 2. Transient EACCES canonicalization failure falls back to file.getPath() without caching
    //    the failure, then resolves cleanly once permissions are restored (non-root POSIX).
    if (::geteuid() != 0) {
        auto lockedDir = tempDir.path / "locked_parent";
        auto subDir = lockedDir / "sub";
        fs::create_directories(subDir, ec);
        REQUIRE(!ec);
        auto innerFile = subDir / "recovered.sv";
        {
            std::ofstream out(innerFile, std::ios::binary);
            REQUIRE(out.is_open());
            out << "module recovered; endmodule\n";
        }
        fs::path expectedInnerCanon = fs::weakly_canonical(innerFile, ec);
        REQUIRE(!ec);

        FileManager fm;
        auto innerRef = fm.getFileRef(getU8Str(innerFile), /* loadBuffer */ true);
        REQUIRE(innerRef.has_value());

        REQUIRE(::chmod(lockedDir.c_str(), 0000) == 0);
        ScopeGuard restorePerm([&]() { (void)::chmod(lockedDir.c_str(), 0700); });

        CHECK(!fm.canonicalizePath(innerFile).has_value());
        CHECK(fm.getCanonicalPath(*innerRef) == innerRef->getPath());

        REQUIRE(::chmod(lockedDir.c_str(), 0700) == 0);
        CHECK(fm.getCanonicalPath(*innerRef) == getU8Str(expectedInnerCanon));
    }

    // 3. baseCwdError propagation when current_path() fails at construction (deleted CWD).
    {
        auto ephemeralDir = tempDir.path / "ephemeral_cwd";
        fs::create_directories(ephemeralDir, ec);
        REQUIRE(!ec);

        auto origCwd = fs::current_path(ec);
        REQUIRE(!ec);
        fs::current_path(ephemeralDir, ec);
        REQUIRE(!ec);
        ScopeGuard restoreCwd([&]() {
            std::error_code restoreEc;
            fs::current_path(origCwd, restoreEc);
        });

        fs::remove(ephemeralDir, ec);
        std::error_code probeEc;
        (void)fs::current_path(probeEc);
        if (probeEc) {
            FileManager brokenFm;
            CHECK(brokenFm.getWorkingDirectory().empty());
            auto wdRef = brokenFm.getWorkingDirectoryRef();
            REQUIRE(!wdRef.has_value());
            CHECK(wdRef.error() == probeEc);
        }
    }
}
#endif

#if defined(__linux__)
TEST_CASE("FileManager - reads Linux /proc zero-size regular file") {
    std::error_code ec;
    if (!fs::exists("/proc/self/stat", ec))
        return;

    FileManager fm;
    auto ref = fm.getFileRef("/proc/self/stat", /* loadBuffer */ true);
    REQUIRE(ref.has_value());
    CHECK(!ref->isVirtualFile());
    auto procView = ref->getBufferView();
    CHECK(!procView.empty());
    REQUIRE(procView.data() != nullptr);
    CHECK(procView.data()[procView.size()] == '\0');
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

    auto refLoaded = fm.getFileRef("-", /* loadBuffer */ true);
    REQUIRE(refLoaded.has_value());
    CHECK(refLoaded->getFileEntry() == ref1->getFileEntry());
    CHECK(ref1->isOpen());
    auto view1 = ref1->getBufferView();
    CHECK(view1 == payload);
    REQUIRE(view1.data() != nullptr);
    CHECK(view1.data()[view1.size()] == '\0');

    auto ref2 = fm.getFileRef("-", /* loadBuffer */ true);
    REQUIRE(ref2.has_value());
    CHECK(ref2->getFileEntry() == ref1->getFileEntry());
    CHECK(ref2->getBufferView().data() == view1.data());
    CHECK(ref2->getBufferView() == payload);
}
#endif

TEST_CASE("FileManager - setFilesVolatile bypasses mmap and survives in-place "
          "truncation") {
    TempDir tempDir("slang_fm_volatile_test");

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
        const ContentCache* cache = defRef->getFileEntry()->getContentCache();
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
    const ContentCache* volCache = volRef->getFileEntry()->getContentCache();
    REQUIRE(volCache != nullptr);
    REQUIRE(volCache->buffer != nullptr);
    CHECK(!volCache->buffer->isMemoryMapped());
    auto volView = volRef->getBufferView();
    CHECK(volView == payload);
    REQUIRE(volView.data() != nullptr);
    CHECK(volView.data()[volView.size()] == '\0');

    // Truncate and overwrite on disk, then trigger page eviction; the heap
    // buffer must stay intact without SIGBUS or torn bytes.
    {
        std::ofstream out(filePath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out << "truncated";
        out.close();
    }
    fm.evictAllPhysicalPages();
    auto volAfter = volRef->getBufferView();
    CHECK(volAfter == payload);
    CHECK(volAfter.data()[volAfter.size()] == '\0');
}

TEST_CASE("FileManager - getCanonicalPath uses weakly_canonical and baseCwd anchor") {
    TempDir tempDir("slang_fm_canon_anchor_test");
    auto subDir = tempDir.path / "sub";
    std::error_code ec;
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    auto deletedTarget = subDir / "ephemeral.sv";
    {
        std::ofstream out(deletedTarget, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module ephemeral; endmodule\n";
    }
    auto keptSubFile = subDir / "kept_in_sub.svh";
    {
        std::ofstream out(keptSubFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "`define KEPT_IN_SUB 1\n";
    }
    auto bareFile = tempDir.path / "bare_anchored.sv";
    {
        std::ofstream out(bareFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module bare_anchored; endmodule\n";
    }

    auto otherDir = tempDir.path / "other_cwd";
    fs::create_directories(otherDir, ec);
    REQUIRE(!ec);

    fs::path expectedTargetCanon = fs::weakly_canonical(deletedTarget, ec);
    REQUIRE(!ec);

    // Anchor FileManager in tempDir.path, open relative path and a deleted file
    // before moving CWD elsewhere, then lazily query getCanonicalPath().
    ScopedCwd cwdGuard(tempDir.path);

    FileManager fm;
    auto relRef = fm.getFileRef("sub/ephemeral.sv");
    REQUIRE(relRef.has_value());

    auto virtRef = fm.createVirtualFile("virt/in_mem.sv", "module v; endmodule\n"sv);
    REQUIRE(virtRef.has_value());

    // Delete file from disk and move process CWD before first getCanonicalPath().
    fs::remove(deletedTarget, ec);
    REQUIRE(!ec);
    fs::current_path(otherDir, ec);
    REQUIRE(!ec);

    CHECK(fm.getCanonicalPath(*relRef) == getU8Str(expectedTargetCanon));
    CHECK(fm.getCanonicalPath(*virtRef) == "virt/in_mem.sv");

    // Bare relative physical files resolve against baseCwd even after process CWD changes,
    // and receive baseCwd's DirectoryEntryRef as their parent directory.
    auto bareRef = fm.getFileRef("bare_anchored.sv");
    REQUIRE(bareRef.has_value());
    CHECK(bareRef->getBufferView() == "module bare_anchored; endmodule\n");
    auto cwdDirRef = fm.getWorkingDirectoryRef();
    REQUIRE(cwdDirRef.has_value());
    CHECK(bareRef->getDirectory().getDirectoryEntry() == cwdDirRef->getDirectoryEntry());
    CHECK(fm.populateDirectory(*cwdDirRef));
    CHECK((*cwdDirRef)->contains("bare_anchored.sv"));

    // Relative getDirectoryRef() + populateDirectory() anchors against baseCwd after CWD
    // moves, and child filenames live in DirectoryEntry's own buffer without interning
    // unrelated basenames into FileManager's PathID table.
    auto relSubDirRef = fm.getDirectoryRef("sub");
    REQUIRE(relSubDirRef.has_value());
    CHECK(fm.populateDirectory(*relSubDirRef));
    CHECK((*relSubDirRef)->contains("kept_in_sub.svh"));
    CHECK(!fm.lookupPathID("kept_in_sub.svh"));
}

TEST_CASE("FileManager - hard links share FileEntry but retain distinct canonical paths") {
    TempDir tempDir("slang_fm_hardlink_canon_test");
    std::error_code ec;
    auto dirA = tempDir.path / "dir_a";
    auto dirB = tempDir.path / "dir_b";
    fs::create_directories(dirA, ec);
    REQUIRE(!ec);
    fs::create_directories(dirB, ec);
    REQUIRE(!ec);

    auto linkA = dirA / "file_a.sv";
    auto linkB = dirB / "file_b.sv";
    {
        std::ofstream out(linkA, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module hardlink_shared; endmodule\n";
    }
    fs::create_hard_link(linkA, linkB, ec);
    if (ec)
        return;

    const std::string expectedCanonA = getU8Str(fs::weakly_canonical(linkA, ec));
    REQUIRE(!ec);
    const std::string expectedCanonB = getU8Str(fs::weakly_canonical(linkB, ec));
    REQUIRE(!ec);
    REQUIRE(expectedCanonA != expectedCanonB);

    {
        FileManager fm;
        auto refA = fm.getFileRef(getU8Str(linkA));
        auto refB = fm.getFileRef(getU8Str(linkB));
        REQUIRE(refA.has_value());
        REQUIRE(refB.has_value());
        CHECK(refA->getFileEntry() == refB->getFileEntry());
        CHECK(fm.getCanonicalPath(*refA) == expectedCanonA);
        CHECK(fm.getCanonicalPath(*refB) == expectedCanonB);
        // Repeated lookups return the same cached interned view.
        CHECK(fm.getCanonicalPath(*refA).data() == fm.getCanonicalPath(*refA).data());
        CHECK(fm.getCanonicalPath(*refB).data() == fm.getCanonicalPath(*refB).data());
    }

#if defined(SLANG_USE_THREADS)
    // Concurrent getCanonicalPath() across two hard links sharing one FileEntry must
    // deterministically return each link's own canonical path regardless of race order.
    {
        FileManager fm(1);
        auto refA = fm.getFileRef(getU8Str(linkA));
        auto refB = fm.getFileRef(getU8Str(linkB));
        REQUIRE(refA.has_value());
        REQUIRE(refB.has_value());
        REQUIRE(refA->getFileEntry() == refB->getFileEntry());

        constexpr int NumThreads = 12;
        std::atomic<int> startBarrier{0};
        std::vector<std::string_view> results(NumThreads);
        std::vector<std::thread> threads;
        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                    std::this_thread::yield();

                results[static_cast<size_t>(t)] = fm.getCanonicalPath((t % 2 == 0) ? *refA : *refB);
            });
        }
        for (auto& th : threads)
            th.join();

        for (int t = 0; t < NumThreads; ++t) {
            CHECK(results[static_cast<size_t>(t)] ==
                  ((t % 2 == 0) ? expectedCanonA : expectedCanonB));
        }
    }
#endif
}

#if defined(_WIN32)
TEST_CASE("FileManager - Windows lowercase drive symlink and root-relative baseCwd") {
    TempDir tempDir("slang_fm_win_canon_test");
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
        CHECK(fm.getCanonicalPath(*linkRef) == getU8Str(fs::weakly_canonical(target)));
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
        std::string driveRel = targetStr.substr(0, 2) + "sub\\real.sv";
        CHECK(fm.anchorToCwd(fs::path(rootRel)) == fm.getWorkingDirectory() / fs::path(rootRel));
        CHECK(fm.anchorToCwd(fs::path(driveRel)) == fm.getWorkingDirectory() / fs::path(driveRel));

        auto relRef = fm.getFileRef(rootRel);
        REQUIRE(relRef.has_value());
        auto subRelRef = fm.getFileRef("sub\\real.sv");
        REQUIRE(subRelRef.has_value());
        auto driveRelRef = fm.getFileRef(driveRel);
        REQUIRE(driveRelRef.has_value());

        // Move process CWD away after opening to prove baseCwd anchoring holds.
        fs::current_path(subDir, ec);
        REQUIRE(!ec);
        CHECK(fm.getCanonicalPath(*relRef) == getU8Str(fs::weakly_canonical(target)));
        CHECK(fm.getCanonicalPath(*subRelRef) == getU8Str(fs::weakly_canonical(target)));
        CHECK(fm.getCanonicalPath(*driveRelRef) == getU8Str(fs::weakly_canonical(target)));
    }
}
#endif

TEST_CASE("FileManager - anchorToCwd, canonicalizePath, and baseCwd virtual alias") {
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");
    std::error_code ec;
    auto subDir = cwdGuard.currentPath / "inc";

    FileManager fm;
    fs::path capturedCwd = fm.getWorkingDirectory();
    REQUIRE(!capturedCwd.empty());
    CHECK(capturedCwd == fs::current_path(ec));

    // anchorToCwd(const fs::path&) anchors relative paths and preserves absolute paths.
    CHECK(fm.anchorToCwd(fs::path("inc/a.sv")) == capturedCwd / fs::path("inc/a.sv"));
    CHECK(fm.anchorToCwd(subDir) == subDir);

    // canonicalizePath() returns expected matching weakly_canonical on physical paths.
    auto canonSub = fm.canonicalizePath(fs::path("inc"));
    REQUIRE(canonSub.has_value());
    CHECK(*canonSub == getU8Str(fs::weakly_canonical(subDir, ec)));

    // Bare virtual file is discoverable via lookupVirtualFile(cwd, "bare.svh").
    auto bareVirt = fm.createVirtualFile("bare.svh", "`define BARE_V 1\n"sv);
    REQUIRE(bareVirt.has_value());
    auto viaCwd = fm.lookupVirtualFile(getU8Str(capturedCwd), "bare.svh");
    REQUIRE(viaCwd.has_value());
    CHECK(viaCwd->getFileEntry() == bareVirt->getFileEntry());
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("FileManager - concurrent getCanonicalPath and getDirectoryRef/populateDirectory") {
    TempDir tempDir("slang_fm_canon_race_test");
    std::error_code ec;
    auto subDir = tempDir.path / "sub";
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    auto target = subDir / "target.sv";
    {
        std::ofstream out(target, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module target_mod; endmodule\n";
    }
    auto sibling = subDir / "sibling.svh";
    {
        std::ofstream out(sibling, std::ios::binary);
        REQUIRE(out.is_open());
        out << "`define SIBLING 1\n";
    }

    const std::string targetPath = getU8Str(target);
    const std::string subDirPath = getU8Str(subDir);
    const std::string expectedFileCanon = getU8Str(fs::weakly_canonical(target, ec));
    REQUIRE(!ec);

    // 1. Race getCanonicalPath(FileEntryRef) against getFileRef(..., true) across threads.
    {
        FileManager fm(1); // Single shard maximizes ReadShard contention.
        auto seen = fm.getFileRef(targetPath, /* loadBuffer */ false);
        REQUIRE(seen.has_value());
        FileEntryRef fileRef = *seen;

        constexpr int NumThreads = 16;
        std::atomic<int> startBarrier{0};
        std::vector<std::string_view> fileCanons(NumThreads);
        std::vector<uint8_t> loadOk(NumThreads, 0);
        std::vector<std::thread> threads;

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                    std::this_thread::yield();

                if (t % 2 == 0) {
                    auto loaded = fm.getFileRef(targetPath, /* loadBuffer */ true);
                    loadOk[t] = (loaded.has_value() && loaded->isOpen() &&
                                 loaded->getBufferView() == "module target_mod; endmodule\n")
                                    ? 1
                                    : 0;
                    fileCanons[t] = fm.getCanonicalPath(fileRef);
                }
                else {
                    fileCanons[t] = fm.getCanonicalPath(fileRef);
                    auto loaded = fm.getFileRef(targetPath, /* loadBuffer */ true);
                    loadOk[t] = (loaded.has_value() && loaded->isOpen()) ? 1 : 0;
                }
            });
        }

        for (auto& th : threads)
            th.join();

        const char* expectedFilePtr = fileCanons[0].data();
        for (int t = 0; t < NumThreads; ++t) {
            CHECK(loadOk[t] != 0);
            CHECK(fileCanons[t] == expectedFileCanon);
            CHECK(fileCanons[t].data() == expectedFilePtr);
        }
    }

    // 2. Concurrent getDirectoryRef + populateDirectory across threads.
    {
        FileManager fm;
        constexpr int NumThreads = 12;
        std::atomic<int> startBarrier{0};
        std::vector<const DirectoryEntry*> entries(NumThreads, nullptr);
        std::vector<uint8_t> popOk(NumThreads, 0);
        std::vector<std::thread> threads;

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                    std::this_thread::yield();

                auto d = fm.getDirectoryRef(subDirPath);
                if (d.has_value()) {
                    entries[t] = d->getDirectoryEntry();
                    popOk[t] = (fm.populateDirectory(*d) && (*d)->contains("target.sv") &&
                                (*d)->contains("sibling.svh"))
                                   ? 1
                                   : 0;
                }
            });
        }

        for (auto& th : threads)
            th.join();

        REQUIRE(entries[0] != nullptr);
        for (int t = 0; t < NumThreads; ++t) {
            CHECK(entries[t] == entries[0]);
            CHECK(popOk[t] != 0);
        }
    }

#    if !defined(_WIN32) && !defined(__wasi__)
    // 3. Prove ReadShard::inFlightCanon is independent of ReadShard::inFlightUIDs:
    //    block a buffer load on a POSIX FIFO while calling getCanonicalPath() on the same
    //    FileEntryRef in a single-shard FileManager before opening the FIFO writer.
    {
        auto fifoPath = tempDir.path / "canon_vs_load.fifo";
        std::string fifoPathStr = getU8Str(fifoPath);
        REQUIRE(::mkfifo(fifoPathStr.c_str(), 0644) == 0);
        std::string expectedFifoCanon = getU8Str(fs::weakly_canonical(fifoPath, ec));
        REQUIRE(!ec);

        FileManager fm(1); // Single shard forces inFlightUIDs and inFlightCanon onto shard 0.
        auto fifoRef = fm.getFileRef(fifoPathStr, /* loadBuffer */ false);
        REQUIRE(fifoRef.has_value());

        std::atomic<bool> loaderStarted{false};
        std::atomic<bool> loaderOk{false};
        std::thread loader([&]() {
            loaderStarted.store(true, std::memory_order_release);
            auto loaded = fm.getFileRef(fifoPathStr, /* loadBuffer */ true);
            if (loaded.has_value() && loaded->isOpen() &&
                loaded->getBufferView() == "module fifo_ok; endmodule\n") {
                loaderOk.store(true, std::memory_order_release);
            }
        });
        ScopeGuard cleanupLoader([&]() {
            int wfd = ::open(fifoPathStr.c_str(), O_WRONLY | O_NONBLOCK);
            if (wfd >= 0)
                ::close(wfd);
            if (loader.joinable())
                loader.join();
        });

        while (!loaderStarted.load(std::memory_order_acquire))
            std::this_thread::yield();
        // Allow loader thread to enter loadBufferInternal() and block on open(O_RDONLY).
        std::this_thread::sleep_for(std::chrono::milliseconds(10));

        // If getCanonicalPath() shared inFlightUIDs with loadBufferInternal(), this call
        // would deadlock because no writer has opened the FIFO yet.
        CHECK(fm.getCanonicalPath(*fifoRef) == expectedFifoCanon);

        // Unblock loader by writing the FIFO payload and closing the write end.
        int wfd = ::open(fifoPathStr.c_str(), O_WRONLY);
        REQUIRE(wfd >= 0);
        std::string payload = "module fifo_ok; endmodule\n";
        ssize_t written = ::write(wfd, payload.data(), payload.size());
        ::close(wfd);
        REQUIRE(written == static_cast<ssize_t>(payload.size()));

        loader.join();
        CHECK(loaderOk.load(std::memory_order_acquire));
    }
#    endif
}

TEST_CASE("FileManager - forced single-shard collision between loadBuffer false/true and errors") {
    const std::string targetPath = getU8Str(fs::path(findTestDir()) / "library" / "pkg.sv");

    // 1. Race getFileRef(path, false) and getFileRef(path, true) on a single-shard FileManager.
    for (int iter = 0; iter < 10; ++iter) {
        FileManager fm(1);
        constexpr int NumThreads = 16;
        std::atomic<int> startBarrier{0};
        std::vector<const FileEntry*> entries(NumThreads, nullptr);
        std::vector<uint8_t> ok(NumThreads, 0);
        std::vector<std::thread> threads;

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                    std::this_thread::yield();

                bool load = (t % 2) == 0;
                auto res = fm.getFileRef(targetPath, load);
                if (res.has_value()) {
                    entries[t] = res->getFileEntry();
                    ok[t] = (!load ||
                             (res->isOpen() && res->getBufferView().starts_with("package pkg;")))
                                ? 1
                                : 0;
                }
            });
        }

        for (auto& th : threads)
            th.join();

        REQUIRE(entries[0] != nullptr);
        for (int t = 0; t < NumThreads; ++t) {
            CHECK(entries[t] == entries[0]);
            CHECK(ok[t] != 0);
        }
    }

#    if !defined(_WIN32) && !defined(__wasi__)
    // 2. Concurrent getFileRef(unreadable, true) on a 0000-mode file under shard collision
    //    verifies post-wake bufferLoadFailed propagation without deadlock (non-root POSIX).
    if (::geteuid() != 0) {
        TempDir tempDir("slang_fm_shard_collision_test");
        auto unreadable = tempDir.path / "unreadable_race.sv";
        {
            std::ofstream out(unreadable, std::ios::binary);
            REQUIRE(out.is_open());
            out << "module secret; endmodule\n";
        }
        REQUIRE(::chmod(unreadable.c_str(), 0000) == 0);
        ScopeGuard restorePerm([&]() { (void)::chmod(unreadable.c_str(), 0600); });

        const std::string unreadablePath = getU8Str(unreadable);
        FileManager fm(1);
        constexpr int NumThreads = 12;
        std::atomic<int> startBarrier{0};
        std::vector<std::error_code> errors(NumThreads);
        std::vector<std::thread> threads;

        for (int t = 0; t < NumThreads; ++t) {
            threads.emplace_back([&, t]() {
                startBarrier.fetch_add(1, std::memory_order_acq_rel);
                while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                    std::this_thread::yield();

                auto res = fm.getFileRef(unreadablePath, /* loadBuffer */ true);
                if (!res.has_value())
                    errors[t] = res.error();
            });
        }

        for (auto& th : threads)
            th.join();

        for (int t = 0; t < NumThreads; ++t) {
            CHECK(errors[t] == std::errc::permission_denied);
        }
    }
#    endif
}
#endif

TEST_CASE("FileManager - Directory inode deduplication across aliases and symlinks") {
    TempDir tempDir("slang_fm_dir_dedup_test");
    std::error_code ec;
    auto realDir = tempDir.path / "real_dir";
    auto subDir = realDir / "sub";
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    {
        std::ofstream out(realDir / "hdr.svh", std::ios::binary);
        REQUIRE(out.is_open());
        out << "`define DIR_DEDUP 1\n";
    }

    const std::string realPath = getU8Str(realDir);
    const std::string dotPath = getU8Str(realDir / ".");
    const std::string parentPath = getU8Str(subDir / "..");

    FileManager fm;
    auto dReal = fm.getDirectoryRef(realPath);
    auto dDot = fm.getDirectoryRef(dotPath);
    auto dParent = fm.getDirectoryRef(parentPath);
    REQUIRE(dReal.has_value());
    REQUIRE(dDot.has_value());
    REQUIRE(dParent.has_value());

    CHECK(dReal->getPath() == realPath);
    CHECK(dDot->getPath() == dotPath);
    CHECK(dParent->getPath() == parentPath);
    CHECK(dReal->getDirectoryEntry() == dDot->getDirectoryEntry());
    CHECK(dReal->getDirectoryEntry() == dParent->getDirectoryEntry());

    // DirectoryEntry captures FileStatus metadata (UniqueID and modTime) from the stat call.
    FileStatus dirStat{};
    REQUIRE(!OS::getFileStatus(realDir, dirStat));
    CHECK((*dReal)->getUniqueID() == dirStat.uniqueId);
    CHECK(bool((*dReal)->getModificationTime() == dirStat.modTime));

    // Populating through one alias populates the shared DirectoryEntry for all aliases.
    CHECK(!(*dDot)->isIndexAvailable());
    REQUIRE(fm.populateDirectory(*dReal));
    CHECK((*dDot)->isIndexAvailable());
    CHECK((*dParent)->isIndexAvailable());
    CHECK((*dDot)->contains("hdr.svh"));
    CHECK((*dParent)->contains("hdr.svh"));
    CHECK(!(*dParent)->contains("missing.svh"));

#if !defined(_WIN32) && !defined(__wasi__)
    auto linkDir = tempDir.path / "link_dir";
    fs::create_directory_symlink(realDir, linkDir, ec);
    REQUIRE(!ec);

    const std::string linkPath = getU8Str(linkDir);
    auto dLink = fm.getDirectoryRef(linkPath);
    REQUIRE(dLink.has_value());
    CHECK(dLink->getPath() == linkPath);
    CHECK(dLink->getDirectoryEntry() == dReal->getDirectoryEntry());
    CHECK((*dLink)->isIndexAvailable());
    CHECK((*dLink)->contains("hdr.svh"));
#endif

#if defined(SLANG_USE_THREADS)
    std::vector<std::string> aliases = {realPath, dotPath, parentPath};
#    if !defined(_WIN32) && !defined(__wasi__)
    aliases.push_back(linkPath);
#    endif
    // Concurrent getDirectoryRef + populateDirectory across distinct spellings of the same inode.
    FileManager fmConc;
    constexpr int NumThreads = 12;
    std::atomic<int> startBarrier{0};
    std::vector<const DirectoryEntry*> dirEntries(NumThreads, nullptr);
    std::vector<uint8_t> ok(NumThreads, 0);
    std::vector<std::thread> threads;

    for (int t = 0; t < NumThreads; ++t) {
        threads.emplace_back([&, t]() {
            const std::string& aliasPath = aliases[static_cast<size_t>(t) % aliases.size()];
            startBarrier.fetch_add(1, std::memory_order_acq_rel);
            while (startBarrier.load(std::memory_order_acquire) < NumThreads)
                std::this_thread::yield();

            auto res = fmConc.getDirectoryRef(aliasPath);
            if (res.has_value() && fmConc.populateDirectory(*res)) {
                dirEntries[t] = res->getDirectoryEntry();
                ok[t] = (res->getPath() == aliasPath && (*res)->isIndexAvailable() &&
                         (*res)->contains("hdr.svh"))
                            ? 1
                            : 0;
            }
        });
    }

    for (auto& th : threads)
        th.join();

    REQUIRE(dirEntries[0] != nullptr);
    for (int t = 0; t < NumThreads; ++t) {
        CHECK(dirEntries[t] == dirEntries[0]);
        CHECK(ok[t] != 0);
    }
#endif
}
