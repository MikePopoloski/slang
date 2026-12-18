// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <algorithm>
#include <cerrno>
#include <chrono>
#include <fstream>
#include <string>

#if defined(_WIN32)
#    ifndef WIN32_LEAN_AND_MEAN
#        define WIN32_LEAN_AND_MEAN
#    endif
#    ifndef NOMINMAX
#        define NOMINMAX
#    endif
#    include <windows.h>
#elif !defined(__wasi__)
#    include <fcntl.h>
#    include <sys/stat.h>
#    include <unistd.h>
#endif

#if defined(SLANG_USE_THREADS)
#    include <thread>
#endif

#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"

TEST_CASE("OS - getFileStatus directory, missing file, and modTime") {
    TempDir tempDir("slang_os_status_test");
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

    // Repeated getFileStatus() calls on an unmodified file must return identical modTime.
    FileStatus fileStatus2;
    REQUIRE(!OS::getFileStatus(filePath, fileStatus2));
    CHECK(bool(fileStatus2.modTime == fileStatus.modTime));

    FileStatus missingStatus;
    missingStatus.uniqueId = UniqueID{99, 100};
    missingStatus.modTime = fsModTime;
    missingStatus.fileSize = 777;
    missingStatus.isDirectory = true;
    missingStatus.isRegular = true;
    auto missingEc = OS::getFileStatus(tempDir.path / "missing.sv", missingStatus);
    CHECK(missingEc == std::errc::no_such_file_or_directory);
    CHECK(missingStatus.uniqueId == UniqueID{0, 0});
    CHECK(bool(missingStatus.modTime == fs::file_time_type{}));
    CHECK(missingStatus.fileSize == 0);
    CHECK(!missingStatus.isDirectory);
    CHECK(!missingStatus.isRegular);

    auto brokenLink = tempDir.path / "broken_link.sv";
    fs::create_symlink(tempDir.path / "no_such_target.sv", brokenLink, ec);
    if (!ec) {
        FileStatus brokenStatus;
        brokenStatus.uniqueId = UniqueID{11, 22};
        brokenStatus.fileSize = 55;
        brokenStatus.isRegular = true;
        auto brokenEc = OS::getFileStatus(brokenLink, brokenStatus);
        CHECK(brokenEc == std::errc::no_such_file_or_directory);
        CHECK(brokenStatus.uniqueId == UniqueID{0, 0});
        CHECK(brokenStatus.fileSize == 0);
        CHECK(!brokenStatus.isDirectory);
        CHECK(!brokenStatus.isRegular);
    }

#if !defined(_WIN32) && !defined(__wasi__)
    FileStatus devNullStatus;
    REQUIRE(!OS::getFileStatus("/dev/null", devNullStatus));
    CHECK(!devNullStatus.isDirectory);
    CHECK(!devNullStatus.isRegular);
    CHECK(devNullStatus.fileSize == 0);
#endif
}

TEST_CASE("OS - getFileStatus UniqueID identity and hashing") {
    TempDir tempDir("slang_os_uid_test");
    auto fileA = tempDir.path / "a.sv";
    auto fileB = tempDir.path / "b.sv";
    {
        std::ofstream(fileA, std::ios::binary) << "module a; endmodule\n";
        std::ofstream(fileB, std::ios::binary) << "module b; endmodule\n";
    }

    FileStatus statusA;
    FileStatus statusB;
    REQUIRE(!OS::getFileStatus(fileA, statusA));
    REQUIRE(!OS::getFileStatus(fileB, statusB));
    CHECK(statusA.uniqueId != statusB.uniqueId);
    CHECK((statusA.uniqueId < statusB.uniqueId || statusB.uniqueId < statusA.uniqueId));

    std::error_code ec;
    auto hardLinkA = tempDir.path / "hardlink_a.sv";
    fs::create_hard_link(fileA, hardLinkA, ec);
    if (!ec) {
        FileStatus statusHard;
        REQUIRE(!OS::getFileStatus(hardLinkA, statusHard));
        CHECK(statusHard.uniqueId == statusA.uniqueId);
        CHECK(slang::hash<UniqueID>{}(statusHard.uniqueId) ==
              slang::hash<UniqueID>{}(statusA.uniqueId));
        CHECK(std::hash<UniqueID>{}(statusHard.uniqueId) ==
              std::hash<UniqueID>{}(statusA.uniqueId));
    }

    auto linkA = tempDir.path / "link_a.sv";
    fs::create_symlink(fileA, linkA, ec);
    if (!ec) {
        FileStatus statusLink;
        REQUIRE(!OS::getFileStatus(linkA, statusLink));
        CHECK(statusLink.uniqueId == statusA.uniqueId);
        CHECK(slang::hash<UniqueID>{}(statusLink.uniqueId) ==
              slang::hash<UniqueID>{}(statusA.uniqueId));
        CHECK(std::hash<UniqueID>{}(statusLink.uniqueId) ==
              std::hash<UniqueID>{}(statusA.uniqueId));
    }
}

TEST_CASE("OS - mapFile empty, small, page-multiple, mapped, and volatile files") {
    TempDir tempDir("slang_os_mapfile_test");

    // 1. Empty file
    auto emptyPath = tempDir.path / "empty.sv";
    {
        std::ofstream out(emptyPath, std::ios::binary);
        REQUIRE(out.is_open());
    }
    {
        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile(emptyPath, address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == 0);
        CHECK(allocSize == 1);
        CHECK(!isFileMapped);
        CHECK(address[0] == '\0');
    }

    // 2. Small file falls back to heap allocation
    auto smallPath = tempDir.path / "small.sv";
    std::string smallContent = "module small_mod; endmodule\n";
    {
        std::ofstream out(smallPath, std::ios::binary);
        out << smallContent;
    }
    {
        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile(smallPath, address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == smallContent.size());
        CHECK(allocSize == smallContent.size() + 1);
        CHECK(!isFileMapped);
        CHECK(address[size] == '\0');
        CHECK(std::string_view(address, size) == smallContent);
    }

    // 3. Large non-page-multiple file maps via mmap on non-WASI POSIX
    size_t pageSize = 4096;
#if !defined(_WIN32) && !defined(__wasi__)
    long ps = ::sysconf(_SC_PAGESIZE);
    if (ps > 0)
        pageSize = static_cast<size_t>(ps);
#endif
    const size_t minMmap = std::max(size_t(16 * 1024), pageSize);
    const size_t nonPageMultSize = minMmap + 137;
    std::string largePayload(nonPageMultSize, 'a');
    largePayload.back() = '\n';

    auto largePath = tempDir.path / "large.sv";
    {
        std::ofstream out(largePath, std::ios::binary);
        out.write(largePayload.data(), static_cast<std::streamsize>(largePayload.size()));
    }
    {
        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile(largePath, address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == largePayload.size());
        CHECK(address[size] == '\0');
        CHECK(std::string_view(address, size) == largePayload);

#if !defined(_WIN32) && !defined(__wasi__)
        CHECK(isFileMapped);
        CHECK(allocSize == largePayload.size());
#else
        CHECK(!isFileMapped);
        CHECK(allocSize == largePayload.size() + 1);
#endif

        // Reclaiming clean physical pages must preserve virtual address readability.
        OS::reclaimPhysicalPages(address, allocSize, isFileMapped);
        CHECK(std::string_view(address, size) == largePayload);
    }

    // 4. Exact page-multiple file falls back to heap buffer for safe null termination
    const size_t exactPageMultSize = std::max(size_t(64 * 1024), pageSize * 4);
    std::string pageAlignedPayload(exactPageMultSize, 'b');
    auto alignedPath = tempDir.path / "aligned.sv";
    {
        std::ofstream out(alignedPath, std::ios::binary);
        out.write(pageAlignedPayload.data(),
                  static_cast<std::streamsize>(pageAlignedPayload.size()));
    }
    {
        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile(alignedPath, address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(!isFileMapped);
        CHECK(size == exactPageMultSize);
        CHECK(allocSize == exactPageMultSize + 1);
        CHECK(address[size] == '\0');
    }

    // 5. Volatile flag bypasses mmap and isolates buffer from subsequent disk truncation
    {
        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile(largePath, address, size, allocSize, isFileMapped,
                             /* isVolatile */ true));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(!isFileMapped);
        CHECK(size == largePayload.size());

        // Truncate and overwrite file on disk while buffer is live.
        {
            std::ofstream out(largePath, std::ios::binary | std::ios::trunc);
            out << "truncated";
        }

        CHECK(std::string_view(address, size) == largePayload);
        CHECK(address[size] == '\0');
    }
}

#if defined(__linux__)
TEST_CASE("OS - mapFile reads Linux /proc zero-size regular file") {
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
    ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

    REQUIRE(address != nullptr);
    CHECK(size > 0);
    CHECK(allocSize == size + 1);
    CHECK(!isFileMapped);
    CHECK(address[size] == '\0');
}
#endif

TEST_CASE("OS - mapFile resets output parameters on error") {
    TempDir tempDir("slang_os_mapfile_err_reset_test");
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

    // Null-buffer no-op contracts.
    OS::freeMappedBuffer(nullptr, 0, false);
    OS::freeMappedBuffer(nullptr, 0, true);
    OS::reclaimPhysicalPages(nullptr, 0, false);

    // Symlink to regular file succeeds; symlink to directory yields is_a_directory.
    auto targetFile = tempDir.path / "target.sv";
    {
        std::ofstream out(targetFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module sym_target; endmodule\n";
    }
    std::error_code symEc;
    auto fileLink = tempDir.path / "target_link.sv";
    fs::create_symlink(targetFile, fileLink, symEc);
    if (!symEc) {
        REQUIRE(!OS::mapFile(fileLink, address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });
        REQUIRE(address != nullptr);
        CHECK(std::string_view(address, size) == "module sym_target; endmodule\n");
        CHECK(address[size] == '\0');
    }

    auto targetDir = tempDir.path / "sub_dir";
    fs::create_directories(targetDir, symEc);
    REQUIRE(!symEc);
    auto dirLink = tempDir.path / "dir_link";
    fs::create_directory_symlink(targetDir, dirLink, symEc);
    if (!symEc) {
        address = &kSentinel;
        size = 123;
        allocSize = 456;
        isFileMapped = true;
        ec = OS::mapFile(dirLink, address, size, allocSize, isFileMapped);
        CHECK(ec == std::errc::is_a_directory);
        CHECK(address == nullptr);
        CHECK(size == 0);
        CHECK(allocSize == 0);
        CHECK(!isFileMapped);
    }
}

// WASI preview 1 does not implement dup/dup2/pipe/mkfifo for in-process stdin/FIFO tests.
#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("OS - mapFile reads /dev/null, FIFO pipe, and stdin '-'") {
    // 1. /dev/null character device
    {
        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile("/dev/null", address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == 0);
        CHECK(allocSize == 1);
        CHECK(!isFileMapped);
        CHECK(address[0] == '\0');
    }

    // 2. Redirected stdin via "-" with >32 KiB payload (>2 * 16 KiB ChunkSize) to exercise
    // multi-chunk streaming.
    {
        constexpr size_t PayloadSize = 40 * 1024 + 19;
        std::string payload;
        payload.reserve(PayloadSize);
        for (size_t i = 0; i < PayloadSize; ++i)
            payload.push_back(static_cast<char>('a' + (i % 26)));

        int savedStdin = ::dup(STDIN_FILENO);
        REQUIRE(savedStdin >= 0);
        ScopeGuard restoreStdin([&] {
            if (::dup2(savedStdin, STDIN_FILENO) < 0) {
                // Best-effort restore on unwind.
            }
            ::close(savedStdin);
        });

#    if defined(SLANG_USE_THREADS)
        int pipeFds[2] = {-1, -1};
        REQUIRE(::pipe(pipeFds) == 0);
        ScopeGuard closePipe([&] {
            if (pipeFds[0] >= 0)
                ::close(pipeFds[0]);
            if (pipeFds[1] >= 0)
                ::close(pipeFds[1]);
        });

        REQUIRE(::dup2(pipeFds[0], STDIN_FILENO) >= 0);
        ::close(pipeFds[0]);
        pipeFds[0] = -1;

        int writeFd = pipeFds[1];
        pipeFds[1] = -1;
        bool writeOk = true;
        std::thread writer([writeFd, &payload, &writeOk] {
            ScopeGuard closeWrite([&] { ::close(writeFd); });
            size_t written = 0;
            while (written < payload.size()) {
                ssize_t n = ::write(writeFd, payload.data() + written, payload.size() - written);
                if (n < 0) {
                    if (errno == EINTR)
                        continue;
                    writeOk = false;
                    return;
                }
                if (n == 0) {
                    writeOk = false;
                    return;
                }
                written += static_cast<size_t>(n);
            }
        });

        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        std::error_code mapEc = OS::mapFile("-", address, size, allocSize, isFileMapped);
        // Restore stdin (closing the read end) before joining the writer so an early error
        // cannot block the writer thread on a full pipe.
        ::dup2(savedStdin, STDIN_FILENO);
        writer.join();

        REQUIRE(writeOk);
        REQUIRE(!mapEc);
#    else
        TempDir stdinTemp("slang_os_stdin_st_test");
        auto stdinFile = stdinTemp.path / "stdin_payload.bin";
        {
            std::ofstream out(stdinFile, std::ios::binary);
            REQUIRE(out.is_open());
            out.write(payload.data(), static_cast<std::streamsize>(payload.size()));
            REQUIRE(out.good());
        }
        int fileFd = ::open(stdinFile.c_str(), O_RDONLY);
        REQUIRE(fileFd >= 0);
        ScopeGuard closeFileFd([&] {
            if (fileFd >= 0)
                ::close(fileFd);
        });
        REQUIRE(::dup2(fileFd, STDIN_FILENO) >= 0);
        ::close(fileFd);
        fileFd = -1;

        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile("-", address, size, allocSize, isFileMapped));
#    endif
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == payload.size());
        CHECK(allocSize == payload.size() + 1);
        CHECK(!isFileMapped);
        CHECK(address[size] == '\0');
        CHECK(std::string_view(address, size) == payload);
    }

#    if defined(SLANG_USE_THREADS)
    // 3. Named FIFO pipe with multi-chunk streaming payload (>32 KiB, >2 * 16 KiB ChunkSize)
    {
        TempDir tempDir("slang_os_fifo_test");
        auto fifoPath = tempDir.path / "stream.fifo";
        if (::mkfifo(fifoPath.c_str(), 0600) == 0) {
            constexpr size_t FifoPayloadSize = 40 * 1024 + 19;
            std::string payload;
            payload.reserve(FifoPayloadSize);
            for (size_t i = 0; i < FifoPayloadSize; ++i)
                payload.push_back(static_cast<char>('A' + (i % 26)));

            bool writeOk = false;
            std::thread writer([&] {
                std::ofstream out(fifoPath, std::ios::binary);
                if (out.is_open()) {
                    out.write(payload.data(), static_cast<std::streamsize>(payload.size()));
                    out.flush();
                    writeOk = out.good();
                }
            });

            const char* address = nullptr;
            size_t size = 0;
            size_t allocSize = 0;
            bool isFileMapped = false;
            std::error_code mapEc = OS::mapFile(fifoPath, address, size, allocSize, isFileMapped);
            if (mapEc) {
                // Unblock the writer thread if mapFile failed before opening the FIFO.
                int drainFd = ::open(fifoPath.c_str(), O_RDONLY | O_NONBLOCK);
                if (drainFd >= 0)
                    ::close(drainFd);
            }
            writer.join();

            REQUIRE(writeOk);
            REQUIRE(!mapEc);
            ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

            REQUIRE(address != nullptr);
            CHECK(size == payload.size());
            CHECK(allocSize == payload.size() + 1);
            CHECK(!isFileMapped);
            CHECK(address[size] == '\0');
            CHECK(std::string_view(address, size) == payload);
        }
    }
#    endif
}
#endif

#if defined(_WIN32)
TEST_CASE("OS - Windows NUL status/mapFile and redirected stdin '-'") {
    // 1. NUL device: non-disk UniqueID {0, 0} and empty chunked read
    {
        FileStatus status;
        REQUIRE(!OS::getFileStatus("NUL", status));
        CHECK(!status.isDirectory);
        CHECK(!status.isRegular);
        CHECK(status.uniqueId == UniqueID{0, 0});

        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile("NUL", address, size, allocSize, isFileMapped));
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == 0);
        CHECK(allocSize == 1);
        CHECK(!isFileMapped);
        CHECK(address[0] == '\0');
    }

    // 2. Redirected STD_INPUT_HANDLE via "-" with >32 KiB payload (>2 * 16 KiB ChunkSize)
    {
        constexpr size_t PayloadSize = 40 * 1024 + 19;
        std::string payload;
        payload.reserve(PayloadSize);
        for (size_t i = 0; i < PayloadSize; ++i)
            payload.push_back(static_cast<char>('a' + (i % 26)));

        HANDLE readEnd = nullptr;
        HANDLE writeEnd = nullptr;
        REQUIRE(::CreatePipe(&readEnd, &writeEnd, nullptr, 16384));
        ScopeGuard closeHandles([&] {
            if (readEnd)
                ::CloseHandle(readEnd);
            if (writeEnd)
                ::CloseHandle(writeEnd);
        });

        HANDLE oldStdIn = ::GetStdHandle(STD_INPUT_HANDLE);
        REQUIRE(::SetStdHandle(STD_INPUT_HANDLE, readEnd));
        ScopeGuard restoreStdIn([&] { ::SetStdHandle(STD_INPUT_HANDLE, oldStdIn); });

#    if defined(SLANG_USE_THREADS)
        HANDLE writerHandle = writeEnd;
        writeEnd = nullptr;
        bool writeOk = true;
        std::thread writer([writerHandle, &payload, &writeOk] {
            ScopeGuard closeWrite([&] { ::CloseHandle(writerHandle); });
            size_t totalWritten = 0;
            while (totalWritten < payload.size()) {
                DWORD written = 0;
                if (!::WriteFile(writerHandle, payload.data() + totalWritten,
                                 static_cast<DWORD>(payload.size() - totalWritten), &written,
                                 nullptr) ||
                    written == 0) {
                    writeOk = false;
                    return;
                }
                totalWritten += written;
            }
        });

        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        std::error_code mapEc = OS::mapFile("-", address, size, allocSize, isFileMapped);
        ::SetStdHandle(STD_INPUT_HANDLE, oldStdIn);
        ::CloseHandle(readEnd);
        readEnd = nullptr;
        writer.join();

        REQUIRE(writeOk);
        REQUIRE(!mapEc);
#    else
        // Single-threaded fallback: write to a larger pipe buffer.
        ::CloseHandle(readEnd);
        ::CloseHandle(writeEnd);
        readEnd = nullptr;
        writeEnd = nullptr;
        REQUIRE(::CreatePipe(&readEnd, &writeEnd, nullptr, static_cast<DWORD>(PayloadSize + 4096)));
        REQUIRE(::SetStdHandle(STD_INPUT_HANDLE, readEnd));
        DWORD written = 0;
        REQUIRE(::WriteFile(writeEnd, payload.data(), static_cast<DWORD>(payload.size()), &written,
                            nullptr));
        REQUIRE(written == payload.size());
        ::CloseHandle(writeEnd);
        writeEnd = nullptr;

        const char* address = nullptr;
        size_t size = 0;
        size_t allocSize = 0;
        bool isFileMapped = false;
        REQUIRE(!OS::mapFile("-", address, size, allocSize, isFileMapped));
#    endif
        ScopeGuard freeBuf([&] { OS::freeMappedBuffer(address, allocSize, isFileMapped); });

        REQUIRE(address != nullptr);
        CHECK(size == payload.size());
        CHECK(allocSize == payload.size() + 1);
        CHECK(!isFileMapped);
        CHECK(address[size] == '\0');
        CHECK(std::string_view(address, size) == payload);
    }
}
#endif
