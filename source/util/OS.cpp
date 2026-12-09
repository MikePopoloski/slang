//------------------------------------------------------------------------------
// OS.cpp
// Operating system-specific utilities
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/util/OS.h"

#include "../text/FormatBuffer.h"
#include <algorithm>
#include <cerrno>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <iostream>
#include <limits>
#include <ratio>

#include "slang/text/CharInfo.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

#if defined(_WIN32)
#    ifndef WIN32_LEAN_AND_MEAN
#        define WIN32_LEAN_AND_MEAN
#    endif
#    ifndef NOMINMAX
#        define NOMINMAX
#    endif
#    ifndef STRICT
#        define STRICT
#    endif
// clang-format off
#    include <fcntl.h>
#    include <io.h>
#    include <process.h>
#    include <windows.h>
#    include <psapi.h> // MUST be included after windows.h, for some stupid reason.
// clang-format on
#elif !defined(__wasi__)
#    include <fcntl.h>
#    include <sys/ioctl.h>
#    include <sys/mman.h>
#    include <sys/resource.h>
#    include <sys/stat.h>
#    include <unistd.h>
#else
#    include <fcntl.h>
#    include <sys/stat.h>
#    include <unistd.h>
#endif

#include <fmt/color.h>
#include <fstream>
#include <memory>
#include <mutex>

namespace fs = std::filesystem;

namespace slang {

namespace {

using OutputCallback = std::function<void(std::string_view, bool)>;

// The output callback is held via shared_ptr so that it can be invoked
// outside of the lock, which allows the callback itself to print.
std::mutex outputMutex;
std::shared_ptr<const OutputCallback> outputCallback;

// Allows the common case of no installed callback to skip taking the lock.
// The callback itself is always read under the lock, so relaxed ordering is
// sufficient here.
std::atomic<bool> hasOutputCallback = false;

// Guards OS::capturedStdout and OS::capturedStderr.
std::mutex captureMutex;

// Returns true if the text was handled by the output callback.
bool tryOutputCallback(std::string_view text, bool isStdout) {
    if (!hasOutputCallback.load(std::memory_order_relaxed))
        return false;

    std::shared_ptr<const OutputCallback> callback;
    {
        std::scoped_lock<std::mutex> lock(outputMutex);
        callback = outputCallback;
    }

    if (!callback)
        return false;

    (*callback)(text, isStdout);
    return true;
}

#if !defined(_WIN32) || !defined(_MSVC_STL_VERSION)
template<typename Duration>
fs::file_time_type sysTimeToFileTime(std::chrono::sys_time<Duration> tp) {
    using namespace std::chrono;
    if constexpr (requires { file_clock::from_sys(tp); }) {
        return time_point_cast<fs::file_time_type::duration>(file_clock::from_sys(tp));
    }
    else {
        return time_point_cast<fs::file_time_type::duration>(clock_cast<file_clock>(tp));
    }
}
#endif

} // namespace

#if defined(_WIN32)

void OS::setupConsole() {
    // The application needs to be built with a manifest
    // specifying the ActiveCodePage as UTF-8.
    SLANG_ASSERT(GetACP() == 65001);

    SetConsoleCP(CP_UTF8);
    SetConsoleOutputCP(CP_UTF8);
    setvbuf(stdout, nullptr, _IOFBF, 1000);
}

bool OS::tryEnableColors() {
    auto tryEnable = [](DWORD handle) {
        HANDLE hOut = GetStdHandle(handle);
        if (hOut != INVALID_HANDLE_VALUE) {
            DWORD mode = 0;
            if (GetConsoleMode(hOut, &mode)) {
                mode |= ENABLE_VIRTUAL_TERMINAL_PROCESSING;
                if (SetConsoleMode(hOut, mode))
                    return true;
            }
        }
        return false;
    };

    bool result = tryEnable(STD_OUTPUT_HANDLE);
    result |= tryEnable(STD_ERROR_HANDLE);
    return result;
}

bool OS::fileSupportsColors(int fd) {
    auto handle = _get_osfhandle(fd);
    if (handle < 0)
        return false;

    DWORD mode = 0;
    if (!GetConsoleMode((HANDLE)handle, &mode))
        return false;

    return (mode & ENABLE_VIRTUAL_TERMINAL_PROCESSING) != 0;
}

bool OS::fileSupportsColors(FILE* file) {
    return fileSupportsColors(_fileno(file));
}

std::error_code OS::readFile(const fs::path& path, SmallVector<char>& buffer) {
    HANDLE handle;
    auto& pathStr = path.native();
    const bool isStdin = pathStr == L"-";

    if (isStdin) {
        _setmode(_fileno(stdin), _O_BINARY);
        handle = ::GetStdHandle(STD_INPUT_HANDLE);
    }
    else {
        handle = ::CreateFileW(pathStr.c_str(), GENERIC_READ,
                               FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                               OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN,
                               NULL);
        if (handle == INVALID_HANDLE_VALUE) {
            // Provide a better error when trying to open directories.
            std::error_code ec;
            DWORD lastErr = ::GetLastError();
            if (lastErr == ERROR_ACCESS_DENIED && fs::is_directory(path, ec))
                return make_error_code(std::errc::is_a_directory);

            return std::error_code(lastErr, std::system_category());
        }
    }

    std::error_code ec;
    DWORD fileType = ::GetFileType(handle);
    if (fileType == FILE_TYPE_DISK) {
        BY_HANDLE_FILE_INFORMATION fileInfo;
        if (!::GetFileInformationByHandle(handle, &fileInfo)) {
            ec.assign(::GetLastError(), std::system_category());
        }
        else {
            size_t fileSize = (size_t(fileInfo.nFileSizeHigh) << 32) + fileInfo.nFileSizeLow;
            buffer.resize_for_overwrite(fileSize + 1);

            char* buf = buffer.data();
            while (fileSize) {
                DWORD bytesToRead = (DWORD)std::min(size_t(std::numeric_limits<DWORD>::max()),
                                                    fileSize);
                DWORD bytesRead = 0;
                if (!::ReadFile(handle, buf, bytesToRead, &bytesRead, NULL)) {
                    ec.assign(::GetLastError(), std::system_category());
                    break;
                }

                buf += bytesRead;
                fileSize -= bytesRead;
                if (bytesRead == 0) {
                    // We reached the end of the file early -- it must have been
                    // truncated by someone else.
                    buffer.resize((buf - buffer.data()) + 1);
                    break;
                }
            }

            buffer.back() = '\0';
        }
    }
    else if (DWORD lastErr = ::GetLastError(); lastErr != NO_ERROR) {
        ec.assign(lastErr, std::system_category());
    }
    else {
        static constexpr DWORD ChunkSize = 4 * 4096;

        size_t currSize = 0;
        while (true) {
            buffer.resize_for_overwrite(currSize + ChunkSize + 1);

            DWORD bytesRead = 0;
            BOOL result = ::ReadFile(handle, buffer.data() + currSize, ChunkSize, &bytesRead, NULL);

            currSize += bytesRead;
            if (!result) {
                lastErr = ::GetLastError();
                if (lastErr != ERROR_BROKEN_PIPE && lastErr != ERROR_HANDLE_EOF)
                    ec.assign(lastErr, std::system_category());
                break;
            }
        }

        buffer.resize(currSize + 1);
        buffer.back() = '\0';
    }

    if (!isStdin) {
        if (!::CloseHandle(handle) && !ec)
            ec.assign(::GetLastError(), std::system_category());
    }

    return ec;
}

namespace {

std::error_code readWindowsHandleChunks(HANDLE handle, const char*& address, size_t& size,
                                        size_t& allocSize) {
    static constexpr DWORD ChunkSize = 4 * 4096;
    SmallVector<char> tempBuf;
    size_t currSize = 0;
    while (true) {
        tempBuf.resize_for_overwrite(currSize + ChunkSize);
        DWORD bytesRead = 0;
        BOOL result = ::ReadFile(handle, tempBuf.data() + currSize, ChunkSize, &bytesRead, NULL);
        currSize += bytesRead;
        if (!result) {
            DWORD lastErr = ::GetLastError();
            if (lastErr != ERROR_BROKEN_PIPE && lastErr != ERROR_HANDLE_EOF) {
                return std::error_code(lastErr, std::system_category());
            }
            break;
        }
        if (bytesRead == 0)
            break;
    }

    const size_t bufAllocSize = currSize + 1;
    char* ptr = new char[bufAllocSize];
    if (currSize > 0) {
        std::memcpy(ptr, tempBuf.data(), currSize);
    }
    ptr[currSize] = '\0';
    size = currSize;
    allocSize = bufAllocSize;
    address = ptr;
    return {};
}

} // namespace

std::error_code OS::mapFile(const fs::path& path, const char*& address, size_t& size,
                            size_t& allocSize, bool& isFileMapped, bool /* isVolatile */) {
    address = nullptr;
    size = 0;
    allocSize = 0;
    isFileMapped = false;
    auto& pathStr = path.native();
    if (pathStr == L"-") {
        _setmode(_fileno(stdin), _O_BINARY);
        HANDLE handle = ::GetStdHandle(STD_INPUT_HANDLE);
        if (handle == INVALID_HANDLE_VALUE || handle == nullptr) {
            DWORD err = ::GetLastError();
            return err ? std::error_code(err, std::system_category())
                       : make_error_code(std::errc::bad_file_descriptor);
        }
        if (::GetFileType(handle) == FILE_TYPE_UNKNOWN) {
            DWORD lastErr = ::GetLastError();
            if (lastErr != NO_ERROR) {
                return std::error_code(lastErr, std::system_category());
            }
        }
        return readWindowsHandleChunks(handle, address, size, allocSize);
    }

    HANDLE handle = ::CreateFileW(pathStr.c_str(), GENERIC_READ,
                                  FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                                  OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN,
                                  NULL);
    if (handle == INVALID_HANDLE_VALUE) {
        std::error_code ec;
        DWORD lastErr = ::GetLastError();
        if (lastErr == ERROR_ACCESS_DENIED && fs::is_directory(path, ec)) {
            return make_error_code(std::errc::is_a_directory);
        }
        return std::error_code(lastErr, std::system_category());
    }

    DWORD fileType = ::GetFileType(handle);
    if (fileType == FILE_TYPE_DISK) {
        BY_HANDLE_FILE_INFORMATION fileInfo;
        if (!::GetFileInformationByHandle(handle, &fileInfo)) {
            DWORD err = ::GetLastError();
            ::CloseHandle(handle);
            return std::error_code(err, std::system_category());
        }

        if ((fileInfo.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0) {
            ::CloseHandle(handle);
            return make_error_code(std::errc::is_a_directory);
        }

        size_t fileSize = (static_cast<size_t>(fileInfo.nFileSizeHigh) << 32) +
                          fileInfo.nFileSizeLow;
        const size_t bufAllocSize = fileSize + 1;
        char* ptr = new char[bufAllocSize];

        size_t bytesRead = 0;
        std::error_code ec;
        while (bytesRead < fileSize) {
            DWORD toRead = static_cast<DWORD>(
                std::min(size_t(std::numeric_limits<DWORD>::max()), fileSize - bytesRead));
            DWORD chunkRead = 0;
            if (!::ReadFile(handle, ptr + bytesRead, toRead, &chunkRead, NULL)) {
                ec.assign(::GetLastError(), std::system_category());
                break;
            }
            if (chunkRead == 0)
                break;
            bytesRead += chunkRead;
        }

        if (!::CloseHandle(handle) && !ec) {
            ec.assign(::GetLastError(), std::system_category());
        }
        if (ec) {
            delete[] ptr;
            return ec;
        }

        size = bytesRead;
        allocSize = bufAllocSize;
        ptr[bytesRead] = '\0';
        address = ptr;
        return {};
    }

    if (fileType == FILE_TYPE_UNKNOWN) {
        DWORD lastErr = ::GetLastError();
        if (lastErr != NO_ERROR) {
            ::CloseHandle(handle);
            return std::error_code(lastErr, std::system_category());
        }
    }

    std::error_code ec = readWindowsHandleChunks(handle, address, size, allocSize);
    if (!::CloseHandle(handle) && !ec) {
        ec.assign(::GetLastError(), std::system_category());
    }
    if (ec && address) {
        delete[] address;
        address = nullptr;
        size = 0;
        allocSize = 0;
    }
    return ec;
}

void OS::freeMappedBuffer(const char* address, size_t, bool) {
    delete[] address;
}

std::error_code OS::getFileStatus(const fs::path& path, FileStatus& status) {
    std::wstring pathStr = path.wstring();
    HANDLE handle = ::CreateFileW(pathStr.c_str(), 0,
                                  FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                                  OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL | FILE_FLAG_BACKUP_SEMANTICS,
                                  NULL);
    if (handle == INVALID_HANDLE_VALUE) {
        return std::error_code(::GetLastError(), std::system_category());
    }

    status = FileStatus{};
    DWORD fileType = ::GetFileType(handle);
    if (fileType == FILE_TYPE_UNKNOWN) {
        DWORD lastErr = ::GetLastError();
        ::CloseHandle(handle);
        if (lastErr != NO_ERROR) {
            return std::error_code(lastErr, std::system_category());
        }
        return {};
    }
    if (fileType != FILE_TYPE_DISK) {
        ::CloseHandle(handle);
        return {};
    }

    std::error_code ec;
    BY_HANDLE_FILE_INFORMATION fileInfo;
    if (!::GetFileInformationByHandle(handle, &fileInfo)) {
        ec.assign(::GetLastError(), std::system_category());
        ::CloseHandle(handle);
        return ec;
    }
    ::CloseHandle(handle);

    status.uniqueId.device = fileInfo.dwVolumeSerialNumber;
    status.uniqueId.inode = (uint64_t(fileInfo.nFileIndexHigh) << 32) + fileInfo.nFileIndexLow;
    status.isDirectory = (fileInfo.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;
    status.isRegular = !status.isDirectory;

    if (status.isRegular) {
        status.fileSize = (static_cast<size_t>(fileInfo.nFileSizeHigh) << 32) +
                          fileInfo.nFileSizeLow;
    }
    else {
        status.fileSize = 0;
    }

    ULARGE_INTEGER ull;
    ull.LowPart = fileInfo.ftLastWriteTime.dwLowDateTime;
    ull.HighPart = fileInfo.ftLastWriteTime.dwHighDateTime;
#    if defined(_MSVC_STL_VERSION)
    status.modTime = fs::file_time_type(
        fs::file_time_type::duration(static_cast<int64_t>(ull.QuadPart)));
#    else
    using WinTicks = std::chrono::duration<int64_t, std::ratio<1, 10000000>>;
    int64_t unixTicks = static_cast<int64_t>(ull.QuadPart) - 116444736000000000LL;
    status.modTime = sysTimeToFileTime(std::chrono::sys_time<WinTicks>(WinTicks(unixTicks)));
#    endif
    return {};
}

void OS::reclaimPhysicalPages(const char*, size_t, bool) {
    // No-op on Windows.
}

#else

void OS::setupConsole() {
    // Nothing to do.
}

bool OS::tryEnableColors() {
    return true;
}

bool OS::fileSupportsColors(int fd) {
#    ifdef __APPLE__
    return isatty(fd) && std::getenv("TERM") != nullptr;
#    else
    return isatty(fd);
#    endif
}

bool OS::fileSupportsColors(FILE* file) {
    return fileSupportsColors(fileno(file));
}

std::error_code OS::readFile(const fs::path& path, SmallVector<char>& buffer) {
    int fd;
    auto& pathStr = path.native();
    const bool isStdin = pathStr == "-";

    if (isStdin) {
        fd = STDIN_FILENO;
    }
    else {
        while (true) {
            fd = ::open(pathStr.c_str(), O_RDONLY | O_CLOEXEC);
            if (fd >= 0)
                break;

            if (errno != EINTR)
                return std::error_code(errno, std::generic_category());
        }
    }

    std::error_code ec;
    struct stat status;
    if (::fstat(fd, &status) != 0) {
        ec.assign(errno, std::generic_category());
    }
    else if (S_ISREG(status.st_mode) || S_ISBLK(status.st_mode)) {
        auto fileSize = (size_t)status.st_size;
        buffer.resize_for_overwrite(fileSize + 1);

        char* buf = buffer.data();
        while (fileSize) {
            size_t bytesToRead = std::min(fileSize, size_t(INT32_MAX));
            ssize_t numRead = ::read(fd, buf, bytesToRead);
            if (numRead < 0) {
                if (errno == EINTR)
                    continue;

                ec.assign(errno, std::generic_category());
                break;
            }

            buf += numRead;
            fileSize -= (size_t)numRead;
            if (numRead == 0) {
                // We reached the end of the file early -- it must have been
                // truncated by someone else.
                buffer.resize(size_t(buf - buffer.data()) + 1);
                break;
            }
        }

        buffer.back() = '\0';
    }
    else {
        static constexpr size_t ChunkSize = 4 * 4096;

        size_t currSize = 0;
        while (true) {
            buffer.resize_for_overwrite(currSize + ChunkSize + 1);

            ssize_t numRead = ::read(fd, buffer.data() + currSize, ChunkSize);
            if (numRead < 0) {
                if (errno == EINTR)
                    continue;

                ec.assign(errno, std::generic_category());
                break;
            }

            currSize += (size_t)numRead;
            if (numRead == 0)
                break;
        }

        buffer.resize(currSize + 1);
        buffer.back() = '\0';
    }

    if (!isStdin) {
        if (::close(fd) < 0 && !ec)
            ec.assign(errno, std::generic_category());
    }

    return ec;
}

#    if defined(__wasi__)

std::error_code OS::mapFile(const fs::path& path, const char*& address, size_t& size,
                            size_t& allocSize, bool& isFileMapped, bool /* isVolatile */) {
    address = nullptr;
    size = 0;
    allocSize = 0;
    isFileMapped = false;
    SmallVector<char> tempBuf;
    if (auto readEc = OS::readFile(path, tempBuf)) {
        return readEc;
    }

    SLANG_ASSERT(!tempBuf.empty() && tempBuf.back() == '\0');
    const size_t bufAllocSize = tempBuf.size();
    char* ptr = new char[bufAllocSize];
    std::memcpy(ptr, tempBuf.data(), bufAllocSize);
    size = bufAllocSize - 1;
    allocSize = bufAllocSize;
    address = ptr;
    return {};
}

void OS::freeMappedBuffer(const char* address, size_t, bool) {
    delete[] address;
}

void OS::reclaimPhysicalPages(const char*, size_t, bool) {
    // No-op on WASI.
}

#    else

namespace {

std::error_code readDescriptorChunks(int fd, const char*& address, size_t& size,
                                     size_t& allocSize) {
    static constexpr size_t ChunkSize = 4 * 4096;
    SmallVector<char> tempBuf;
    size_t currSize = 0;
    while (true) {
        tempBuf.resize_for_overwrite(currSize + ChunkSize);
        ssize_t numRead = ::read(fd, tempBuf.data() + currSize, ChunkSize);
        if (numRead < 0) {
            if (errno == EINTR)
                continue;
            return std::error_code(errno, std::generic_category());
        }
        if (numRead == 0)
            break;
        currSize += static_cast<size_t>(numRead);
    }

    const size_t bufAllocSize = currSize + 1;
    char* buf = new char[bufAllocSize];
    if (currSize > 0) {
        std::memcpy(buf, tempBuf.data(), currSize);
    }
    buf[currSize] = '\0';
    size = currSize;
    allocSize = bufAllocSize;
    address = buf;
    return {};
}

} // namespace

std::error_code OS::mapFile(const fs::path& path, const char*& address, size_t& size,
                            size_t& allocSize, bool& isFileMapped, bool isVolatile) {
    address = nullptr;
    size = 0;
    allocSize = 0;
    isFileMapped = false;
    std::string pathStr = getU8Str(path);
    const bool isStdin = (pathStr == "-");

    int fd;
    if (isStdin) {
        fd = STDIN_FILENO;
    }
    else {
        while (true) {
            fd = ::open(pathStr.c_str(), O_RDONLY | O_CLOEXEC);
            if (fd >= 0)
                break;
            if (errno != EINTR)
                return std::error_code(errno, std::generic_category());
        }
    }

    struct stat status;
    if (::fstat(fd, &status) != 0) {
        int statErrno = errno;
        if (!isStdin)
            ::close(fd);
        return std::error_code(statErrno, std::generic_category());
    }

    if (S_ISDIR(status.st_mode)) {
        if (!isStdin)
            ::close(fd);
        return std::make_error_code(std::errc::is_a_directory);
    }

    // Stream stdin ("-"), non-regular files (FIFOs, pipes, /dev/fd/*,
    // /dev/null), and zero-size regular files (including Linux /proc and /sys
    // pseudo-files whose st_size is 0 despite having readable content) until EOF
    // into a heap buffer.
    if (isStdin || !S_ISREG(status.st_mode) || status.st_size <= 0) {
        std::error_code ec = readDescriptorChunks(fd, address, size, allocSize);
        if (!isStdin) {
            if (::close(fd) < 0 && !ec)
                ec.assign(errno, std::generic_category());
        }
        if (ec && address) {
            delete[] address;
            address = nullptr;
            size = 0;
            allocSize = 0;
        }
        return ec;
    }

    const size_t fileSize = static_cast<size_t>(status.st_size);
    static constexpr size_t MinMmapSize = 16 * 1024;
    static const size_t pageSize = [] {
        long ps = ::sysconf(_SC_PAGESIZE);
        return ps > 0 ? static_cast<size_t>(ps) : size_t(4096);
    }();
    static const size_t minMmapBytes = std::max(MinMmapSize, pageSize);

    // Map non-page-multiple regular files >= max(16 KB, pageSize) via
    // MAP_PRIVATE when files are not marked volatile.
    if (!isVolatile && fileSize >= minMmapBytes && (fileSize % pageSize) != 0) {
        void* mapAddr = ::mmap(nullptr, fileSize, PROT_READ, MAP_PRIVATE, fd, 0);
        if (mapAddr != MAP_FAILED) {
            // Verify kernel-supplied zero-fill past EOF (matches LLVM's
            // MemoryBuffer guard against Linux dirty page-cache tails).
            if (static_cast<const char*>(mapAddr)[fileSize] == '\0') {
                if (::close(fd) < 0) {
                    int closeErrno = errno;
                    ::munmap(mapAddr, fileSize);
                    return std::error_code(closeErrno, std::generic_category());
                }
                size = fileSize;
                allocSize = fileSize;
                isFileMapped = true;
                address = static_cast<const char*>(mapAddr);
                return {};
            }
            ::munmap(mapAddr, fileSize);
        }
    }

    const size_t bufAllocSize = fileSize + 1;
    char* buf = new char[bufAllocSize];
    size_t bytesRead = 0;
    while (bytesRead < fileSize) {
        size_t toRead = std::min(fileSize - bytesRead, size_t(INT32_MAX));
        ssize_t n = ::read(fd, buf + bytesRead, toRead);
        if (n < 0) {
            if (errno == EINTR)
                continue;
            int readErrno = errno;
            delete[] buf;
            ::close(fd);
            return std::error_code(readErrno, std::generic_category());
        }
        if (n == 0)
            break;
        bytesRead += static_cast<size_t>(n);
    }
    if (::close(fd) < 0) {
        int closeErrno = errno;
        delete[] buf;
        return std::error_code(closeErrno, std::generic_category());
    }

    size = bytesRead;
    allocSize = bufAllocSize;
    buf[bytesRead] = '\0';
    address = buf;
    return {};
}

void OS::freeMappedBuffer(const char* address, size_t allocSize, bool isFileMapped) {
    if (!address)
        return;
    if (isFileMapped) {
        if (allocSize > 0)
            ::munmap(const_cast<char*>(address), allocSize);
    }
    else {
        delete[] address;
    }
}

void OS::reclaimPhysicalPages(const char* address, size_t allocSize, bool isFileMapped) {
    if (isFileMapped && address && allocSize > 0) {
        ::madvise(const_cast<char*>(address), allocSize, MADV_DONTNEED);
    }
}

#    endif

std::error_code OS::getFileStatus(const fs::path& path, FileStatus& status) {
    std::string pathStr = getU8Str(path);
    struct stat st;
    if (::stat(pathStr.c_str(), &st) != 0) {
        return std::error_code(errno, std::generic_category());
    }

    status.uniqueId.device = static_cast<uint64_t>(st.st_dev);
    status.uniqueId.inode = static_cast<uint64_t>(st.st_ino);
    status.isDirectory = S_ISDIR(st.st_mode);
    status.isRegular = S_ISREG(st.st_mode);

    if (status.isRegular) {
        status.fileSize = static_cast<size_t>(st.st_size);
    }
    else {
        status.fileSize = 0;
    }

#    if defined(__APPLE__)
    auto sysNs = std::chrono::seconds(st.st_mtimespec.tv_sec) +
                 std::chrono::nanoseconds(st.st_mtimespec.tv_nsec);
#    else
    auto sysNs = std::chrono::seconds(st.st_mtim.tv_sec) +
                 std::chrono::nanoseconds(st.st_mtim.tv_nsec);
#    endif
    status.modTime = sysTimeToFileTime(std::chrono::sys_time<std::chrono::nanoseconds>(sysNs));
    return {};
}

#endif

void OS::writeFile(const fs::path& path, std::string_view contents) {
    if (path == "-") {
        if (!tryOutputCallback(contents, /* isStdout */ true)) {
            std::cout.write(contents.data(), (std::streamsize)contents.size());
            std::cout.flush();
        }
    }
    else {
        std::ofstream file(path);
        file.exceptions(std::ios::failbit | std::ios::badbit);
        file.write(contents.data(), (std::streamsize)contents.size());
        file.flush();
    }
}

void OS::print(std::string_view text) {
    if (tryOutputCallback(text, /* isStdout */ true))
        return;

    fmt::detail::print(stdout, fmt::detail::to_string_view(text));
}

void OS::print(const TextStyle& style, std::string_view text) {
    if (tryOutputCallback(text, /* isStdout */ true))
        return;

    if (showColorsStdout)
        fmt::print(stdout, detail::toFmtTextStyle(style), "{}"sv, text);
    else
        fmt::detail::print(stdout, fmt::detail::to_string_view(text));
}

void OS::printE(std::string_view text) {
    if (tryOutputCallback(text, /* isStdout */ false))
        return;

    fmt::detail::print(stderr, fmt::detail::to_string_view(text));
}

void OS::printE(const TextStyle& style, std::string_view text) {
    if (tryOutputCallback(text, /* isStdout */ false))
        return;

    if (showColorsStderr)
        fmt::print(stderr, detail::toFmtTextStyle(style), "{}"sv, text);
    else
        fmt::detail::print(stderr, fmt::detail::to_string_view(text));
}

void OS::printException(std::string_view format, std::string_view what) {
    printE(fmt::vformat(format, fmt::make_format_args(what)));
}

std::string OS::getEnv(const std::string& name) {
    char* result = getenv(name.c_str());
    if (result)
        return result;
    else
        return {};
}

std::string OS::parseEnvVar(const char*& ptr, const char* end) {
    // Three forms for environment variables to try:
    // $VAR
    // $(VAR)
    // ${VAR}
    char c = *ptr++;
    if (c == '(' || c == '{') {
        char startDelim = c;
        char endDelim = c == '(' ? ')' : '}';
        std::string varName;
        while (ptr != end) {
            c = *ptr++;
            if (c == endDelim)
                return OS::getEnv(varName);

            varName += c;
        }

        // If we reach the end, we didn't find a closing delimiter.
        // Don't try to expand, just return the whole thing we collected.
        return "$"s + startDelim + varName;
    }
    else if (isValidCIdChar(c)) {
        std::string varName;
        varName += c;
        while (ptr != end && isValidCIdChar(*ptr))
            varName += *ptr++;

        return OS::getEnv(varName);
    }
    else {
        // This is not a possible variable name so just return what we have.
        return "$"s + c;
    }
}

void OS::captureOutputStreams(std::string_view text, bool isStdout) {
    std::scoped_lock<std::mutex> lock(captureMutex);
    if (isStdout)
        capturedStdout += text;
    else
        capturedStderr += text;
}

void OS::clearCapturedOutput() {
    std::scoped_lock<std::mutex> lock(captureMutex);
    capturedStdout.clear();
    capturedStderr.clear();
}

void OS::setOutputCallback(std::function<void(std::string_view, bool)> callback) {
    std::shared_ptr<const OutputCallback> ptr;
    if (callback)
        ptr = std::make_shared<const OutputCallback>(std::move(callback));

    std::scoped_lock<std::mutex> lock(outputMutex);
    hasOutputCallback.store(ptr != nullptr, std::memory_order_relaxed);
    outputCallback = std::move(ptr);
}

int OS::getpid() {
#if defined(_WIN32)
    return ::_getpid();
#elif defined(__wasi__)
    // WASI doesn't have a concept of process IDs
    return 1;
#else
    return ::getpid();
#endif
}

uint64_t OS::getPeakMemoryBytes() {
#if defined(_WIN32)
    PROCESS_MEMORY_COUNTERS info;
    if (GetProcessMemoryInfo(GetCurrentProcess(), &info, sizeof(info)))
        return static_cast<uint64_t>(info.PeakWorkingSetSize);
    return 0;
#elif defined(__wasi__)
    return 0;
#elif defined(__APPLE__)
    struct rusage usage;
    if (getrusage(RUSAGE_SELF, &usage) == 0)
        return static_cast<uint64_t>(usage.ru_maxrss);
    return 0;
#else
    // Linux and other POSIX systems: ru_maxrss is in kilobytes
    struct rusage usage;
    if (getrusage(RUSAGE_SELF, &usage) == 0)
        return static_cast<uint64_t>(usage.ru_maxrss) * 1024;
    return 0;
#endif
}

uint32_t OS::getTerminalWidth() {
#if defined(_WIN32)
    auto queryHandle = [](DWORD which) -> uint32_t {
        HANDLE handle = GetStdHandle(which);
        if (handle == INVALID_HANDLE_VALUE || handle == nullptr)
            return 0;

        CONSOLE_SCREEN_BUFFER_INFO csbi;
        if (GetConsoleScreenBufferInfo(handle, &csbi))
            return static_cast<uint32_t>(csbi.srWindow.Right - csbi.srWindow.Left + 1);
        return 0;
    };

    if (uint32_t width = queryHandle(STD_OUTPUT_HANDLE))
        return width;
    return queryHandle(STD_ERROR_HANDLE);
#elif defined(__wasi__)
    // WASI has no concept of a terminal.
    return 0;
#else
    auto queryFd = [](int fd) -> uint32_t {
        struct winsize ws;
        if (::ioctl(fd, TIOCGWINSZ, &ws) == 0 && ws.ws_col > 0)
            return static_cast<uint32_t>(ws.ws_col);
        return 0;
    };

    if (uint32_t width = queryFd(STDOUT_FILENO))
        return width;
    return queryFd(STDERR_FILENO);
#endif
}

} // namespace slang
