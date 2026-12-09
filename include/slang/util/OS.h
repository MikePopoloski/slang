//------------------------------------------------------------------------------
//! @file OS.h
//! @brief Operating system-specific utilities
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <functional>
#include <tuple>

#include "slang/util/Hash.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/SmallVector.h"
#include "slang/util/TextStyle.h"
#include "slang/util/Util.h"

namespace slang {

/// Unique identifier for physical files on disk (device and inode numbers).
struct UniqueID {
    uint64_t device = 0;
    uint64_t inode = 0;

    bool operator==(const UniqueID& rhs) const {
        return device == rhs.device && inode == rhs.inode;
    }
    bool operator!=(const UniqueID& rhs) const { return !(*this == rhs); }
    bool operator<(const UniqueID& rhs) const {
        return std::tie(device, inode) < std::tie(rhs.device, rhs.inode);
    }
};

/// Combined file status retrieved in a single system call.
struct FileStatus {
    UniqueID uniqueId{0, 0};
    std::filesystem::file_time_type modTime{};
    size_t fileSize = 0;
    bool isDirectory = false;
    bool isRegular = false;
};

/// A collection of various OS-specific utility functions.
class SLANG_EXPORT OS {
public:
    /// Does initial one-time setup of OS console.
    static void setupConsole();

    /// Tries to enable color output support for stdout and stderr.
    /// @return true if successful and false otherwise.
    static bool tryEnableColors();

    /// @return true if the given file descriptor supports color text output.
    static bool fileSupportsColors(int fd);

    /// @return true if the given FILE supports color text output.
    static bool fileSupportsColors(FILE* file);

    /// Sets whether color output should be enabled for the print() functions.
    /// This is off by default.
    static void setStdoutColorsEnabled(bool enabled) { showColorsStdout = enabled; }
    static void setStderrColorsEnabled(bool enabled) { showColorsStderr = enabled; }

    /// Reads the entire contents of @a path into @a buffer and appends a
    /// trailing null terminator. If @a path is '-', reads from standard input.
    /// @return std::error_code indicating success or failure.
    static std::error_code readFile(const std::filesystem::path& path, SmallVector<char>& buffer);

    /// Maps or reads @a path into a null-terminated buffer.
    /// When @a isVolatile is false (default), non-WASI POSIX hosts map regular
    /// files at least max(16 KB, OS page size) whose size is not an exact
    /// multiple of the OS page size directly via `MAP_PRIVATE` `mmap` (verifying
    /// a zero byte at `address[size]` before returning) and set @a isFileMapped
    /// to true. When @a isVolatile is true, files are treated as mutable on disk
    /// and read into private `new char[]` heap buffers (`isFileMapped = false`)
    /// to avoid `SIGBUS` or torn reads. Smaller regular files, exact page
    /// multiples, non-regular streams (`!S_ISREG`), stdin (`"-"`), WASI files,
    /// and Windows files also read into `new char[]` heap buffers (`isFileMapped
    /// = false`).
    static std::error_code mapFile(const std::filesystem::path& path, const char*& address,
                                   size_t& size, size_t& allocSize, bool& isFileMapped,
                                   bool isVolatile = false);

    /// Frees a buffer allocated by mapFile.
    static void freeMappedBuffer(const char* address, size_t allocSize, bool isFileMapped);

    /// Advises the OS to reclaim clean physical RAM pages for file-backed
    /// mappings (`madvise(MADV_DONTNEED)` on POSIX when @a isFileMapped is
    /// true) without unmapping virtual addresses. No-op when @a isFileMapped is
    /// false or on Windows.
    static void reclaimPhysicalPages(const char* address, size_t allocSize, bool isFileMapped);

    /// Queries all file status attributes (unique ID, modification time, size,
    /// and type) in a single system call to avoid redundant stat invocations.
    static std::error_code getFileStatus(const std::filesystem::path& path, FileStatus& status);

    /// Writes the given contents to the specified file.
    static void writeFile(const std::filesystem::path& path, std::string_view contents);

    /// Prints text to stdout.
    static void print(std::string_view text);

    /// Prints colored formatted text to stdout.
    static void print(const TextStyle& style, std::string_view text);

    /// Prints formatted text to stderr.
    static void printE(std::string_view text);

    /// Prints colored formatted text to stderr.
    static void printE(const TextStyle& style, std::string_view text);

    /// Formats an exception message and prints it to stderr. @a format is a
    /// format string containing a single `{}` placeholder that is replaced
    /// with @a what.
    static void printException(std::string_view format, std::string_view what);

    static std::string getEnv(const std::string& name);
    static std::string parseEnvVar(const char*& ptr, const char* end);

    static auto captureOutput(
        std::function<void(std::string_view, bool)> callback = captureOutputStreams) {

        clearCapturedOutput();
        setOutputCallback(std::move(callback));
        return ScopeGuard([] { setOutputCallback({}); });
    }

    static inline std::string capturedStdout;
    static inline std::string capturedStderr;

    static int getpid();

    /// Returns the peak memory usage of the current process in bytes,
    /// or 0 if the information is not available on this platform.
    static uint64_t getPeakMemoryBytes();

    /// Returns the width in columns of the terminal attached to the standard
    /// output (or standard error) stream, or 0 if it can't be determined, for
    /// example when the output is redirected to a file or pipe.
    static uint32_t getTerminalWidth();

private:
    OS() = default;

    // Default callback to record outputs
    static void captureOutputStreams(std::string_view text, bool isStdout);

    static void clearCapturedOutput();
    static void setOutputCallback(std::function<void(std::string_view, bool)> callback);

    // These are atomic because multiple Drivers on different threads may set them.
    static inline std::atomic<bool> showColorsStdout = false;
    static inline std::atomic<bool> showColorsStderr = false;
};

template<>
struct hash<UniqueID> {
    using is_avalanching = void;
    size_t operator()(const UniqueID& id) const noexcept {
        size_t seed = 0;
        hash_combine(seed, id.device, id.inode);
        return seed;
    }
};

} // namespace slang

namespace std {
template<>
struct hash<slang::UniqueID> {
    size_t operator()(const slang::UniqueID& id) const noexcept {
        return slang::hash<slang::UniqueID>{}(id);
    }
};
} // namespace std
