//------------------------------------------------------------------------------
//! @file OS.h
//! @brief Operating system-specific utilities
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <atomic>
#include <compare>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <functional>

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

    constexpr auto operator<=>(const UniqueID&) const noexcept = default;
};

/// Combined file metadata returned by `OS::getFileStatus()`.
struct FileStatus {
    UniqueID uniqueId{0, 0};
    std::filesystem::file_time_type modTime{};
    /// File size in bytes for regular files; 0 for directories and non-regular files.
    uint64_t fileSize = 0;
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

    /// Reads the contents of @a path into @a buffer and appends a null terminator.
    /// Reads from standard input if @a path is `"-"`.
    ///
    /// @return An error code on failure, or a default-constructed code on success.
    static std::error_code readFile(const std::filesystem::path& path, SmallVector<char>& buffer);

    /// Maps or reads @a path into a null-terminated buffer.
    ///
    /// Resets @a address, @a size, @a allocSize, and @a isFileMapped on entry, so failed
    /// calls always leave them cleared. On supported POSIX hosts, eligible regular files
    /// may be memory-mapped read-only rather than copied into heap memory. The caller must
    /// release the returned buffer via `freeMappedBuffer()`.
    ///
    /// @param path File path to open, or `"-"` for standard input.
    /// @param address Receives the start of the null-terminated buffer.
    /// @param size Receives the logical byte length, excluding the null terminator.
    /// @param allocSize Receives the underlying allocation size to pass to `freeMappedBuffer()`.
    /// @param isFileMapped Receives true if @a address is file-backed (mmap), false if
    ///                     heap-allocated.
    /// @param isVolatile If true, forces a private heap copy to avoid SIGBUS or torn reads when
    ///                   the file may be modified on disk while live.
    /// @return An error code on failure, or a default-constructed code on success.
    static std::error_code mapFile(const std::filesystem::path& path, const char*& address,
                                   size_t& size, size_t& allocSize, bool& isFileMapped,
                                   bool isVolatile = false);

    /// Releases a buffer returned by `mapFile()`.
    ///
    /// @note @a address, @a allocSize, and @a isFileMapped must match the outputs from `mapFile()`.
    ///       Passing a null @a address is a safe no-op; when @a address is non-null and
    ///       @a isFileMapped is true, @a allocSize must be non-zero.
    static void freeMappedBuffer(const char* address, size_t allocSize, bool isFileMapped);

    /// Advises the OS to reclaim clean physical pages backing a file-mapped buffer
    /// while keeping its virtual address range valid.
    ///
    /// @note No-op for heap-allocated buffers (`isFileMapped == false`) or unsupported platforms.
    ///       When @a isFileMapped is true, @a address must be non-null and @a allocSize must be
    ///       non-zero.
    static void reclaimPhysicalPages(const char* address, size_t allocSize, bool isFileMapped);

    /// Retrieves file metadata for @a path into @a status, following symlinks.
    ///
    /// Resets @a status on entry. Non-regular entries (directories, pipes, devices) report
    /// `isRegular == false` and `fileSize == 0`.
    ///
    /// - **POSIX / WASI:** Uses a single `stat()` call (retrying on `EINTR`) to populate
    ///   all fields including `UniqueID`.
    /// - **Windows:** Opens a metadata-only handle (`CreateFileW(..., 0, ...)`) and queries
    ///   `GetFileInformationByHandle` (matching LLVM/Clang) to populate `UniqueID`.
    ///   - Non-disk handles (pipes, console, devices) cannot be queried via
    ///     `GetFileInformationByHandle` and report a `{0, 0}` `UniqueID`.
    ///
    /// @param path The filesystem path to query.
    /// @param status Output structure populated with file metadata.
    /// @return An error code if the path cannot be queried, or an empty error_code on success.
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
