//------------------------------------------------------------------------------
// Path.cpp
// Path utilities and identifiers implementation
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/text/Path.h"

#include <expected.hpp>
#include <filesystem>
#include <functional>
#include <string>
#include <string_view>
#include <system_error>

#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

namespace slang {

namespace {

#if defined(_WIN32)
constexpr std::string_view PathSeparators = "/\\";

constexpr bool isPathSeparator(char c) {
    return c == '/' || c == '\\';
}

constexpr bool isAsciiAlpha(char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

constexpr bool hasDrivePrefix(std::string_view p) {
    return p.size() >= 2 && p[1] == ':' && isAsciiAlpha(p[0]);
}

bool sameWindowsRootName(const std::filesystem::path& a, const std::filesystem::path& b) {
    using CharT = std::filesystem::path::value_type;
    auto normalize = [](CharT ch) -> CharT {
        if (ch == CharT('/'))
            return CharT('\\');
        if (ch >= CharT('A') && ch <= CharT('Z')) {
            return static_cast<CharT>(ch - CharT('A') + CharT('a'));
        }
        return ch;
    };
    const auto rootA = a.root_name();
    const auto rootB = b.root_name();
    const auto& ra = rootA.native();
    const auto& rb = rootB.native();
    if (ra.size() != rb.size())
        return false;
    for (size_t i = 0; i < ra.size(); ++i) {
        if (normalize(ra[i]) != normalize(rb[i]))
            return false;
    }
    return true;
}
#else
constexpr std::string_view PathSeparators = "/";
#endif

} // namespace

void joinPathInto(std::string_view dirPath, std::string_view relPath, SmallVectorBase<char>& out) {
#if SLANG_ASSERT_ENABLED
    // Verify neither input aliases out's storage before clear()/reserve() invalidates it.
    auto overlapsOut = [&](std::string_view sv) {
        if (sv.empty() || out.capacity() == 0)
            return false;
        std::less<const char*> lt;
        const char* outBegin = out.data();
        const char* outEnd = outBegin + out.capacity();
        const char* svBegin = sv.data();
        const char* svEnd = svBegin + sv.size();
        return lt(svBegin, outEnd) && lt(outBegin, svEnd);
    };
    SLANG_ASSERT(!overlapsOut(dirPath) && !overlapsOut(relPath));
#endif

    out.clear();
    if (dirPath.empty()) {
        out.append(relPath.begin(), relPath.end());
        return;
    }
    if (relPath.empty()) {
        out.append(dirPath.begin(), dirPath.end());
        return;
    }

    if (isAbsolutePath(relPath)) {
        out.append(relPath.begin(), relPath.end());
        return;
    }

#if defined(_WIN32)
    std::string joined = getU8Str(std::filesystem::path(dirPath) / std::filesystem::path(relPath));
    out.append(joined.begin(), joined.end());
#else
    const bool needsSep = dirPath.back() != '/';
    out.reserve(dirPath.size() + (needsSep ? 1 : 0) + relPath.size());
    out.append(dirPath.begin(), dirPath.end());
    if (needsSep) {
        out.push_back('/');
    }
    out.append(relPath.begin(), relPath.end());
#endif
}

bool isAbsolutePath(std::string_view p) {
    if (p.empty())
        return false;

#if defined(_WIN32)
    if (hasDrivePrefix(p)) {
        return p.size() >= 3 && isPathSeparator(p[2]);
    }
    // UNC (\\server\share, //server/share), verbatim (\\?\...), and device (\\.\...) paths.
    if (p.size() >= 4 && isPathSeparator(p[0]) && isPathSeparator(p[1]) && !isPathSeparator(p[2])) {
        return p.find_first_of(PathSeparators, 3) != std::string_view::npos;
    }
    return false;
#else
    return p[0] == '/';
#endif
}

std::string_view getFirstPathComponent(std::string_view path) {
    if (path.empty())
        return path;

#if defined(_WIN32)
    if (hasDrivePrefix(path)) {
        if (path.size() >= 3 && isPathSeparator(path[2])) {
            return path.substr(0, 3);
        }
        return path.substr(0, 2);
    }

    if (path.size() >= 2 && isPathSeparator(path[0]) && isPathSeparator(path[1]) &&
        (path.size() == 2 || !isPathSeparator(path[2]))) {
        return path.substr(0, 2);
    }

    if (isPathSeparator(path[0]))
        return path.substr(0, 1);
#else
    if (path[0] == '/')
        return path.substr(0, 1);
#endif

    size_t idx = path.find_first_of(PathSeparators);
    if (idx == std::string_view::npos)
        return path;

    return path.substr(0, idx);
}

std::string_view stripTrailingPathSeparators(std::string_view path) {
#if defined(_WIN32)
    // Preserve exact two-slash UNC prefixes (`//` or `\\`) without letting non-UNC
    // multi-slash roots (`///`) stop at length 2 and turn into a UNC prefix.
    const bool hasUncPrefix = path.size() >= 2 && isPathSeparator(path[0]) &&
                              isPathSeparator(path[1]) &&
                              (path.size() == 2 || !isPathSeparator(path[2]));
    auto isVerbatimOrDevicePrefix = [](std::string_view p) {
        return p.size() >= 4 && isPathSeparator(p[0]) && isPathSeparator(p[1]) &&
               (p[2] == '?' || p[2] == '.') && isPathSeparator(p[3]);
    };
    while (path.size() > 1 && isPathSeparator(path.back())) {
        if (hasUncPrefix && path.size() == 2)
            break;
        if (path.size() == 3 && hasDrivePrefix(path))
            break;
        if (path.size() == 4 && isVerbatimOrDevicePrefix(path))
            break;
        if (path.size() == 7 && isVerbatimOrDevicePrefix(path) && hasDrivePrefix(path.substr(4)))
            break;
        path.remove_suffix(1);
    }
#else
    while (path.size() > 1 && path.back() == '/') {
        path.remove_suffix(1);
    }
#endif
    return path;
}

std::filesystem::path removeSingleDots(const std::filesystem::path& path) {
    std::filesystem::path result;
    if (path.has_root_name()) {
        result = path.root_name();
        result.make_preferred();
    }
    if (path.has_root_directory())
        result += std::filesystem::path::preferred_separator;
    for (const auto& part : path.relative_path()) {
        if (part == "." || part.empty())
            continue;
        result /= part;
    }
    if (result.empty() && !path.empty())
        return std::filesystem::path(".");
    return result;
}

nonstd::expected<std::string, std::error_code> canonicalizePath(const std::filesystem::path& path) {
    if (path.empty())
        return nonstd::make_unexpected(std::make_error_code(std::errc::invalid_argument));

    std::error_code ec;
    auto canon = std::filesystem::weakly_canonical(path, ec);
    if (ec)
        return nonstd::make_unexpected(ec);
#if defined(_WIN32)
    // Preserve subst drive roots when canonicalization changes root_name()
    // (matches Clang FileManager::getCanonicalName).
    std::error_code absEc;
    auto absPath = std::filesystem::absolute(path, absEc);
    if (!absEc && !sameWindowsRootName(canon, absPath)) {
        canon = absPath.lexically_normal();
    }
#endif
    return getU8Str(canon);
}

} // namespace slang
