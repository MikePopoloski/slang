//------------------------------------------------------------------------------
//! @file Path.cpp
//! @brief Path utilities and identifiers implementation
//
// SPDX-FileCopyrightText: Alex Carlson
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/text/Path.h"

#include <cctype>
#include <cstring>
#include <string>
#include <string_view>
#include <utility>

#include "slang/util/SmallVector.h"
#include "slang/util/Util.h"

namespace slang {

namespace {

bool isPathSeparator(char c, bool windowsPaths) {
    return c == '/' || (windowsPaths && c == '\\');
}

std::string_view pathSeparators(bool windowsPaths) {
    return windowsPaths ? std::string_view("/\\") : std::string_view("/");
}

bool hasDrivePrefix(std::string_view p) {
    return p.size() >= 2 && p[1] == ':' && std::isalpha(static_cast<unsigned char>(p[0]));
}

} // namespace

std::pair<std::string_view, std::string_view> split(std::string_view path, bool windowsPaths) {
    size_t idx = path.find_last_of(pathSeparators(windowsPaths));
    if (idx == std::string_view::npos)
        return {std::string_view(), path};

    // Root directory edge case: "/file.sv" -> dir = "/", filename = "file.sv"
    if (idx == 0)
        return {path.substr(0, 1), path.substr(1)};

    // Windows drive root edge case: "C:\file.sv" -> dir = "C:\", filename =
    // "file.sv"
    if (windowsPaths && idx == 2 && hasDrivePrefix(path)) {
        return {path.substr(0, 3), path.substr(3)};
    }

    // Standard case: "foo/bar/file.sv" -> dir = "foo/bar", filename = "file.sv"
    return {path.substr(0, idx), path.substr(idx + 1)};
}

std::string join(std::string_view dirPath, std::string_view relPath, bool windowsPaths) {
    if (isAbsolute(relPath, windowsPaths) || dirPath.empty()) {
        return std::string(relPath);
    }
    if (relPath.empty()) {
        return std::string(dirPath);
    }

    if (windowsPaths && hasDrivePrefix(relPath)) {
        if (hasDrivePrefix(dirPath) && std::tolower(static_cast<unsigned char>(dirPath[0])) ==
                                           std::tolower(static_cast<unsigned char>(relPath[0]))) {
            relPath.remove_prefix(2);
            if (relPath.empty()) {
                return std::string(dirPath);
            }
        }
        else {
            return std::string(relPath);
        }
    }

    const bool isDriveRelativePrefix = windowsPaths && dirPath.size() == 2 &&
                                       hasDrivePrefix(dirPath);
    const bool needsSep = !isPathSeparator(dirPath.back(), windowsPaths) && !isDriveRelativePrefix;
    std::string result;
    result.reserve(dirPath.size() + (needsSep ? 1 : 0) + relPath.size());
    result.append(dirPath);
    if (needsSep) {
        result.push_back('/');
    }
    result.append(relPath);
    return result;
}

bool isAbsolute(std::string_view p, bool windowsPaths) {
    if (p.empty())
        return false;
    if (windowsPaths) {
        if (hasDrivePrefix(p)) {
            return p.size() >= 3 && isPathSeparator(p[2], true);
        }
        return isPathSeparator(p[0], true);
    }
    return p[0] == '/';
}

void removeDotPaths(char* path, size_t& len, bool removeDotDot, bool windowsPaths) {
    if (len == 0)
        return;

    std::string_view remaining(path, len);
    std::string_view drivePrefix;
    bool isUnc = false;
    bool hasRootDir = false;

    if (windowsPaths && hasDrivePrefix(remaining)) {
        drivePrefix = remaining.substr(0, 2);
        remaining.remove_prefix(2);
        if (!remaining.empty() && isPathSeparator(remaining[0], true)) {
            hasRootDir = true;
            while (!remaining.empty() && isPathSeparator(remaining[0], true)) {
                remaining.remove_prefix(1);
            }
        }
    }
    else if (windowsPaths && remaining.size() >= 2 && isPathSeparator(remaining[0], true) &&
             isPathSeparator(remaining[1], true) &&
             (remaining.size() == 2 || !isPathSeparator(remaining[2], true))) {
        isUnc = true;
        hasRootDir = true;
        while (!remaining.empty() && isPathSeparator(remaining[0], true)) {
            remaining.remove_prefix(1);
        }
    }
    else if (!remaining.empty() && isPathSeparator(remaining[0], windowsPaths)) {
        hasRootDir = true;
        while (!remaining.empty() && isPathSeparator(remaining[0], windowsPaths)) {
            remaining.remove_prefix(1);
        }
    }

    const bool absolute = hasRootDir;
    const size_t minPopDepth = isUnc ? 2 : 0;
    const std::string_view seps = pathSeparators(windowsPaths);

    SmallVector<std::string_view, 16> components;
    while (!remaining.empty()) {
        size_t nextSlash = remaining.find_first_of(seps);
        std::string_view component = (nextSlash == std::string_view::npos)
                                         ? remaining
                                         : remaining.substr(0, nextSlash);
        if (nextSlash == std::string_view::npos)
            remaining = {};
        else
            remaining.remove_prefix(nextSlash + 1);

        if (component.empty() || component == ".") {
            continue;
        }
        else if (removeDotDot && component == "..") {
            if (components.size() > minPopDepth && components.back() != "..") {
                components.pop_back();
            }
            else if (!absolute) {
                components.push_back(component);
            }
        }
        else {
            components.push_back(component);
        }
    }

    char* dst = path;
    if (!drivePrefix.empty()) {
        std::memmove(dst, drivePrefix.data(), drivePrefix.size());
        dst += drivePrefix.size();
    }
    if (isUnc) {
        *dst++ = '/';
        *dst++ = '/';
    }
    else if (hasRootDir) {
        *dst++ = '/';
    }

    if (!components.empty()) {
        for (size_t i = 0; i < components.size(); ++i) {
            if (i > 0) {
                *dst++ = '/';
            }
            std::memmove(dst, components[i].data(), components[i].size());
            dst += components[i].size();
        }
    }
    else if (drivePrefix.empty() && !hasRootDir) {
        *dst++ = '.';
    }

    *dst = '\0';
    len = static_cast<size_t>(dst - path);
}

void removeDotPaths(std::string& path, bool removeDotDot, bool windowsPaths) {
    size_t len = path.size();
    removeDotPaths(path.data(), len, removeDotDot, windowsPaths);
    path.resize(len);
}

std::string_view getFirstPathComponent(std::string_view path, bool windowsPaths) {
    if (path.empty())
        return path;
    if (windowsPaths) {
        if (hasDrivePrefix(path)) {
            if (path.size() >= 3 && isPathSeparator(path[2], true)) {
                return path.substr(0, 3);
            }
            return path.substr(0, 2);
        }
        if (isPathSeparator(path[0], true))
            return path.substr(0, 1);
    }
    else {
        if (path[0] == '/')
            return path.substr(0, 1);
    }
    size_t idx = path.find_first_of(pathSeparators(windowsPaths));
    if (idx == std::string_view::npos)
        return path;
    return path.substr(0, idx);
}

} // namespace slang
