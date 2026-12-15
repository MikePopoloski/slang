//------------------------------------------------------------------------------
// SourceManager.cpp
// Source file management
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/text/SourceManager.h"

#include "FileManager.h"
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <expected.hpp>
#include <filesystem>
#include <memory>
#include <mutex>
#include <optional>
#include <shared_mutex>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

#include "slang/diagnostics/Diagnostics.h"
#include "slang/text/CharInfo.h"
#include "slang/text/ContentCache.h"
#include "slang/text/FileEntry.h"
#include "slang/text/Glob.h"
#include "slang/text/Path.h"
#include "slang/text/SourceLocation.h"
#include "slang/util/SmallMap.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

namespace fs = std::filesystem;

namespace slang {

SourceManager::SourceManager() : fileManager(std::make_unique<FileManager>()) {
    // add a dummy entry to the start of the directory list so that our file IDs line up
    FileInfo file;
    bufferEntries.emplace_back(std::move(file));
}

SourceManager::~SourceManager() = default;

const std::filesystem::path& SourceManager::getWorkingDirectory() const {
    return fileManager->getWorkingDirectory();
}

namespace {

// Returns a view including the trailing null terminator that Lexer requires
// inside SourceBuffer::data. Safe because MemoryBuffer guarantees a '\0' byte
// immediately past getBufferSize().
std::string_view getNullTerminatedText(FileEntryRef file) {
    SLANG_ASSERT(file && file.isOpen());
    const ContentCache* cache = file->getContentCache();
    return {cache->buffer->getBufferStart(), cache->buffer->getBufferSize() + 1};
}

} // namespace

std::error_code SourceManager::addSystemDirectories(std::string_view pattern,
                                                    const fs::path& basePath) {
    SmallVector<fs::path> dirs;
    std::error_code ec;
    svGlob(basePath, pattern, GlobMode::Directories, dirs, /* expandEnvVars */ false, ec);

    if (!dirs.empty()) {
        // Note: locking the separate mutex for include dirs here.
        std::unique_lock<std::shared_mutex> lock(includeDirMutex);
        systemDirectories.insert(systemDirectories.end(), dirs.begin(), dirs.end());
    }
    return ec;
}

std::error_code SourceManager::addUserDirectories(std::string_view pattern,
                                                  const fs::path& basePath) {
    SmallVector<fs::path> dirs;
    std::error_code ec;
    svGlob(basePath, pattern, GlobMode::Directories, dirs, /* expandEnvVars */ false, ec);

    if (!dirs.empty()) {
        // Note: locking the separate mutex for include dirs here.
        std::unique_lock<std::shared_mutex> lock(includeDirMutex);
        userDirectories.insert(userDirectories.end(), dirs.begin(), dirs.end());
    }
    return ec;
}

size_t SourceManager::getLineNumber(SourceLocation location) const {
    SourceLocation fileLocation = getFullyExpandedLoc(location);
    size_t rawLineNumber = getRawLineNumber(fileLocation);
    if (rawLineNumber == 0)
        return 0;

    auto info = getFileInfo(fileLocation.buffer());
    SLANG_ASSERT(info);
    if (!info->lineDirectives)
        return rawLineNumber;

    auto lineDirective = info->getPreviousLineDirective(rawLineNumber);
    if (!lineDirective)
        return rawLineNumber;

    return lineDirective->lineOfDirective + (rawLineNumber - lineDirective->lineInFile) - 1;
}

size_t SourceManager::getColumnNumber(SourceLocation location) const {
    auto info = getFileInfo(location.buffer());
    if (!info)
        return 0;

    // walk backward to find start of line
    auto buffer = info->file.getBufferView();
    size_t lineStart = location.offset();
    SLANG_ASSERT(lineStart <= buffer.size());
    while (lineStart > 0 && buffer[lineStart - 1] != '\n' && buffer[lineStart - 1] != '\r')
        lineStart--;

    return location.offset() - lineStart + 1;
}

size_t SourceManager::getDisplayColumnNumber(SourceLocation location) const {
    auto info = getFileInfo(location.buffer());
    if (!info)
        return 0;

    // walk backward to find start of line
    auto buffer = info->file.getBufferView();
    const size_t targetOffset = location.offset();
    size_t byteOffset = targetOffset;
    SLANG_ASSERT(byteOffset <= buffer.size());
    while (byteOffset > 0 && buffer[byteOffset - 1] != '\n' && buffer[byteOffset - 1] != '\r')
        byteOffset--;

    // Calculate display column by walking forward from line start
    size_t displayColumn = 0;
    while (byteOffset < targetOffset) {
        if (buffer[byteOffset] == '\t') {
            // Expand tab to next 8-column boundary
            displayColumn = (displayColumn / 8 + 1) * 8;
            byteOffset++;
        }
        else {
            // Try to decode UTF-8 character
            const auto data = buffer.data() + byteOffset;
            int error;
            uint32_t codepoint;
            int unused;

            if (byteOffset + 4 <= buffer.size()) {
                auto next = utf8Decode(data, &codepoint, &error, unused);
                byteOffset += size_t(next - data);
            }
            else {
                char buf[4] = {};
                auto spaceLeft = buffer.size() - byteOffset;
                memcpy(buf, data, spaceLeft);

                auto next = utf8Decode(buf, &codepoint, &error, unused);
                byteOffset += std::min(size_t(next - buf), spaceLeft);
            }

            if (!error && isPrintableUnicode(codepoint))
                displayColumn += size_t(charWidthUnicode(codepoint));
            else
                displayColumn++;
        }
    }

    return displayColumn + 1; // +1 for 1-based column numbering
}

std::string_view SourceManager::getFileName(SourceLocation location) const {
    SourceLocation fileLocation = getFullyExpandedLoc(location);
    auto info = getFileInfo(fileLocation.buffer());
    if (!info)
        return "";

    if (info->lineDirectives) {
        size_t rawLine = getRawLineNumber(fileLocation);
        if (auto lineDirective = info->getPreviousLineDirective(rawLine)) {
            return lineDirective->displayNameID
                       ? fileManager->getInternedPath(lineDirective->displayNameID)
                       : ""sv;
        }
    }

    return disableProximatePaths ? info->file.getPath() : getProximatePath(info->file);
}

std::string_view SourceManager::getRawFileName(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return "";

    return disableProximatePaths ? info->file.getPath() : getProximatePath(info->file);
}

std::string_view SourceManager::getProximatePath(FileEntryRef file) const {
    std::string_view fileEntryPath = file.getPath();

    // fileEntryPath is already interned in fileManager, so lookupPathID()
    // resolves its PathID via the lock-free TLS/lookup fast path.
    PathID pathID = fileManager->lookupPathID(fileEntryPath);
    SLANG_ASSERT(pathID);

    // PathID(0) is reserved as invalid, so valid IDs map to 0-based cache slots.
    const size_t cacheIdx = pathID.getId() - 1;
    if (const auto* cached = lazyProximatePathCache.find(cacheIdx)) {
        return *cached;
    }

    // Clean redundant '.' segments and make absolute paths CWD-proximate once
    // per unique PathID without filesystem syscalls, preserving '..' components
    // so '<symlink>/..' paths remain valid on POSIX (matching Clang); intern
    // the result so the returned string_view lives for the lifetime of fileManager.
    fs::path normalized = removeSingleDots(fs::path(fileEntryPath));
    const auto& cwd = fileManager->getWorkingDirectory();
    std::string result = (isAbsolutePath(fileEntryPath) && !cwd.empty())
                             ? getU8Str(normalized.lexically_proximate(cwd))
                             : getU8Str(normalized);
    result.resize(stripTrailingPathSeparators(result).size());
    SLANG_ASSERT(!result.empty());
    std::string_view interned = (result == fileEntryPath) ? fileEntryPath
                                                          : fileManager->getInternedPath(result);
    return lazyProximatePathCache.emplace(cacheIdx, interned);
}

fs::path SourceManager::getFullPath(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return {};

    std::string_view path = disableProximatePaths ? info->file.getPath()
                                                  : fileManager->getCanonicalPath(info->file);
    return fs::path(path);
}

std::string SourceManager::getPathForFileMacro(SourceLocation location) const {
    SourceLocation fileLocation = getFullyExpandedLoc(location);
    auto info = getFileInfo(fileLocation.buffer());
    if (!info)
        return "";

    if (info->lineDirectives) {
        size_t rawLine = getRawLineNumber(fileLocation);
        if (auto lineDirective = info->getPreviousLineDirective(rawLine)) {
            std::string_view displayName = lineDirective->displayNameID
                                               ? fileManager->getInternedPath(
                                                     lineDirective->displayNameID)
                                               : ""sv;
            if (macroPrefixMappings.empty())
                return std::string(displayName);

            std::string_view writtenName = lineDirective->writtenNameID
                                               ? fileManager->getInternedPath(
                                                     lineDirective->writtenNameID)
                                               : ""sv;
            return applyMacroPrefixMappings(fs::path(writtenName).lexically_normal(), displayName);
        }
    }

    std::string_view displayName = disableProximatePaths ? info->file.getPath()
                                                         : getProximatePath(info->file);
    if (macroPrefixMappings.empty())
        return std::string(displayName);

    std::string_view matchTarget = disableProximatePaths
                                       ? info->file.getPath()
                                       : fileManager->getCanonicalPath(info->file);
    return applyMacroPrefixMappings(fs::path(matchTarget), displayName);
}

FileEntryRef SourceManager::getFileEntryRefForID(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return {};

    return info->file;
}

SourceLocation SourceManager::getIncludedFrom(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return SourceLocation();

    return info->includedFrom;
}

const SourceLibrary* SourceManager::getLibraryFor(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return nullptr;

    return info->library;
}

SourceManager::BufferKind SourceManager::getBufferKind(BufferID buffer) const {
    if (!buffer)
        return BufferKind::Unknown;

    if (const SLocEntry* entry = bufferEntries.find(buffer.getId())) {
        if (auto exp = std::get_if<ExpansionInfo>(entry))
            return exp->isMacroArg ? BufferKind::MacroArg : BufferKind::Macro;

        return std::get<FileInfo>(*entry).bufferKind.load(std::memory_order_relaxed);
    }

    return BufferKind::Unknown;
}

void SourceManager::setBufferKind(BufferID buffer, BufferKind kind) {
    if (auto info = getFileInfo(buffer))
        info->bufferKind.store(kind, std::memory_order_relaxed);
}

std::string_view SourceManager::getMacroName(SourceLocation location) const {
    while (isMacroArgLoc(location))
        location = getExpansionRange(location).start();

    auto buffer = location.buffer();
    if (!buffer)
        return {};

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    auto info = std::get_if<ExpansionInfo>(entry);
    if (!info)
        return {};

    return info->macroName;
}

bool SourceManager::isFileLoc(SourceLocation location) const {
    if (location.buffer() == SourceLocation::NoLocation.buffer())
        return false;

    return getFileInfo(location.buffer()) != nullptr;
}

bool SourceManager::isMacroLoc(SourceLocation location) const {
    if (location.buffer() == SourceLocation::NoLocation.buffer())
        return false;

    auto buffer = location.buffer();
    if (!buffer)
        return false;

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    return std::get_if<ExpansionInfo>(entry) != nullptr;
}

bool SourceManager::isMacroArgLoc(SourceLocation location) const {
    if (location.buffer() == SourceLocation::NoLocation.buffer())
        return false;

    auto buffer = location.buffer();
    if (!buffer)
        return false;

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    auto info = std::get_if<ExpansionInfo>(entry);
    return info && info->isMacroArg;
}

bool SourceManager::isIncludedFileLoc(SourceLocation location) const {
    if (location.buffer() == SourceLocation::NoLocation.buffer())
        return false;

    auto buffer = location.buffer();
    if (!buffer)
        return false;

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    // Enforce valid-BufferID precondition in debug builds while avoiding null
    // dereference in release builds (matching isMacroLoc/isMacroArgLoc).
    SLANG_ASSERT(entry);
    if (!entry)
        return false;

    if (auto info = std::get_if<ExpansionInfo>(entry))
        return isIncludedFileLoc(info->expansionRange.start());

    return std::get<FileInfo>(*entry).includedFrom.valid();
}

bool SourceManager::isPreprocessedLoc(SourceLocation location) const {
    return isMacroLoc(location) || isIncludedFileLoc(location);
}

std::optional<bool> SourceManager::isBeforeInCompilationUnit(SourceLocation left,
                                                             SourceLocation right) const {
    // Locations not backed by a buffer (e.g. compiler-generated symbols) can't be ordered.
    if (!left || !right || left == SourceLocation::NoLocation ||
        right == SourceLocation::NoLocation) {
        return std::nullopt;
    }

    // Simple check: if they're in the same buffer, just do an easy compare
    if (left.buffer() == right.buffer())
        return left.offset() < right.offset();

    auto moveUp = [this](SourceLocation& sl) {
        if (sl && !isFileLoc(sl))
            sl = getExpansionLoc(sl);
        else {
            SourceLocation included = getIncludedFrom(sl.buffer());
            if (!included)
                return true;
            sl = included;
        }
        return false;
    };

    // Otherwise we have to build the full include / expansion chain and compare.
    SmallMap<BufferID, size_t, 16> leftChain;
    do {
        leftChain.emplace(left.buffer(), left.offset());
    } while (left.buffer() != right.buffer() && !moveUp(left));

    SmallMap<BufferID, size_t, 16>::iterator it;
    while ((it = leftChain.find(right.buffer())) == leftChain.end()) {
        if (moveUp(right))
            break;
    }

    if (it != leftChain.end())
        left = SourceLocation(it->first, it->second);

    // At this point, we either have a nearest common ancestor, or the two
    // locations are simply in totally different compilation units.
    if (left.buffer() == right.buffer())
        return left.offset() < right.offset();

    return std::nullopt;
}

SourceLocation SourceManager::getExpansionLoc(SourceLocation location) const {
    return getExpansionRange(location).start();
}

SourceRange SourceManager::getExpansionRange(SourceLocation location) const {
    auto buffer = location.buffer();
    if (!buffer)
        return SourceRange();

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    return std::get<ExpansionInfo>(*entry).expansionRange;
}

SourceLocation SourceManager::getOriginalLoc(SourceLocation location) const {
    auto buffer = location.buffer();
    if (!buffer)
        return SourceLocation();

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    return std::get<ExpansionInfo>(*entry).originalLoc + location.offset();
}

SourceLocation SourceManager::getFullyOriginalLoc(SourceLocation location) const {
    while (isMacroLoc(location))
        location = getOriginalLoc(location);
    return location;
}

SourceRange SourceManager::getFullyOriginalRange(SourceRange range) const {
    SourceLocation start(getFullyOriginalLoc(range.start()));
    SourceLocation end(getFullyOriginalLoc(range.end()));
    return SourceRange(start, end);
}

SourceLocation SourceManager::getFullyExpandedLoc(SourceLocation location) const {
    while (isMacroLoc(location))
        location = getExpansionRange(location).start();
    return location;
}

SourceRange SourceManager::getFullyExpandedRange(SourceRange range) const {
    SourceLocation start = getFullyExpandedLoc(range.start());
    SourceLocation end = range.end();
    while (isMacroLoc(end))
        end = getExpansionRange(end).end();

    return SourceRange(start, end);
}

SourceLocation SourceManager::getMacroCallerLoc(SourceLocation location) const {
    if (!isMacroLoc(location))
        return location;

    if (isMacroArgLoc(location))
        return getOriginalLoc(location);

    return getExpansionRange(location).start();
}

SourceLocation SourceManager::getFileLoc(SourceLocation location) const {
    while (isMacroLoc(location))
        location = getMacroCallerLoc(location);
    return location;
}

std::string_view SourceManager::getSourceText(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return "";

    return getNullTerminatedText(info->file);
}

std::string_view SourceManager::getSourceLine(SourceLocation location) const {
    std::string_view text = getSourceText(location.buffer());
    if (text.empty())
        return {};

    // Buffers always carry a trailing '\0' sentinel (see assignText); drop it
    // so callers never see it as part of the line.
    size_t end = text.size() - 1;

    size_t offset = location.offset();
    if (offset > end)
        offset = end;

    size_t lineStart = offset;
    while (lineStart > 0 && text[lineStart - 1] != '\n')
        lineStart--;

    size_t lineEnd = offset;
    while (lineEnd < end && text[lineEnd] != '\n' && text[lineEnd] != '\r')
        lineEnd++;

    return text.substr(lineStart, lineEnd - lineStart);
}

uint64_t SourceManager::getSortKey(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info || info->sortKey == UINT32_MAX)
        return uint64_t(buffer.getId()) << 32;

    return info->sortKey;
}

SourceLocation SourceManager::createExpansionLoc(SourceLocation originalLoc,
                                                 SourceRange expansionRange, bool isMacroArg) {
    auto [idx, _] = bufferEntries.emplace_back_indexed(
        ExpansionInfo(originalLoc, expansionRange, isMacroArg));
    return SourceLocation(BufferID(static_cast<uint32_t>(idx), ""sv), 0);
}

SourceLocation SourceManager::createExpansionLoc(SourceLocation originalLoc,
                                                 SourceRange expansionRange,
                                                 std::string_view macroName) {
    auto [idx, _] = bufferEntries.emplace_back_indexed(
        ExpansionInfo(originalLoc, expansionRange, macroName));
    return SourceLocation(BufferID(static_cast<uint32_t>(idx), macroName), 0);
}

static FileEntryRef createVirtualFileEntry(FileManager& fileManager,
                                           std::atomic<uint32_t>& unnamedBufferCount,
                                           std::string_view path, std::string_view text) {
    std::string temp;
    if (path.empty()) {
        using namespace std::literals;
        temp = "<unnamed_buffer"s + std::to_string(unnamedBufferCount++) + ">"s;
        path = temp;
    }

    // FileManager::createVirtualFile() checks seenEntries before allocating a
    // buffer and returns std::errc::file_exists on duplicate or racing paths.
    auto refRes = fileManager.createVirtualFile(path, text);
    if (!refRes.has_value()) {
        // Non-empty virtual paths can only fail creation on a duplicate path collision.
        SLANG_ASSERT(refRes.error() == std::errc::file_exists);
        SLANG_THROW(std::runtime_error("Buffer with the given path has already been "
                                       "assigned to the source manager"));
    }

    return *refRes;
}

SourceBuffer SourceManager::assignText(std::string_view text, SourceLocation includedFrom,
                                       const SourceLibrary* library) {
    return assignText(""sv, text, includedFrom, library);
}

SourceBuffer SourceManager::assignText(std::string_view path, std::string_view text,
                                       SourceLocation includedFrom, const SourceLibrary* library) {
    auto fileRef = createVirtualFileEntry(*fileManager, unnamedBufferCount, path, text);
    return createBuffer(fileRef, includedFrom, library, UINT32_MAX);
}

SourceBuffer SourceManager::assignBuffer(std::string_view path, SmallVector<char>&& buffer,
                                         SourceLocation includedFrom,
                                         const SourceLibrary* library) {
    auto fileRef = createVirtualFileEntry(*fileManager, unnamedBufferCount, path,
                                          std::string_view(buffer.data(), buffer.size()));
    buffer.clear();
    return createBuffer(fileRef, includedFrom, library, UINT32_MAX);
}

SourceManager::BufferOrError SourceManager::readSource(std::string_view path,
                                                       const SourceLibrary* library,
                                                       uint32_t sortKey) {
    if (path.empty())
        return nonstd::make_unexpected(std::make_error_code(std::errc::no_such_file_or_directory));

    auto refRes = openCachedRef(path);
    if (!refRes)
        return nonstd::make_unexpected(refRes.error());

    return createBuffer(*refRes, SourceLocation(), library, sortKey);
}

SourceManager::BufferOrError SourceManager::readHeader(
    std::string_view path, SourceLocation includedFrom, const SourceLibrary* library,
    bool isSystemPath, std::span<std::filesystem::path const> additionalIncludePaths) {

    if (path.empty())
        return nonstd::make_unexpected(make_error_code(std::errc::no_such_file_or_directory));

    // if the header is specified as an absolute path, just do a straight lookup
    if (isAbsolutePath(path)) {
        if (fileManager->hasVirtualFiles()) {
            if (auto cached = fileManager->lookupVirtualFile("", path))
                return createBuffer(*cached, includedFrom, library, UINT32_MAX);
        }
        auto refRes = openCachedRef(path);
        if (!refRes)
            return nonstd::make_unexpected(refRes.error());
        return createBuffer(*refRes, includedFrom, library, UINT32_MAX);
    }

    auto tryOpenDir = [&](std::string_view dirPath) -> std::optional<BufferOrError> {
        if (dirPath.empty())
            return std::nullopt;
        if (fileManager->hasVirtualFiles()) {
            if (auto cached = fileManager->lookupVirtualFile(dirPath, path))
                return createBuffer(*cached, includedFrom, library, UINT32_MAX);
        }
        auto res = openCachedRef(dirPath, path);
        if (res)
            return createBuffer(*res, includedFrom, library, UINT32_MAX);
        return std::nullopt;
    };

    // system path lookups only look in system directories
    if (isSystemPath) {
        std::shared_lock<std::shared_mutex> includeDirLock(includeDirMutex);
        for (auto& d : systemDirectories) {
            if (auto res = tryOpenDir(getU8Str(d)))
                return *res;
        }
        return nonstd::make_unexpected(make_error_code(std::errc::no_such_file_or_directory));
    }

    auto tryLocal = [&]() -> std::optional<BufferOrError> {
        if (disableLocalIncludes || !includedFrom)
            return std::nullopt;
        auto fileLoc = getFullyExpandedLoc(includedFrom);
        auto info = getFileInfo(fileLoc.buffer());
        if (!info)
            return std::nullopt;

        if (DirectoryEntryRef localDir = info->file.getDirectory())
            return tryOpenDir(localDir.getPath());

        if (info->file.isVirtualFile()) {
            std::string virtualLocalDir = getU8Str(fs::path(info->file.getPath()).parent_path());
            if (auto cached = fileManager->lookupVirtualFile(virtualLocalDir, path))
                return createBuffer(*cached, includedFrom, library, UINT32_MAX);
            if (virtualLocalDir.empty()) {
                if (auto cwdDir = fileManager->getWorkingDirectoryRef())
                    return tryOpenDir(cwdDir->getPath());
            }
        }
        return std::nullopt;
    };

    if (!incDirFirst) {
        if (auto res = tryLocal())
            return *res;
    }

    for (auto& dir : additionalIncludePaths) {
        if (auto res = tryOpenDir(getU8Str(dir)))
            return *res;
    }

    if (library) {
        for (auto& dir : library->includeDirs) {
            if (auto res = tryOpenDir(getU8Str(dir)))
                return *res;
        }
    }

    {
        std::shared_lock<std::shared_mutex> includeDirLock(includeDirMutex);
        for (auto& d : userDirectories) {
            if (auto res = tryOpenDir(getU8Str(d)))
                return *res;
        }
    }

    if (incDirFirst) {
        if (auto res = tryLocal())
            return *res;
    }

    return nonstd::make_unexpected(make_error_code(std::errc::no_such_file_or_directory));
}

SourceBuffer SourceManager::createBuffer(FileEntryRef file, SourceLocation includedFrom,
                                         const SourceLibrary* library, uint32_t sortKey) {
    SLANG_ASSERT(file);
    SLANG_ASSERT(file.isOpen());

    auto [idx,
          _] = bufferEntries.emplace_back_indexed(FileInfo(file, library, includedFrom, sortKey));

    return SourceBuffer{getNullTerminatedText(file), library,
                        BufferID(static_cast<uint32_t>(idx), file.getPath())};
}

void SourceManager::addMacroPrefixMapping(const fs::path& oldPrefix, std::string_view newPrefix) {
    // An empty oldPrefix has no path prefix to replace.
    if (oldPrefix.empty())
        return;

    // Make the prefix canonical the same way FileManager::getCanonicalPath does for files,
    // anchored to fileManager's captured CWD (preserving Windows subst drive roots).
    fs::path prefix = oldPrefix;
    if (!disableProximatePaths) {
        if (auto canon = fileManager->canonicalizePath(oldPrefix)) {
            prefix = fs::path(*canon);
        }
        else {
            prefix = fileManager->anchorToCwd(oldPrefix);
        }
    }

    // Strip a trailing separator so the prefix compares by whole components.
    prefix = prefix.lexically_normal();
    if (!prefix.has_filename() && prefix != prefix.root_path())
        prefix = prefix.parent_path();

    macroPrefixMappings.emplace_back(std::move(prefix), std::string(newPrefix));
}

void SourceManager::addLineDirective(SourceLocation location, size_t lineNum, std::string_view name,
                                     uint8_t level) {
    SourceLocation fileLocation = getFullyExpandedLoc(location);
    FileInfo* info = getFileInfo(fileLocation.buffer());
    if (!info)
        return;

    // Preserve upstream `line resolution semantics: when proximate paths are
    // enabled and linePath is non-empty / not a bare root (has_relative_path()),
    // make it proximate to the initial CWD; otherwise replace the enclosing
    // buffer's filename component.
    fs::path full;
    fs::path linePath(name);
    const auto& cwd = fileManager->getWorkingDirectory();
    if (!disableProximatePaths && linePath.has_relative_path()) {
        full = cwd.empty() ? linePath : linePath.lexically_proximate(cwd);
    }
    else {
        full = fs::path(getRawFileName(fileLocation.buffer())).replace_filename(linePath);
    }

    size_t sourceLineNum = getRawLineNumber(fileLocation);
    std::string fullStr = getU8Str(full);
    PathID displayNameID = fullStr.empty() ? PathID{} : fileManager->internPath(fullStr);
    PathID writtenNameID = name.empty() ? PathID{} : fileManager->internPath(name);

    if (!info->lineDirectives) {
        // Populate before publishing so a bad_alloc in emplace_back cannot leave
        // lineDirectives non-null and empty.
        auto directives = std::make_unique<std::vector<LineDirectiveInfo>>();
        directives->emplace_back(displayNameID, writtenNameID, sourceLineNum, lineNum, level);
        info->lineDirectives = std::move(directives);
    }
    else {
        info->lineDirectives->emplace_back(displayNameID, writtenNameID, sourceLineNum, lineNum,
                                           level);
    }
}

void SourceManager::addDiagnosticDirective(SourceLocation location, std::string_view name,
                                           DiagnosticSeverity severity) {
    SourceLocation fileLocation = getFullyExpandedLoc(location);
    std::unique_lock<std::shared_mutex> lock(diagDirectivesMutex);
    addDiagnosticDirectiveImpl(fileLocation, name, severity, DiagnosticDirectiveInfo::Mapping);
}

void SourceManager::addDiagnosticWaiver(SourceLocation start, SourceLocation end,
                                        std::string_view name) {
    SourceLocation startFileLoc = getFullyExpandedLoc(start);
    SourceLocation endFileLoc = getFullyExpandedLoc(end);
    std::unique_lock<std::shared_mutex> lock(diagDirectivesMutex);
    addDiagnosticDirectiveImpl(startFileLoc, name, DiagnosticSeverity::Ignored,
                               DiagnosticDirectiveInfo::WaiverBegin);
    addDiagnosticDirectiveImpl(endFileLoc, name, DiagnosticSeverity::Ignored,
                               DiagnosticDirectiveInfo::WaiverEnd);
}

void SourceManager::addDiagnosticDirectiveImpl(SourceLocation fileLocation, std::string_view name,
                                               DiagnosticSeverity severity,
                                               DiagnosticDirectiveInfo::Kind kind) {
    size_t offset = fileLocation.offset();
    auto& vec = diagDirectives[fileLocation.buffer()];
    if (vec.empty() || offset >= vec.back().offset)
        vec.emplace_back(name, offset, severity, kind);
    else {
        // Keep the list in sorted order. Typically new additions should be at the end,
        // in which case we'll hit the condition above, but just in case we will do the
        // full search and insert here.
        vec.emplace(std::ranges::upper_bound(vec, offset, {}, &DiagnosticDirectiveInfo::offset),
                    name, offset, severity, kind);
    }
}

std::span<const SourceManager::DiagnosticDirectiveInfo> SourceManager::getDiagnosticDirectives(
    BufferID buffer) const {
    if (auto it = diagDirectives.find(buffer); it != diagDirectives.end())
        return it->second;
    return {};
}

void SourceManager::clearDiagnosticDirectives() {
    std::unique_lock<std::shared_mutex> lock(diagDirectivesMutex);
    diagDirectives.clear();
}

std::vector<BufferID> SourceManager::getAllBuffers() const {
    std::vector<BufferID> result;

    // Slot 0 holds the dummy FileInfo so BufferID(0) stays invalid; find(i)
    // skips any tail slot reserved by a concurrent writer but not yet published.
    size_t count = bufferEntries.size();
    for (size_t i = 1; i < count; i++) {
        if (bufferEntries.find(i)) {
            result.push_back(BufferID((uint32_t)i, ""sv));
        }
    }

    return result;
}

size_t SourceManager::getMemoryUsage() const {
    return fileManager->getMemoryUsage();
}

SourceManager::FileInfo* SourceManager::getFileInfo(BufferID buffer) {
    if (!buffer)
        return nullptr;

    if (SLocEntry* entry = bufferEntries.find_mutable(buffer.getId())) {
        return std::get_if<FileInfo>(entry);
    }

    return nullptr;
}

const SourceManager::FileInfo* SourceManager::getFileInfo(BufferID buffer) const {
    if (!buffer)
        return nullptr;

    if (const SLocEntry* entry = bufferEntries.find(buffer.getId())) {
        return std::get_if<FileInfo>(entry);
    }

    return nullptr;
}

bool SourceManager::isCached(std::string_view path) const {
    if (path.empty())
        return false;
    return fileManager->isCached(path);
}

SourceManager::FileRefOrError SourceManager::openCachedRef(std::string_view path) {
    SLANG_ASSERT(!path.empty());
    return fileManager->getFileRef(path, /* loadBuffer */ true);
}

SourceManager::FileRefOrError SourceManager::openCachedRef(std::string_view directoryPath,
                                                           std::string_view relPath) {
    SLANG_ASSERT(!directoryPath.empty() && !relPath.empty());

    SmallVector<char, 256> buf;
    joinPathInto(directoryPath, relPath, buf);
    return openCachedRef(std::string_view(buf.data(), buf.size()));
}

size_t SourceManager::getRawLineNumber(SourceLocation location) const {
    const FileInfo* info = getFileInfo(location.buffer());
    if (!info)
        return 0;

    const ContentCache* cache = info->file->getContentCache();
    SLANG_ASSERT(cache != nullptr);

    const auto& offsets = cache->ensureLineOffsets(&SourceManager::computeLineOffsets);

    auto it = std::ranges::lower_bound(offsets, location.offset());
    size_t line = size_t(it - offsets.begin());
    if (it != offsets.end() && *it == location.offset())
        line++;

    return line;
}

std::string SourceManager::applyMacroPrefixMappings(const fs::path& path,
                                                    std::string_view name) const {
    std::optional<std::string_view> replacement;
    fs::path rest;
    size_t bestDepth = 0;

    for (auto& [prefix, newPrefix] : macroPrefixMappings) {
        fs::path relative = path.lexically_relative(prefix);
        if (relative.empty() || *relative.begin() == "..")
            continue;

        size_t depth = size_t(std::distance(prefix.begin(), prefix.end()));
        if (!replacement || depth > bestDepth) {
            replacement = newPrefix;
            rest = std::move(relative);
            bestDepth = depth;
        }
    }

    if (!replacement)
        return std::string(name);

    if (rest == ".")
        return std::string(*replacement);

    return getU8Str(fs::path(*replacement) / rest);
}

void SourceManager::computeLineOffsets(std::string_view buffer, std::vector<size_t>& offsets) {
    // first line always starts at offset 0
    offsets.push_back(0);

    const char* ptr = buffer.data();
    const char* end = buffer.data() + buffer.size();
    while (ptr != end) {
        if (ptr[0] == '\n' || ptr[0] == '\r') {
            // Skip both chars of \r\n or \n\r; guard ptr + 1 < end because
            // ContentCache::getBufferView() excludes the trailing '\0'.
            if (ptr + 1 < end && (ptr[1] == '\n' || ptr[1] == '\r') && ptr[0] != ptr[1])
                ptr++;
            ptr++;
            offsets.push_back((size_t)(ptr - buffer.data()));
        }
        else {
            ptr++;
        }
    }
}

const SourceManager::LineDirectiveInfo* SourceManager::FileInfo::getPreviousLineDirective(
    size_t rawLineNumber) const {
    // Callers check lineDirectives != nullptr, and addLineDirective() always populates it.
    SLANG_ASSERT(lineDirectives && !lineDirectives->empty());

    // lower_bound will give us an iterator to the first directive after the
    // given line.
    auto it = std::ranges::lower_bound(*lineDirectives, rawLineNumber, {},
                                       &LineDirectiveInfo::lineInFile);

    if (it == lineDirectives->begin()) {
        if (it->lineInFile == rawLineNumber)
            return &(*it);
        return nullptr;
    }
    else {
        if (it == lineDirectives->end()) {
            // Check to see whether the actual last directive is before the
            // given line number
            if (lineDirectives->back().lineInFile >= rawLineNumber)
                return nullptr;
        }
        return &*(it - 1);
    }
}

} // namespace slang
