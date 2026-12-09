//------------------------------------------------------------------------------
// SourceManager.cpp
// Source file management
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/text/SourceManager.h"

#include "FormatBuffer.h"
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

SourceManager::SourceManager() {
    // add a dummy entry to the start of the directory list so that our file IDs
    // line up
    FileInfo file;
    bufferEntries.emplace_back(std::move(file));
}

namespace {

std::error_code addIncludeDirectories(std::string_view pattern, FileManager& fileManager,
                                      SegmentedVector<DirectoryEntryRef, 64, 256>& dest) {
    SmallVector<fs::path> dirPaths;
    std::error_code ec;
    svGlob({}, pattern, GlobMode::Directories, dirPaths,
           /* expandEnvVars */ false, ec);
    if (ec)
        return ec;

    SmallVector<DirectoryEntryRef> resolvedDirs;
    resolvedDirs.reserve(dirPaths.size());
    for (const auto& d : dirPaths) {
        auto dirRef = fileManager.getDirectoryRef(getU8Str(d));
        if (!dirRef)
            return dirRef.error();
        resolvedDirs.push_back(*dirRef);
    }

    for (const auto& dirRef : resolvedDirs) {
        // Best-effort pre-indexing; execute-only (0111) directories still
        // register and fall back to direct stat/open in resolveHeader.
        (void)fileManager.populateDirectory(dirRef);
        dest.push_back(dirRef);
    }
    return {};
}

} // namespace

std::error_code SourceManager::addSystemDirectories(std::string_view pattern) {
    std::lock_guard<std::mutex> lock(includeDirMutex);
    return addIncludeDirectories(pattern, fileManager, systemDirectories);
}

std::error_code SourceManager::addUserDirectories(std::string_view pattern) {
    std::lock_guard<std::mutex> lock(includeDirMutex);
    return addIncludeDirectories(pattern, fileManager, userDirectories);
}

size_t SourceManager::getLineNumber(SourceLocation location) const {
    SourceLocation fileLocation = getFullyExpandedLocImpl(location);
    size_t rawLineNumber = getRawLineNumber(fileLocation);
    if (rawLineNumber == 0)
        return 0;

    auto info = getFileInfo(fileLocation.buffer());
    if (!info || !info->hasLineDirectives.load(std::memory_order_acquire))
        return rawLineNumber;

    std::shared_lock<std::shared_mutex> lock(mutex);
    auto lineDirective = info->getPreviousLineDirective(rawLineNumber);
    if (!lineDirective)
        return rawLineNumber;
    else
        return lineDirective->lineOfDirective + (rawLineNumber - lineDirective->lineInFile) - 1;
}

size_t SourceManager::getColumnNumber(SourceLocation location) const {
    auto info = getFileInfo(location.buffer());
    if (!info || !info->file)
        return 0;

    // walk backward to find start of line
    auto memView = info->file.getBufferView();
    size_t lineStart = location.offset();
    SLANG_ASSERT(lineStart <= memView.size());
    while (lineStart > 0 && memView[lineStart - 1] != '\n' && memView[lineStart - 1] != '\r')
        lineStart--;

    return location.offset() - lineStart + 1;
}

size_t SourceManager::getDisplayColumnNumber(SourceLocation location) const {
    auto info = getFileInfo(location.buffer());
    if (!info || !info->file)
        return 0;

    // walk backward to find start of line
    auto memView = info->file.getBufferView();
    const size_t targetOffset = location.offset();
    size_t byteOffset = targetOffset;
    SLANG_ASSERT(byteOffset <= memView.size());
    while (byteOffset > 0 && memView[byteOffset - 1] != '\n' && memView[byteOffset - 1] != '\r')
        byteOffset--;

    // Calculate display column by walking forward from line start
    size_t displayColumn = 0;
    while (byteOffset < targetOffset) {
        if (memView[byteOffset] == '\t') {
            // Expand tab to next 8-column boundary
            displayColumn = (displayColumn / 8 + 1) * 8;
            byteOffset++;
        }
        else {
            // Try to decode UTF-8 character
            const auto data = memView.data() + byteOffset;
            int error;
            uint32_t codepoint;
            int unused;

            if (byteOffset + 4 <= memView.size()) {
                auto next = utf8Decode(data, &codepoint, &error, unused);
                byteOffset += size_t(next - data);
            }
            else {
                char buf[4] = {};
                auto spaceLeft = memView.size() - byteOffset;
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

    return displayColumn + 1;
}

std::string_view SourceManager::getFileName(SourceLocation location) const {
    SourceLocation fileLocation = getFullyExpandedLocImpl(location);
    auto info = getFileInfo(fileLocation.buffer());
    if (!info || !info->file)
        return "";

    if (info->hasLineDirectives.load(std::memory_order_acquire)) {
        size_t rawLine = getRawLineNumber(fileLocation);
        std::shared_lock<std::shared_mutex> lock(mutex);
        auto lineDirective = info->getPreviousLineDirective(rawLine);
        if (lineDirective) {
            return fileManager.getInternedPath(lineDirective->filePathID);
        }
    }

    if (disableProximatePaths)
        return info->file.getPath();

    return getProximatePath(internPath(info->file.getPath()));
}

std::string_view SourceManager::getFileName(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info || !info->file)
        return "";

    if (disableProximatePaths)
        return info->file.getPath();

    return getProximatePath(internPath(info->file.getPath()));
}

std::string_view SourceManager::getBufferName(BufferID buffer) const {
    return getFileName(buffer);
}

std::string_view SourceManager::getProximatePath(PathID pathID) const {
    if (!pathID)
        return "";

    const auto& cwd = fileManager.getWorkingDirectory();
    std::string_view path = fileManager.getInternedPath(pathID);
    if (cwd.empty() || !isAbsolute(path)) {
        return path;
    }

    const size_t cacheIdx = pathID.getId() - 1;
    if (const auto* cached = lazyProximateCache.find(cacheIdx)) {
        return *cached;
    }

    std::filesystem::path absPathObj(path);
    std::string proximatePath = getU8Str(absPathObj.lexically_proximate(cwd));

    PathID proxID = internPath(proximatePath);
    std::string_view proxView = fileManager.getInternedPath(proxID);
    return lazyProximateCache.emplace(cacheIdx, proxView);
}

bool SourceManager::isFile(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    return info ? !info->file.isVirtualFile() : false;
}

std::string_view SourceManager::getFilePath(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info || !info->file)
        return "";

    return info->file.getPath();
}

std::string_view SourceManager::getCanonicalPath(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info || !info->file)
        return "";

    return fileManager.getCanonicalName(info->file);
}

bool SourceManager::hasLineDirectives(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    return info && info->hasLineDirectives.load(std::memory_order_acquire);
}

fs::path SourceManager::getFullPath(BufferID buffer) const {
    std::string_view path = disableProximatePaths ? getFilePath(buffer) : getCanonicalPath(buffer);
    if (path.empty())
        return {};
    return fs::path(path);
}

std::string SourceManager::getPathForFileMacro(SourceLocation location) const {
    SourceLocation fileLocation = getFullyExpandedLocImpl(location);
    auto info = getFileInfo(fileLocation.buffer());
    if (!info || !info->file)
        return "";

    if (info->hasLineDirectives.load(std::memory_order_acquire)) {
        size_t rawLine = getRawLineNumber(fileLocation);
        std::shared_lock<std::shared_mutex> lock(mutex);
        if (auto lineDirective = info->getPreviousLineDirective(rawLine)) {
            std::string_view writtenName = fileManager.getInternedPath(
                lineDirective->writtenPathID);
            std::string_view displayName = fileManager.getInternedPath(lineDirective->filePathID);
            return applyMacroPrefixMappings(fs::path(writtenName).lexically_normal(), displayName,
                                            lock);
        }
    }

    std::string_view displayName = disableProximatePaths
                                       ? info->file.getPath()
                                       : getProximatePath(internPath(info->file.getPath()));
    fs::path fullPath = getFullPath(fileLocation.buffer());
    std::shared_lock<std::shared_mutex> lock(mutex);
    return applyMacroPrefixMappings(fullPath, displayName, lock);
}

std::optional<FileEntryRef> SourceManager::getFileEntryRefForID(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info || !info->file)
        return std::nullopt;
    return info->file;
}

SourceLocation SourceManager::getIncludedFromImpl(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info)
        return SourceLocation();

    return info->includedFrom;
}

SourceLocation SourceManager::getIncludedFrom(BufferID buffer) const {
    return getIncludedFromImpl(buffer);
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
    while (isMacroArgLocImpl(location))
        location = getExpansionRangeImpl(location).start();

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
    return isMacroLocImpl(location);
}

bool SourceManager::isMacroArgLoc(SourceLocation location) const {
    return isMacroArgLocImpl(location);
}

bool SourceManager::isIncludedFileLocImpl(SourceLocation location) const {
    if (location.buffer() == SourceLocation::NoLocation.buffer())
        return false;

    auto buffer = location.buffer();
    if (!buffer)
        return false;

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    if (!entry)
        return false;
    if (auto info = std::get_if<ExpansionInfo>(entry))
        return isIncludedFileLocImpl(info->expansionRange.start());

    return getIncludedFromImpl(location.buffer()).valid();
}

bool SourceManager::isIncludedFileLoc(SourceLocation location) const {
    return isIncludedFileLocImpl(location);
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
    // buffers are in completely different compilation units.
    if (left.buffer() == right.buffer())
        return left.offset() < right.offset();

    return std::nullopt;
}

SourceLocation SourceManager::getExpansionLoc(SourceLocation location) const {
    return getExpansionRangeImpl(location).start();
}

SourceRange SourceManager::getExpansionRange(SourceLocation location) const {
    return getExpansionRangeImpl(location);
}

SourceLocation SourceManager::getOriginalLoc(SourceLocation location) const {
    return getOriginalLocImpl(location);
}

SourceLocation SourceManager::getFullyOriginalLoc(SourceLocation location) const {
    while (isMacroLocImpl(location))
        location = getOriginalLocImpl(location);
    return location;
}

SourceRange SourceManager::getFullyOriginalRange(SourceRange range) const {
    SourceLocation start(getFullyOriginalLoc(range.start()));
    SourceLocation end(getFullyOriginalLoc(range.end()));
    return SourceRange(start, end);
}

SourceLocation SourceManager::getFullyExpandedLoc(SourceLocation location) const {
    return getFullyExpandedLocImpl(location);
}

SourceRange SourceManager::getFullyExpandedRange(SourceRange range) const {
    SourceLocation start = getFullyExpandedLocImpl(range.start());
    SourceLocation end = range.end();
    while (isMacroLocImpl(end))
        end = getExpansionRangeImpl(end).end();

    return SourceRange(start, end);
}

SourceLocation SourceManager::getMacroCallerLoc(SourceLocation location) const {
    return getMacroCallerLocImpl(location);
}

SourceLocation SourceManager::getFileLoc(SourceLocation location) const {
    while (isMacroLocImpl(location))
        location = getMacroCallerLocImpl(location);
    return location;
}

std::string_view SourceManager::getSourceText(BufferID buffer) const {
    auto info = getFileInfo(buffer);
    if (!info || !info->file)
        return "";

    return info->file.getBufferViewWithNull();
}

std::string_view SourceManager::getSourceLine(SourceLocation location) const {
    std::string_view text = getSourceText(location.buffer());
    if (text.empty())
        return {};

    // Clamp before the trailing null terminator included in getSourceText().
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
    if (!info || info->sortKey == UINT32_MAX) {
        return uint64_t(buffer.getId()) << 32;
    }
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

template<typename CreateFn>
static FileEntryRef createVirtualFileEntry(FileManager& fileManager,
                                           std::atomic<uint32_t>& unnamedBufferCount,
                                           std::string_view path, CreateFn&& createFn) {
    std::string temp;
    if (path.empty()) {
        using namespace std::literals;
        temp = "<unnamed_buffer"s + std::to_string(unnamedBufferCount++) + ">"s;
        path = temp;
    }

    if (fileManager.isCached(path)) {
        SLANG_THROW(std::runtime_error("Buffer with the given path has already been "
                                       "assigned to the source manager"));
    }

    auto refRes = createFn(path);
    if (!refRes.has_value()) {
        if (refRes.error() == std::errc::file_exists) {
            SLANG_THROW(std::runtime_error("Buffer with the given path has already been "
                                           "assigned to the source manager"));
        }
        SLANG_THROW(std::runtime_error("Failed to create virtual file buffer"));
    }

    return *refRes;
}

SourceBuffer SourceManager::assignText(std::string_view text, SourceLocation includedFrom,
                                       const SourceLibrary* library) {
    return assignText(""sv, text, includedFrom, library);
}

SourceBuffer SourceManager::assignText(std::string_view path, std::string_view text,
                                       SourceLocation includedFrom, const SourceLibrary* library) {
    auto fileRef = createVirtualFileEntry(
        fileManager, unnamedBufferCount, path, [&](std::string_view resolvedPath) {
            return fileManager.createVirtualFile(resolvedPath, text);
        });
    return createBufferEntry(fileRef, includedFrom, library, UINT32_MAX);
}

SourceBuffer SourceManager::assignBuffer(std::string_view path, SmallVector<char>&& buffer,
                                         SourceLocation includedFrom,
                                         const SourceLibrary* library) {
    auto fileRef = createVirtualFileEntry(
        fileManager, unnamedBufferCount, path, [&](std::string_view resolvedPath) {
            return fileManager.createVirtualFile(resolvedPath, std::move(buffer));
        });
    return createBufferEntry(fileRef, includedFrom, library, UINT32_MAX);
}

PathID SourceManager::internPath(std::string_view path) const {
    if (path.empty())
        return {};
    auto res = fileManager.internPath(path);
    return res ? *res : PathID{};
}

std::string_view SourceManager::getInternedPath(PathID id) const {
    return fileManager.getInternedPath(id);
}

SourceManager::BufferOrError SourceManager::readSource(std::string_view path,
                                                       const SourceLibrary* library,
                                                       uint32_t sortKey) {
    return openCached(path, SourceLocation(), library, sortKey);
}

SourceManager::FileRefOrError SourceManager::resolveHeader(
    std::string_view path, SourceLocation includedFrom, const SourceLibrary* library,
    bool isSystemPath, std::span<const std::filesystem::path> additionalIncludePaths) {
    SLANG_ASSERT(!path.empty());

    // 1. If the path is absolute, try to open it directly.
    if (isAbsolute(path)) {
        auto res = openCachedRef(path);
        if (!res && fileManager.hasVirtualFilesInDirectories()) {
            if (auto cached = fileManager.lookupCachedFile("", path)) {
                return FileRefOrError(*cached);
            }
        }
        return res;
    }

    std::string_view topComponent = getFirstPathComponent(path);

    // Directory containment can only be checked directly when the include does
    // not start with "." or ".." relative segments.
    bool checkDir = !path.starts_with("."sv);

    auto tryOpenInDirRef = [&](DirectoryEntryRef dirRef) -> std::optional<FileRefOrError> {
        if (!dirRef)
            return std::nullopt;

        if (checkDir) {
            (void)fileManager.populateDirectory(dirRef);
            if (dirRef->isIndexAvailable() && !dirRef->contains(topComponent)) {
                if (fileManager.hasVirtualFiles()) {
                    if (auto cached = fileManager.lookupCachedFile(dirRef->getName(), path)) {
                        return FileRefOrError(*cached);
                    }
                }
                return std::nullopt;
            }
        }

        auto result = openCachedRef(dirRef->getName(), path);
        if (result)
            return result;
        if (fileManager.hasVirtualFiles()) {
            if (auto cached = fileManager.lookupCachedFile(dirRef->getName(), path)) {
                return FileRefOrError(*cached);
            }
        }
        return std::nullopt;
    };

    // 2. System includes (<header.h>).
    if (isSystemPath) {
        const size_t numSys = systemDirectories.size();
        for (size_t i = 0; i < numSys; ++i) {
            if (const auto* dirRef = systemDirectories.find(i)) {
                if (auto res = tryOpenInDirRef(*dirRef))
                    return *res;
            }
        }
        return nonstd::make_unexpected(make_error_code(std::errc::no_such_file_or_directory));
    }

    // Determine the local (relative-to-current-file) directory if enabled.
    DirectoryEntryRef localDir;
    bool hasVirtualLocalFallback = false;
    std::string_view virtualLocalDir;
    if (!disableLocalIncludes && includedFrom) {
        auto fileLoc = getFullyExpandedLocImpl(includedFrom);
        auto info = getFileInfo(fileLoc.buffer());
        if (info && info->file) {
            localDir = info->file.getDir();
            if (!localDir && !info->file.isVirtualFile() && !isAbsolute(info->file.getPath())) {
                if (auto dotDir = fileManager.getDirectoryRef(".")) {
                    localDir = *dotDir;
                }
            }
            else if (!localDir && info->file.isVirtualFile()) {
                hasVirtualLocalFallback = true;
                virtualLocalDir = split(info->file.getPath()).first;
            }
        }
    }

    auto tryOpenLocal = [&]() -> std::optional<FileRefOrError> {
        if (localDir)
            return tryOpenInDirRef(localDir);
        if (hasVirtualLocalFallback) {
            if (auto cached = fileManager.lookupCachedFile(virtualLocalDir, path)) {
                return FileRefOrError(*cached);
            }
            if (virtualLocalDir.empty()) {
                if (auto dotDir = fileManager.getDirectoryRef(".")) {
                    if (auto res = tryOpenInDirRef(*dotDir))
                        return res;
                }
            }
        }
        return std::nullopt;
    };

    // 3. Local file directory (when incDirFirst is not set).
    if (!incDirFirst) {
        if (auto res = tryOpenLocal())
            return *res;
    }

    // 4. Per-unit additional include directories.
    for (const auto& dir : additionalIncludePaths) {
        std::string dirStr = getU8Str(dir);
        if (auto dirRef = fileManager.getDirectoryRef(dirStr)) {
            if (auto res = tryOpenInDirRef(*dirRef))
                return *res;
        }
        else if (fileManager.hasVirtualFilesInDirectories()) {
            if (auto cached = fileManager.lookupCachedFile(dirStr, path)) {
                return FileRefOrError(*cached);
            }
        }
    }

    // 5. SourceLibrary include directories.
    if (library) {
        for (auto dirID : library->includeDirs) {
            auto dirPath = fileManager.getInternedPath(dirID);
            if (auto dirRef = fileManager.getDirectoryRef(dirPath)) {
                if (auto res = tryOpenInDirRef(*dirRef))
                    return *res;
            }
            else if (fileManager.hasVirtualFilesInDirectories()) {
                if (auto cached = fileManager.lookupCachedFile(dirPath, path)) {
                    return FileRefOrError(*cached);
                }
            }
        }
    }

    // 6. User include directories (-I / +incdir).
    {
        const size_t numUser = userDirectories.size();
        for (size_t i = 0; i < numUser; ++i) {
            if (const auto* dirRef = userDirectories.find(i)) {
                if (auto res = tryOpenInDirRef(*dirRef))
                    return *res;
            }
        }
    }

    // 7. Local file directory (when incDirFirst is set).
    if (incDirFirst) {
        if (auto res = tryOpenLocal())
            return *res;
    }

    // 8. Not found.
    return nonstd::make_unexpected(make_error_code(std::errc::no_such_file_or_directory));
}

SourceManager::BufferOrError SourceManager::readHeader(
    std::string_view path, SourceLocation includedFrom, const SourceLibrary* library,
    bool isSystemPath, std::span<const std::filesystem::path> additionalIncludePaths) {
    auto refRes = resolveHeader(path, includedFrom, library, isSystemPath, additionalIncludePaths);
    if (!refRes)
        return nonstd::make_unexpected(refRes.error());
    return createBufferEntry(*refRes, includedFrom, library, UINT32_MAX);
}

SourceBuffer SourceManager::createBuffer(FileEntryRef file, SourceLocation includedFrom,
                                         const SourceLibrary* library, uint32_t sortKey) {
    return createBufferEntry(file, includedFrom, library, sortKey);
}

void SourceManager::addMacroPrefixMapping(const fs::path& oldPrefix, std::string_view newPrefix) {
    // Make the prefix canonical the same way getFullPath does for files,
    // so that the two can be compared.
    fs::path prefix = oldPrefix;
    if (!disableProximatePaths) {
        std::error_code ec;
        prefix = fs::weakly_canonical(oldPrefix, ec);
        if (ec)
            prefix = oldPrefix;
    }

    // Strip a trailing separator so the prefix compares by whole components.
    prefix = prefix.lexically_normal();
    if (!prefix.has_filename() && prefix != prefix.root_path())
        prefix = prefix.parent_path();

    std::unique_lock<std::shared_mutex> lock(mutex);
    macroPrefixMappings.emplace_back(std::move(prefix), std::string(newPrefix));
}

void SourceManager::addLineDirective(SourceLocation location, size_t lineNum, std::string_view name,
                                     uint8_t level) {
    SourceLocation fileLocation = getFullyExpandedLocImpl(location);
    FileInfo* info = getFileInfo(fileLocation.buffer());
    if (!info || !info->file)
        return;

    fs::path full;
    fs::path linePath(name);
    const auto& cwd = fileManager.getWorkingDirectory();
    if (!disableProximatePaths && linePath.has_relative_path()) {
        full = cwd.empty() ? linePath : linePath.lexically_proximate(cwd);
    }
    else {
        full = fs::path(getFileName(fileLocation.buffer())).replace_filename(linePath);
    }

    size_t sourceLineNum = getRawLineNumber(fileLocation);
    PathID filePathID = internPath(getU8Str(full));
    PathID writtenPathID = internPath(name);

    std::unique_lock<std::shared_mutex> lock(mutex);
    if (!info->lineDirectives) {
        info->lineDirectives = std::make_unique<std::vector<LineDirectiveInfo>>();
    }
    info->lineDirectives->emplace_back(filePathID, writtenPathID, sourceLineNum, lineNum, level);
    info->hasLineDirectives.store(true, std::memory_order_release);
}

void SourceManager::addDiagnosticDirective(SourceLocation location, std::string_view name,
                                           DiagnosticSeverity severity) {
    SourceLocation fileLocation = getFullyExpandedLocImpl(location);
    std::unique_lock<std::shared_mutex> lock(mutex);
    addDiagnosticDirectiveImpl(fileLocation, name, severity, DiagnosticDirectiveInfo::Mapping);
}

void SourceManager::addDiagnosticWaiver(SourceLocation start, SourceLocation end,
                                        std::string_view name) {
    SourceLocation startFileLoc = getFullyExpandedLocImpl(start);
    SourceLocation endFileLoc = getFullyExpandedLocImpl(end);
    std::unique_lock<std::shared_mutex> lock(mutex);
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
    // Keep the list in sorted order. Typically new additions should be at the
    // end of the list, so optimize for that case.
    if (vec.empty() || offset >= vec.back().offset)
        vec.emplace_back(name, offset, severity, kind);
    else {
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
    std::unique_lock<std::shared_mutex> lock(mutex);
    diagDirectives.clear();
}

std::vector<BufferID> SourceManager::getAllBuffers() const {
    std::vector<BufferID> result;
    size_t count = bufferEntries.size();
    for (size_t i = 1; i < count; i++) {
        if (bufferEntries.find(i)) {
            result.push_back(BufferID((uint32_t)i, ""sv));
        }
    }

    return result;
}

size_t SourceManager::getMemoryUsage() const {
    std::shared_lock<std::shared_mutex> lock(mutex);
    size_t total = fileManager.getTotalAllocatedBytes();
    fileManager.forEachEntry([&](const FileEntry& entry) {
        if (ContentCache* cache = entry.getContentCache()) {
            total += cache->getLineOffsetsMemoryUsage();
        }
    });
    total += fileManager.getPathInternerMemoryUsage();
    return total;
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

SourceBuffer SourceManager::createBufferEntry(FileEntryRef file, SourceLocation includedFrom,
                                              const SourceLibrary* library, uint32_t sortKey) {
    SLANG_ASSERT(file);

    auto [idx,
          _] = bufferEntries.emplace_back_indexed(FileInfo(file, library, includedFrom, sortKey));

    return SourceBuffer{file.getBufferViewWithNull(), library,
                        BufferID(static_cast<uint32_t>(idx), file.getPath())};
}

bool SourceManager::isCached(std::string_view path) const {
    return fileManager.isCached(path);
}

SourceManager::FileRefOrError SourceManager::openCachedRef(std::string_view path) {
    return fileManager.getFileRef(path, /* loadBuffer */ true);
}

SourceManager::FileRefOrError SourceManager::openCachedRef(std::string_view dir,
                                                           std::string_view base) {
    if (isAbsolute(base) || dir.empty()) {
        return openCachedRef(base);
    }
    if (base.empty()) {
        return openCachedRef(dir);
    }

    // Format joined path into a stack-backed FormatBuffer to avoid heap
    // allocation.
    FormatBuffer buf;
    buf.append(dir);
    if (dir.back() != '/' && (!kDefaultWindowsPaths || dir.back() != '\\')) {
        buf.append('/');
    }
    buf.append(base);
    return openCachedRef(buf.view());
}

SourceManager::BufferOrError SourceManager::openCached(std::string_view path,
                                                       SourceLocation includedFrom,
                                                       const SourceLibrary* library,
                                                       uint32_t sortKey) {
    auto refRes = openCachedRef(path);
    if (!refRes.has_value()) {
        return nonstd::make_unexpected(refRes.error());
    }

    return createBufferEntry(*refRes, includedFrom, library, sortKey);
}

SourceManager::BufferOrError SourceManager::openCached(std::string_view dir, std::string_view base,
                                                       SourceLocation includedFrom,
                                                       const SourceLibrary* library,
                                                       uint32_t sortKey) {
    auto refRes = openCachedRef(dir, base);
    if (!refRes.has_value()) {
        return nonstd::make_unexpected(refRes.error());
    }

    return createBufferEntry(*refRes, includedFrom, library, sortKey);
}

size_t SourceManager::getRawLineNumber(SourceLocation location) const {
    const FileInfo* info = getFileInfo(location.buffer());
    if (!info || !info->file)
        return 0;

    ContentCache* cache = info->file.getFileEntry() ? info->file.getFileEntry()->getContentCache()
                                                    : nullptr;
    if (!cache)
        return 0;

    const auto& offsets = cache->ensureLineOffsets(&SourceManager::computeLineOffsets);

    auto it = std::ranges::lower_bound(offsets, location.offset());
    size_t line = size_t(it - offsets.begin());
    if (it != offsets.end() && *it == location.offset())
        line++;
    return line;
}

SourceLocation SourceManager::getFullyExpandedLocImpl(SourceLocation location) const {
    while (isMacroLocImpl(location))
        location = getExpansionRangeImpl(location).start();
    return location;
}

bool SourceManager::isMacroLocImpl(SourceLocation location) const {
    if (location.buffer() == SourceLocation::NoLocation.buffer())
        return false;

    auto buffer = location.buffer();
    if (!buffer)
        return false;

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    return entry && std::get_if<ExpansionInfo>(entry) != nullptr;
}

bool SourceManager::isMacroArgLocImpl(SourceLocation location) const {
    if (location == SourceLocation::NoLocation)
        return false;

    auto buffer = location.buffer();
    if (!buffer)
        return false;

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    auto info = entry ? std::get_if<ExpansionInfo>(entry) : nullptr;
    return info && info->isMacroArg;
}

SourceRange SourceManager::getExpansionRangeImpl(SourceLocation location) const {
    auto buffer = location.buffer();
    if (!buffer)
        return SourceRange();

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    return std::get<ExpansionInfo>(*entry).expansionRange;
}

SourceLocation SourceManager::getOriginalLocImpl(SourceLocation location) const {
    auto buffer = location.buffer();
    if (!buffer)
        return SourceLocation();

    const SLocEntry* entry = bufferEntries.find(buffer.getId());
    SLANG_ASSERT(entry);
    return std::get<ExpansionInfo>(*entry).originalLoc + location.offset();
}

SourceLocation SourceManager::getMacroCallerLocImpl(SourceLocation location) const {
    if (!isMacroLocImpl(location))
        return location;

    if (isMacroArgLocImpl(location))
        return getOriginalLocImpl(location);

    return getExpansionRangeImpl(location).start();
}

std::string SourceManager::applyMacroPrefixMappings(
    const fs::path& path, std::string_view name, const std::shared_lock<std::shared_mutex>&) const {
    const std::string* replacement = nullptr;
    fs::path rest;
    size_t bestDepth = 0;
    for (auto& [prefix, newPrefix] : macroPrefixMappings) {
        fs::path relative = path.lexically_relative(prefix);
        if (relative.empty() || *relative.begin() == "..")
            continue;

        size_t depth = size_t(std::distance(prefix.begin(), prefix.end()));
        if (!replacement || depth > bestDepth) {
            replacement = &newPrefix;
            rest = std::move(relative);
            bestDepth = depth;
        }
    }

    if (!replacement)
        return std::string(name);
    if (rest == ".")
        return *replacement;
    return getU8Str(fs::path(*replacement) / rest);
}

void SourceManager::computeLineOffsets(std::string_view buffer,
                                       std::vector<size_t>& offsets) noexcept {
    // first line always starts at offset 0
    offsets.push_back(0);

    const char* ptr = buffer.data();
    const char* end = buffer.data() + buffer.size();
    while (ptr != end) {
        if (ptr[0] == '\n' || ptr[0] == '\r') {
            // if we see \r\n or \n\r skip both chars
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
    if (!lineDirectives || lineDirectives->empty())
        return nullptr;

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
