//------------------------------------------------------------------------------
// SourceLoader.cpp
// High-level source file loading, library mapping, and parsing
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/driver/SourceLoader.h"

#include <fmt/format.h>
#include <iterator>

#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/SourceManager.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/ThreadPool.h"

namespace fs = std::filesystem;

namespace slang::driver {

using namespace syntax;

SourceLoader::SourceLoader(SourceManager& sourceManager) : sourceManager(sourceManager) {
    // When searching for library modules we will always include these extensions
    // in addition to anything the user provides.
    uniqueExtensions.emplace(".v"sv);
    uniqueExtensions.emplace(".sv"sv);
    for (const auto& ext : uniqueExtensions)
        searchExtensions.emplace_back(ext);
}

SourceLoader::SourceLoader(SourceLoader&& other) :
    sourceManager(other.sourceManager), fileEntries(std::move(other.fileEntries)),
    fileEntryMap(std::move(other.fileEntryMap)), libraries(std::move(other.libraries)),
    unitEntries(std::move(other.unitEntries)), dirPrefixes(std::move(other.dirPrefixes)),
    searchDirectories(std::move(other.searchDirectories)),
    searchExtensions(std::move(other.searchExtensions)),
    uniqueExtensions(std::move(other.uniqueExtensions)),
    bufferWarningOptions(std::move(other.bufferWarningOptions)), errors(std::move(other.errors)),
    libraryMapTrees(std::move(other.libraryMapTrees)) {
}

void SourceLoader::addBuffer(SourceBuffer buffer) {
    fileEntries.emplace_back(buffer);
}

void SourceLoader::addFiles(std::string_view pattern, const fs::path& basePath) {
    addFilesInternal(pattern, basePath, /* isLibraryFile */ false, /* library */ nullptr,
                     /* unit */ nullptr,
                     /* expandEnvVars */ false);
}

std::vector<std::filesystem::path> SourceLoader::getFilePaths() const {
    std::vector<std::filesystem::path> paths;
    paths.reserve(fileEntries.size());
    for (const auto& entry : fileEntries) {
        if (entry.preloadedBuffer) {
            auto path = sourceManager.getFilePath(entry.preloadedBuffer.id);
            paths.push_back(fs::path(path));
        }
        else {
            paths.push_back(entry.path);
        }
    }
    return paths;
}

void SourceLoader::addLibraryFiles(std::string_view libraryName, std::string_view pattern,
                                   const fs::path& basePath) {
    addFilesInternal(pattern, basePath, /* isLibraryFile */ true, getOrAddLibrary(libraryName),
                     /* unit */ nullptr,
                     /* expandEnvVars */ false);
}

void SourceLoader::addSearchDirectories(std::string_view pattern, const fs::path& basePath) {
    SmallVector<fs::path> dirPaths;
    std::error_code ec;
    svGlob(basePath, pattern, GlobMode::Directories, dirPaths, /* expandEnvVars */ false, ec);
    if (ec) {
        addError(pattern, ec);
        return;
    }

    searchDirectories.insert(searchDirectories.end(), dirPaths.begin(), dirPaths.end());
}

void SourceLoader::addSearchExtension(std::string_view extension) {
    if (uniqueExtensions.emplace(extension).second)
        searchExtensions.emplace_back(extension);
}

void SourceLoader::addDirPrefix(std::string_view prefix) {
    dirPrefixes.emplace_back(prefix);
}

static std::string_view getPathFromSpec(const FilePathSpecSyntax& syntax) {
    auto path = syntax.path.valueText();
    if (path.length() < 3)
        return {};

    return path.substr(1, path.length() - 2);
}

void SourceLoader::addLibraryMaps(std::string_view pattern, const fs::path& basePath,
                                  const Bag& optionBag) {
    flat_hash_set<std::string> seenMaps;
    addLibraryMapsInternal(pattern, basePath, optionBag, /* expandEnvVars */ false, seenMaps);
}

void SourceLoader::addSeparateUnit(std::span<const std::string> filePatterns,
                                   const std::vector<std::string>& includePaths,
                                   std::vector<std::string> defines, const std::string& libraryName,
                                   std::vector<std::string> warningOptions,
                                   const fs::path& basePath) {
    SmallVector<fs::path> includeDirs;
    for (auto& str : includePaths) {
        std::error_code ec;
        svGlob(basePath, str, GlobMode::Directories, includeDirs, /* expandEnvVars */ false, ec);
        if (ec) {
            addError(str, ec);
        }
    }

    auto& unit = unitEntries.emplace_back();
    unit.defines = std::move(defines);
    unit.warningOptions = std::move(warningOptions);
    unit.library = getOrAddLibrary(libraryName);

    unit.includePaths.reserve(unit.includePaths.size() + includeDirs.size());
    for (auto&& path : includeDirs) {
        unit.includePaths.push_back(std::move(path));
    }

    const bool isLibraryFile = unit.library != nullptr;
    for (auto& pattern : filePatterns) {
        addFilesInternal(pattern, basePath, isLibraryFile, unit.library, &unit,
                         /* expandEnvVars */ false);
    }
}

void SourceLoader::addLibraryMapsInternal(std::string_view pattern, const fs::path& basePath,
                                          const Bag& optionBag, bool expandEnvVars,
                                          flat_hash_set<std::string>& seenMaps) {
    SmallVector<fs::path> filePaths;
    std::error_code ec;
    svGlob(basePath, pattern, GlobMode::Files, filePaths, expandEnvVars, ec);

    if (ec) {
        addError(pattern, ec);
        return;
    }

    for (auto& path : filePaths) {
        auto buffer = sourceManager.readSource(getU8Str(path));
        if (!buffer) {
            addError(path, buffer.error());
            continue;
        }

        if (!seenMaps.insert(getU8Str(path)).second) {
            errors.emplace_back(
                fmt::format("library map '{}' includes itself recursively", getU8Str(path)));
            continue;
        }

        auto tree = SyntaxTree::fromLibraryMapBuffer(*buffer, sourceManager, optionBag);
        libraryMapTrees.push_back(tree);

        auto parentPath = path.parent_path();
        for (auto member : tree->root().as<LibraryMapSyntax>().members) {
            switch (member->kind) {
                case SyntaxKind::ConfigDeclaration:
                case SyntaxKind::EmptyMember:
                    break;
                case SyntaxKind::LibraryIncludeStatement: {
                    auto spec = getPathFromSpec(
                        *member->as<LibraryIncludeStatementSyntax>().filePath);
                    if (!spec.empty()) {
                        addLibraryMapsInternal(spec, parentPath, optionBag,
                                               /* expandEnvVars */ true, seenMaps);
                    }
                    break;
                }
                case SyntaxKind::LibraryDeclaration:
                    createLibrary(member->as<LibraryDeclarationSyntax>(), parentPath);
                    break;
                default:
                    SLANG_UNREACHABLE;
            }
        }

        seenMaps.erase(getU8Str(path));
    }
}

std::vector<SourceBuffer> SourceLoader::loadSources() {
    std::vector<SourceBuffer> results;
    results.reserve(fileEntries.size());

    for (auto& entry : fileEntries) {
        SourceManager::BufferOrError buffer;
        if (!entry.preloadedBuffer)
            buffer = sourceManager.readSource(getU8Str(entry.path), entry.library);
        else
            buffer = entry.preloadedBuffer;

        if (!buffer)
            addError(entry.path, buffer.error());
        else
            results.push_back(*buffer);
    }

    return results;
}

SourceBuffer SourceLoader::findBuffer(std::string_view name) const {
    for (auto& dir : searchDirectories) {
        fs::path path(dir);
        path /= name;

        for (auto& ext : searchExtensions) {
            path.replace_extension(ext);
            if (!sourceManager.isCached(getU8Str(path))) {
                // This file is never part of a library because if
                // it was we would have already loaded it earlier.
                auto readResult = sourceManager.readSource(getU8Str(path));
                if (readResult) {
                    return *readResult;
                }
            }
        }
    }
    return {};
}

SourceLoader::SyntaxTreeList SourceLoader::loadAndParseSources(const Bag& optionBag,
                                                               ThreadPool* pool) {
    SyntaxTreeList syntaxTrees;
    std::vector<SourceBuffer> singleUnitBuffers;
    std::vector<SourceBuffer> deferredLibBuffers;
    std::span<const DefineDirectiveSyntax* const> inheritedMacros;
    flat_hash_map<const UnitEntry*, std::vector<SourceBuffer>> unitToBufferMap;
    flat_hash_map<const SourceLibrary*, std::vector<SourceBuffer>> singleUnitLibBuffers;

    const size_t fileEntryCount = fileEntries.size();
    syntaxTrees.reserve(fileEntryCount);
    singleUnitBuffers.reserve(fileEntryCount);
    deferredLibBuffers.reserve(fileEntryCount);

    auto srcOptions = optionBag.getOrDefault<SourceOptions>();

    auto handleLoadResult = [&](LoadResult&& result) {
        switch (result.index()) {
            case 0:
                // File was loaded and parsed independently.
                syntaxTrees.emplace_back(std::get<0>(std::move(result)));
                break;
            case 1: {
                // File was loaded but it's a library file and we
                // need to wait to include it in a parse operation.
                auto [buffer, isDeferredLib] = std::get<1>(result);
                if (isDeferredLib)
                    deferredLibBuffers.push_back(buffer);
                else if (buffer.library)
                    singleUnitLibBuffers[buffer.library].push_back(buffer);
                else
                    singleUnitBuffers.push_back(buffer);
                break;
            }
            case 2: {
                // Error occurred.
                auto [entry, code] = std::get<2>(result);
                addError(fs::path(entry->path), code);
                break;
            }
            case 3: {
                // File is part of a separate unit.
                auto [buffer, unit] = std::get<3>(result);
                SLANG_ASSERT(unit != nullptr);
                unitToBufferMap[unit].push_back(buffer);
                break;
            }
        }
    };

    auto parseSingleUnit = [&] {
        // If we waited to parse direct buffers due to wanting a single unit, parse that unit now.
        if (!singleUnitBuffers.empty()) {
            auto tree = SyntaxTree::fromBuffers(singleUnitBuffers, sourceManager, optionBag);
            if (srcOptions.onlyLint)
                tree->isLibraryUnit = true;

            syntaxTrees.emplace_back(std::move(tree));
            inheritedMacros = syntaxTrees.back()->getDefinedMacros();
        }

        // Parse each named-library group that was deferred due to single-unit mode
        // into its own tree, preserving the per-library boundary.
        for (auto& [lib, buffers] : singleUnitLibBuffers) {
            auto tree = SyntaxTree::fromBuffers(buffers, sourceManager, optionBag, inheritedMacros);
            tree->isLibraryUnit = true;
            syntaxTrees.emplace_back(std::move(tree));
        }
    };

    auto parseSeparateUnit = [&](const UnitEntry& unit, const std::vector<SourceBuffer>& buffers) {
        auto unitOptions = optionBag;
        auto& ppOptions = unitOptions.insertOrGet<parsing::PreprocessorOptions>();
        ppOptions.predefines.insert(ppOptions.predefines.end(), unit.defines.begin(),
                                    unit.defines.end());
        ppOptions.additionalIncludePaths.insert(ppOptions.additionalIncludePaths.end(),
                                                unit.includePaths.begin(), unit.includePaths.end());

        auto tree = SyntaxTree::fromBuffers(buffers, sourceManager, unitOptions, inheritedMacros);
        tree->isLibraryUnit = srcOptions.onlyLint || unit.library != nullptr;
        return tree;
    };

    if (pool && fileEntries.size() >= MinFilesForThreading) {
        // If there are enough files to parse and a thread pool has been
        // provided, do the parsing in parallel.
        std::vector<LoadResult> loadResults;
        loadResults.resize(fileEntries.size());

        // Load all source files that were specified on the command line
        // or via library maps.
        pool->detach_loop(size_t(0), fileEntries.size(), [&](size_t i) {
            loadResults[i] = loadAndParse(fileEntries[i], optionBag, srcOptions,
                                          static_cast<uint32_t>(i));
        });
        pool->wait();

        for (auto&& result : loadResults)
            handleLoadResult(std::move(result));

        parseSingleUnit();

        // Parse separate unit groups into their own syntax trees.
        if (!unitToBufferMap.empty()) {
            std::vector<std::pair<const UnitEntry* const, std::vector<SourceBuffer>>*> unitList;
            unitList.reserve(unitToBufferMap.size());
            for (auto& pair : unitToBufferMap)
                unitList.push_back(&pair);

            const size_t numTrees = syntaxTrees.size();
            syntaxTrees.resize(numTrees + unitList.size());

            pool->detach_loop(size_t(0), unitList.size(), [&](size_t i) {
                syntaxTrees[i + numTrees] = parseSeparateUnit(*unitList[i]->first,
                                                              unitList[i]->second);
            });
            pool->wait();
        }

        // If we deferred libraries due to wanting to inherit macros, parse them now.
        if (!deferredLibBuffers.empty()) {
            const size_t numTrees = syntaxTrees.size();
            syntaxTrees.resize(numTrees + deferredLibBuffers.size());

            pool->detach_loop(size_t(0), deferredLibBuffers.size(), [&](size_t i) {
                auto tree = SyntaxTree::fromBuffer(deferredLibBuffers[i], sourceManager, optionBag,
                                                   inheritedMacros);
                tree->isLibraryUnit = true;
                syntaxTrees[i + numTrees] = std::move(tree);
            });
            pool->wait();
        }
    }
    else {
        // Load all source files that were specified on the command line
        // or via library maps.
        for (auto& entry : fileEntries)
            handleLoadResult(loadAndParse(entry, optionBag, srcOptions));

        parseSingleUnit();

        // Parse separate unit groups into their own syntax trees.
        if (!unitToBufferMap.empty()) {
            for (auto& [unit, buffers] : unitToBufferMap)
                syntaxTrees.emplace_back(parseSeparateUnit(*unit, buffers));
        }

        // If we deferred libraries due to wanting to inherit macros, parse them now.
        if (!deferredLibBuffers.empty()) {
            for (auto& buffer : deferredLibBuffers) {
                auto tree = SyntaxTree::fromBuffer(buffer, sourceManager, optionBag,
                                                   inheritedMacros);
                tree->isLibraryUnit = true;
                syntaxTrees.emplace_back(std::move(tree));
            }
        }
    }

    if (!searchDirectories.empty()) {
        loadTrees(
            syntaxTrees, [this](std::string_view name) { return findBuffer(name); }, sourceManager,
            optionBag, inheritedMacros, pool);
    }

    // Collect per-buffer warning options from all separate compilation units.
    bufferWarningOptions.clear();
    for (auto& [unit, buffers] : unitToBufferMap) {
        if (!unit->warningOptions.empty()) {
            for (const auto& buf : buffers)
                bufferWarningOptions.emplace(buf.id, unit->warningOptions);
        }
    }

    return syntaxTrees;
}

void SourceLoader::loadTrees(SyntaxTreeList& syntaxTrees,
                             function_ref<SourceBuffer(std::string_view)> findBufferFunc,
                             SourceManager& sourceManager, const Bag& optionBag,
                             std::span<const DefineDirectiveSyntax* const> inheritedMacros,
                             ThreadPool* pool) {
    flat_hash_set<std::string_view> knownNames;
    flat_hash_set<std::string_view> missingNames;
    struct PendingLoad {
        std::string_view name;
        std::shared_ptr<SyntaxTree> tree;
    };

    std::vector<PendingLoad> worklist;
    auto srcOptions = optionBag.getOrDefault<SourceOptions>();

    auto addKnownNames = [&](const std::shared_ptr<SyntaxTree>& tree) {
        auto& meta = tree->getMetadata();
        meta.visitDeclaredSymbols([&](std::string_view name) {
            knownNames.emplace(name);
            missingNames.erase(name);
        });
    };

    auto findMissingNames = [&](const std::shared_ptr<SyntaxTree>& tree) {
        auto& meta = tree->getMetadata();
        meta.visitReferencedSymbols(
            [&](parsing::Token token) {
                auto name = token.valueText();
                if (!knownNames.contains(name) && missingNames.emplace(name).second)
                    worklist.push_back({name, nullptr});
            },
            srcOptions.lookUpInterfacePorts);
    };

    // Initial pass: index existing trees and find what's missing
    for (auto& tree : syntaxTrees)
        addKnownNames(tree);
    for (auto& tree : syntaxTrees)
        findMissingNames(tree);

    auto parseBuffer = [&](const SourceBuffer& buffer) {
        auto tree = SyntaxTree::fromBuffer(buffer, sourceManager, optionBag, inheritedMacros);
        tree->isLibraryUnit = true;
        return tree;
    };

    auto addTree = [&](std::shared_ptr<SyntaxTree> tree) {
        auto& addedTree = syntaxTrees.emplace_back(std::move(tree));
        addKnownNames(addedTree);
        findMissingNames(addedTree);
    };

    // The worklist is a LIFO stack. Parsed batches are committed one tree at a time so
    // newly discovered names can take precedence over older pending loads.
    while (!worklist.empty()) {
        if (!pool || worklist.size() < MinFilesForThreading) {
            auto load = std::move(worklist.back());
            worklist.pop_back();

            if (knownNames.contains(load.name))
                continue;

            if (load.tree)
                addTree(std::move(load.tree));
            else if (auto buffer = findBufferFunc(load.name))
                addTree(parseBuffer(buffer));
            continue;
        }

        std::vector<PendingLoad> batch;
        batch.swap(worklist);

        // Fill buffers before launching workers so findBufferFunc is only called here.
        std::vector<SourceBuffer> buffers(batch.size());
        for (size_t i = 0; i < batch.size(); i++) {
            if (!batch[i].tree && !knownNames.contains(batch[i].name))
                buffers[i] = findBufferFunc(batch[i].name);
        }

        pool->detach_loop(size_t(0), batch.size(), [&](size_t i) {
            if (buffers[i])
                batch[i].tree = parseBuffer(buffers[i]);
        });
        pool->wait();

        for (size_t i = batch.size(); i-- > 0;) {
            if (!batch[i].tree || knownNames.contains(batch[i].name))
                continue;

            addTree(std::move(batch[i].tree));
            if (!worklist.empty()) {
                std::vector<PendingLoad> newLoads;
                newLoads.swap(worklist);

                // Keep the new work above older parsed loads on the stack.
                for (size_t j = 0; j < i; j++) {
                    if (batch[j].tree && !knownNames.contains(batch[j].name))
                        worklist.push_back(std::move(batch[j]));
                }

                worklist.insert(worklist.end(), std::make_move_iterator(newLoads.begin()),
                                std::make_move_iterator(newLoads.end()));
                break;
            }
        }
    }
}

SourceLibrary* SourceLoader::getOrAddLibrary(std::string_view name) {
    if (name.empty())
        return nullptr;

    auto nameStr = std::string(name);
    auto& lib = libraries[nameStr];
    if (!lib)
        lib = std::make_unique<SourceLibrary>(std::move(nameStr), (int)libraries.size());

    return lib.get();
}

void SourceLoader::addFilesInternal(std::string_view pattern, const fs::path& basePath,
                                    bool isLibraryFile, const SourceLibrary* library,
                                    const UnitEntry* unit, bool expandEnvVars) {
    SmallVector<fs::path> files;
    std::error_code ec;
    auto rank = svGlob(basePath, pattern, GlobMode::Files, files, expandEnvVars, ec);

    if (ec && !dirPrefixes.empty()) {
        // The file was not found at the given path; try prepending each
        // registered directory prefix in the order they were added.
        auto patternStr = "/"s + std::string(pattern);
        for (auto& prefix : dirPrefixes) {
            SmallVector<fs::path> prefixed;
            std::error_code prefixEc;
            auto prefixRank = svGlob(basePath, prefix + patternStr, GlobMode::Files, prefixed,
                                     expandEnvVars, prefixEc);
            if (!prefixEc) {
                files = std::move(prefixed);
                rank = prefixRank;
                ec.clear();
                break;
            }
        }
    }

    if (ec) {
        addError(pattern, ec);
        return;
    }

    fileEntries.reserve(fileEntries.size() + files.size());
    for (auto&& path : files) {
        auto [it, inserted] = fileEntryMap.emplace(path, fileEntries.size());
        if (inserted) {
            fileEntries.emplace_back(std::move(path), isLibraryFile, library, unit, rank);
        }
        else {
            // If this file is supposed to be in a separate unit but is already
            // included elsewhere we should error.
            auto& entry = fileEntries[it->second];
            if (unit || entry.unit) {
                errors.emplace_back(
                    fmt::format("'{}': included in multiple compilation units", getU8Str(path)));
                continue;
            }

            // If any of the times we see this is entry is for a non-library file,
            // then it's always a non-library file, hence the &=.
            entry.isLibraryFile &= isLibraryFile;

            if (library) {
                if (!entry.library || rank < entry.libraryRank) {
                    entry.library = library;
                    entry.libraryRank = rank;
                    entry.secondLib = nullptr;
                }
                else if (rank == entry.libraryRank) {
                    entry.secondLib = library;
                }
            }
        }
    }
}

void SourceLoader::createLibrary(const LibraryDeclarationSyntax& syntax, const fs::path& basePath) {
    auto libName = syntax.name.valueText();
    if (libName.empty())
        return;

    auto library = getOrAddLibrary(libName);
    for (auto filePath : syntax.filePaths) {
        auto spec = getPathFromSpec(*filePath);
        if (!spec.empty()) {
            addFilesInternal(spec, basePath, /* isLibraryFile */ true, library, nullptr,
                             /* expandEnvVars */ true);
        }
    }

    if (syntax.incDirClause) {
        for (auto filePath : syntax.incDirClause->filePaths) {
            auto spec = getPathFromSpec(*filePath);
            if (!spec.empty()) {
                SmallVector<fs::path> dirs;
                std::error_code ec;
                svGlob(basePath, spec, GlobMode::Directories, dirs,
                       /* expandEnvVars */ true, ec);

                if (ec) {
                    addError(spec, ec);
                }
                else {
                    auto& lid = library->includeDirs;
                    lid.reserve(lid.size() + dirs.size());
                    for (auto& dir : dirs) {
                        lid.push_back(sourceManager.internPath(getU8Str(dir)));
                    }
                }
            }
        }
    }
}

SourceLoader::LoadResult SourceLoader::loadAndParse(const FileEntry& entry, const Bag& optionBag,
                                                    const SourceOptions& srcOptions,
                                                    uint32_t fileSortKey) {
    if (entry.secondLib) {
        std::lock_guard<std::mutex> lock(errorsMutex);
        errors.emplace_back(fmt::format("'{}': file matches multiple libraries ('{}' and '{}')",
                                        getU8Str(entry.path), entry.library->name,
                                        entry.secondLib->name));
    }

    SourceManager::BufferOrError buffer;
    if (entry.preloadedBuffer)
        buffer = entry.preloadedBuffer;
    else
        buffer = sourceManager.readSource(getU8Str(entry.path), entry.library, fileSortKey);

    if (!buffer)
        return std::pair{&entry, buffer.error()};

    if (entry.isLibraryFile)
        sourceManager.setBufferKind(buffer->id, SourceManager::BufferKind::LibraryFile);

    if (entry.unit) {
        return std::pair{*buffer, entry.unit};
    }
    else if (!entry.isLibraryFile && srcOptions.singleUnit) {
        // If this file was directly specified (i.e. not via
        // a library mapping) and we're in single-unit mode,
        // collect it for later parsing.
        return std::pair{*buffer, false};
    }
    else if (srcOptions.librariesInheritMacros) {
        // If libraries inherit macros then we can't parse here,
        // we need to wait for the main compilation unit to be parsed.
        SLANG_ASSERT(entry.isLibraryFile);
        return std::pair{*buffer, true};
    }
    else {
        // Otherwise we can parse right away.
        auto tree = SyntaxTree::fromBuffer(*buffer, sourceManager, optionBag);
        if (entry.isLibraryFile || srcOptions.onlyLint)
            tree->isLibraryUnit = true;

        return tree;
    }
}

void SourceLoader::addError(const std::filesystem::path& path, std::error_code ec) {
    std::lock_guard<std::mutex> lock(errorsMutex);
    errors.emplace_back(fmt::format("'{}': {}", getU8Str(path), ec.message()));
}

} // namespace slang::driver
