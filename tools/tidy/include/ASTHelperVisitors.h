//------------------------------------------------------------------------------
//! @file ASTHelperVisitors.h
//! @brief Reusable AST visitors and functions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "TidyConfig.h"
#include "TidyFactory.h"
#include <filesystem>

#include "slang/ast/ASTVisitor.h"

// Helpers to support --skip-file and --skip-path
#define NEEDS_SKIP_SYMBOL(__symbol) \
    if (skip((__symbol).location))  \
        return;

#define NEEDS_SKIP_STATEMENT(__stmt)      \
    if (skip(__stmt.sourceRange.start())) \
        return;

#define NEEDS_SKIP_NODE(__node)                  \
    if (skip(__node.getFirstToken().location())) \
        return;

// Function that tries to get the name of the variable in an expression
std::optional<std::string_view> getIdentifier(const slang::ast::Expression& expr);

// Function that tries to get the source location of an expression
std::optional<slang::SourceLocation> getExpressionSourceLocation(
    const slang::ast::Expression& expr);

struct TidyVisitor {
protected:
    explicit TidyVisitor(slang::Diagnostics& diagnostics) :
        sourceManager(Registry::getSourceManager()), diags(diagnostics),
        config(Registry::getConfig()) {}

    [[nodiscard]] bool skip(slang::SourceLocation loc) const {
        if (!loc)
            return false;
        auto fileLoc = sourceManager->getFullyExpandedLoc(loc);
        if (!fileLoc)
            return false;
        if (sourceManager->hasLineDirectives(fileLoc.buffer())) {
            std::string_view fileName = sourceManager->getFileName(fileLoc);
            auto it = skipPathCache.find(fileName);
            if (it != skipPathCache.end())
                return it->second;
            bool result = !fileName.empty() && matchesSkipLists(fileName);
            skipPathCache[fileName] = result;
            return result;
        }
        return skip(fileLoc.buffer());
    }

    /// Determines whether diagnostic checks should be skipped for the given
    /// buffer. Returns true if the buffer's resolved filename or directory
    /// matches any of the user-configured exclusion patterns (e.g., skip-files or
    /// skip-paths). Uses a local cache (`skipCache`) to avoid executing slow
    /// filesystem path matches on highly repetitive AST traversal check calls.
    [[nodiscard]] bool skip(slang::BufferID buffer) const {
        if (!buffer)
            return false;

        // Check the cache first to prevent repeated file path resolutions
        auto it = skipCache.find(buffer);
        if (it != skipCache.end())
            return it->second;

        std::string_view filePath = sourceManager->getFilePath(buffer);
        bool result = !filePath.empty() && matchesSkipLists(filePath);
        skipCache[buffer] = result;
        return result;
    }

    [[nodiscard]] bool matchesSkipLists(std::string_view filePath) const {
        std::filesystem::path fsPath(filePath);
        auto file = fsPath.filename().string();
        const auto& skipFiles = config.getSkipFiles();
        return std::find(skipFiles.begin(), skipFiles.end(), file) != skipFiles.end() ||
               config.isInSkippedPath(fsPath);
    }

    slang::not_null<const slang::SourceManager*> sourceManager;
    slang::Diagnostics& diags;
    const TidyConfig& config;
    mutable slang::flat_hash_map<slang::BufferID, bool> skipCache;
    mutable slang::flat_hash_map<std::string_view, bool> skipPathCache;
};

/// ASTVisitor that will collect all identifiers under a node
struct CollectIdentifiers
    : public slang::ast::ASTVisitor<CollectIdentifiers, slang::ast::VisitFlags::AllGood> {
    void handle(const slang::ast::NamedValueExpression& expression) {
        if (auto symbol = expression.getSymbolReference(); symbol) {
            identifiers.push_back(symbol->name);
        }
    }
    std::vector<std::string_view> identifiers;
};

/// ASTVisitor that will try to find the provided name in the identifiers under a node
struct LookupIdentifier
    : public slang::ast::ASTVisitor<LookupIdentifier, slang::ast::VisitFlags::AllGood> {
    explicit LookupIdentifier(const std::string_view& name, const bool exactMatching = true) :
        name(name), exactMatching(exactMatching) {}

    void handle(const slang::ast::NamedValueExpression& expression) {
        if (hasIdentifier(name, exactMatching, expression)) {
            _found = true;
            _foundLocation = getExpressionSourceLocation(expression);
        }
    }

    // Checks if the symbol reference of the expression has the provided name
    static bool hasIdentifier(const std::string_view& name, const bool exactMatching,
                              const slang::ast::NamedValueExpression& expression) {
        auto symbol = expression.getSymbolReference();

        return symbol && exactMatching ? symbol->name == name
                                       : symbol->name.find(name) != std::string_view::npos;
    }

    // Retrieves whether the identifier has been found
    [[nodiscard]] bool found() const { return _found; }

    // Retrieves the identifier location in case it has been found
    std::optional<slang::SourceLocation> foundLocation() const { return _foundLocation; }

    // Resets the state of the visitor, so it can be used again without having to create a new one
    void reset() {
        _found = false;
        _foundLocation = {};
    }

private:
    const std::string_view name;
    const bool exactMatching;
    bool _found = false;
    std::optional<slang::SourceLocation> _foundLocation;
};

/// ASTVisitor that will collect all LHS assignment symbols under a node
struct CollectLHSSymbols
    : public slang::ast::ASTVisitor<CollectLHSSymbols, slang::ast::VisitFlags::AllGood> {
    void handle(const slang::ast::AssignmentExpression& expression) {
        if (const auto symbol = expression.left().getSymbolReference(); symbol)
            symbols.push_back(symbol);
    }

    std::vector<const slang::ast::Symbol*> symbols;
};

/// ASTVisitor that will try to find the provided name in the LHS of an assignment
struct LookupLhsIdentifier
    : public slang::ast::ASTVisitor<LookupLhsIdentifier, slang::ast::VisitFlags::AllGood> {
    explicit LookupLhsIdentifier(const std::string_view& name) : name(name) {}

    void handle(const slang::ast::AssignmentExpression& expression) {
        if (hasIdentifier(name, expression)) {
            _found = true;
            _foundLocation = getExpressionSourceLocation(expression);
        }
    }

    // Checks if the symbol on the LHS of the expression has the provided name
    static bool hasIdentifier(const std::string_view& name,
                              const slang::ast::AssignmentExpression& expression) {
        auto identifier = getIdentifier(expression.left());

        return identifier && identifier.value() == name;
    }

    // Retrieves whether the identifier has been found
    [[nodiscard]] bool found() const { return _found; }

    // Retrieves the identifier location in case it has been found
    std::optional<slang::SourceLocation> foundLocation() const { return _foundLocation; }

    // Resets the state of the visitor, so it can be used again without having to create a new one
    void reset() {
        _found = false;
        _foundLocation = {};
    }

private:
    const std::string_view name;
    bool _found = false;
    std::optional<slang::SourceLocation> _foundLocation;
};
