//------------------------------------------------------------------------------
// SyntaxPrinter.cpp
// Support for printing syntax nodes and tokens
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/syntax/SyntaxPrinter.h"

#include "fmt/format.h"

#include "slang/parsing/ParserMetadata.h"
#include "slang/parsing/Token.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxNode.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/SourceLocation.h"
#include "slang/text/SourceManager.h"
#include "slang/util/Util.h"

namespace slang::syntax {

using namespace parsing;

SyntaxPrinter::SyntaxPrinter(const SourceManager& sourceManager) : sourceManager(&sourceManager) {
}

SyntaxPrinter& SyntaxPrinter::print(Trivia trivia) {
    if (skipRestOfLine) {
        if (trivia.kind == TriviaKind::Whitespace || trivia.kind == TriviaKind::LineComment ||
            trivia.kind == TriviaKind::BlockComment) {
            return *this;
        }

        // A directive's own leading trivia can still be on the line being skipped.
        if (trivia.kind != TriviaKind::Directive)
            skipRestOfLine = false;
    }

    switch (trivia.kind) {
        case TriviaKind::Directive: {
            auto& syntax = *trivia.syntax();
            if (!shouldPrint(syntax)) {
                auto leading = syntax.getFirstToken().trivia();
                size_t count = leading.size();

                // An evaluated directive takes the rest of its line with it,
                // meaning its indentation and anything trailing it.
                const bool wholeLine = isEvaluated(syntax);
                while (wholeLine && count && leading[count - 1].kind == TriviaKind::Whitespace)
                    count--;

                for (size_t i = 0; i < count; i++)
                    print(leading[i]);
                skipRestOfLine = wholeLine;
                break;
            }

            // A line directive ahead of a branch directive could land in an inactive
            // region, where it would be ignored when the output is parsed again.
            bool syncLine = !ConditionalBranchDirectiveSyntax::isKind(syntax.kind) &&
                            !UnconditionalBranchDirectiveSyntax::isKind(syntax.kind);
            bool wasInDirective = std::exchange(inDirective, false);
            for (auto it = syntax.tokens_begin(); it != syntax.tokens_end(); ++it) {
                print(*it, syncLine);
                syncLine = false;
                inDirective = true;
            }
            inDirective = wasInDirective;
            break;
        }
        case TriviaKind::SkippedSyntax:
            if (includeSkipped)
                print(*trivia.syntax());
            break;
        case TriviaKind::SkippedTokens:
            if (includeSkipped) {
                for (Token t : trivia.getSkippedTokens())
                    print(t);
            }
            break;
        case TriviaKind::DisabledText:
            if (includeSkipped)
                append(trivia.getRawText());
            break;
        case TriviaKind::LineComment:
            if (!includeComments && inDirective && trivia.getRawText().ends_with('\\')) {
                // The continuation belongs to the directive even when its comment is removed.
                append("\\");
                break;
            }
            [[fallthrough]];
        case TriviaKind::BlockComment:
            if (!includeComments)
                break;
            [[fallthrough]];
        default:
            append(trivia.getRawText());
            break;
    }
    return *this;
}

SyntaxPrinter& SyntaxPrinter::print(Token token) {
    print(token, !inDirective);
    return *this;
}

void SyntaxPrinter::print(Token token, bool syncLine) {
    auto location = token.location();
    bool excluded = !shouldPrint(location);

    if (!excluded && sourceManager && includeSource && !emitLineDirectives) {
        std::string_view fileName = sourceManager->getFileName(location);
        if (fileName != currentFileName) {
            auto lineNumber = sourceManager->getLineNumber(location);
            append(fmt::format("\n// {}:{}\n", fileName, lineNumber));
            currentFileName = fileName;
        }
    }

    if (includeTrivia) {
        if (!sourceManager) {
            for (const auto& t : token.trivia())
                print(t);
        }
        else {
            // Exclude any trivia that is from a preprocessed location based on our flags.
            // In order to know that we need to skip over any trivia that is implicitly
            // located relative to something ahead of it (a directive or the token itself).
            SmallVector<Trivia> pending;
            for (const auto& trivia : token.trivia()) {
                pending.push_back(trivia);
                auto loc = trivia.getExplicitLocation();
                if (loc) {
                    if (shouldPrint(*loc)) {
                        for (auto& t : pending)
                            print(t);
                    }
                    else {
                        // If this is a directive or skipped trivia we may still
                        // need to print part of it even if the leading trivia
                        // is from a preprocessed location that we're skipping.
                        if (trivia.kind == TriviaKind::Directive ||
                            trivia.kind == TriviaKind::SkippedSyntax ||
                            trivia.kind == TriviaKind::SkippedTokens) {
                            print(trivia);
                        }
                    }
                    pending.clear();
                }
            }

            if (!excluded) {
                for (auto& t : pending)
                    print(t);
            }
        }
    }

    skipRestOfLine = false;
    if (!excluded && (includeMissing || !token.isMissing())) {
        if (syncLine && emitLineDirectives && sourceManager && !token.isMissing())
            printLineDirective(location);
        append(token.rawText());
    }
}

void SyntaxPrinter::printLineDirective(SourceLocation location) {
    if (!location || location == SourceLocation::NoLocation)
        return;

    location = sourceManager->getFullyExpandedLoc(location);
    auto lineNumber = sourceManager->getLineNumber(location);
    if (!lineNumber)
        return;

    auto fileName = sourceManager->getFileName(location);
    if (fileName == currentFileName && lineNumber == outputLine &&
        location.buffer() == lineBuffer) {
        return;
    }

    // The level marks entering an include file (1), returning from one (2), or neither (0).
    int level = 0;
    if (location.buffer() != lineBuffer) {
        if (sourceManager->getIncludedFrom(location.buffer()))
            level = 1;

        auto ancestor = sourceManager->getIncludedFrom(lineBuffer);
        while (ancestor) {
            ancestor = sourceManager->getFullyExpandedLoc(ancestor);
            if (ancestor.buffer() == location.buffer()) {
                level = 2;
                break;
            }
            ancestor = sourceManager->getIncludedFrom(ancestor.buffer());
        }
    }

    std::string escapedName;
    for (char c : fileName) {
        // Control characters are octal escaped; non-ASCII bytes pass through unchanged.
        auto uc = static_cast<unsigned char>(c);
        if (uc < 0x20 || uc == 0x7f) {
            escapedName += fmt::format("\\{:03o}", unsigned(uc));
        }
        else {
            if (c == '\\' || c == '"')
                escapedName += '\\';
            escapedName += c;
        }
    }

    // Keep indentation with the token rather than on the line before its directive.
    size_t lineStart = buffer.find_last_of("\r\n");
    lineStart = lineStart == std::string::npos ? 0 : lineStart + 1;
    std::string indentation;
    if (buffer.find_first_not_of(" \t", lineStart) == std::string::npos) {
        indentation = buffer.substr(lineStart);
        buffer.resize(lineStart);
    }

    if (!buffer.empty() && buffer.back() != '\n' && buffer.back() != '\r')
        buffer.append("\n");
    if (includeSource && fileName != currentFileName)
        buffer.append(fmt::format("// {}:{}\n", escapedName, lineNumber));
    buffer.append(fmt::format("`line {} \"{}\" {}\n", lineNumber, escapedName, level));
    buffer.append(indentation);

    currentFileName = fileName;
    lineBuffer = location.buffer();
    outputLine = lineNumber;
    pendingNewline = 0;
}

SyntaxPrinter& SyntaxPrinter::print(const SyntaxNode& node) {
    size_t childCount = node.getChildCount();
    for (size_t i = 0; i < childCount; i++) {
        if (auto childNode = node.childNode(i); childNode)
            print(*childNode);
        else if (auto token = node.childToken(i); token)
            print(token);
    }
    return *this;
}

SyntaxPrinter& SyntaxPrinter::printLeadingComments(const SyntaxNode& node) {
    auto triviaSpan = node.getFirstToken().trivia();
    using Iterator = decltype(triviaSpan)::iterator;
    std::optional<Iterator> lastComment;
    std::optional<Iterator> leadingCommentStart;

    // Walk backwards through trivia until
    // - block comment
    // - double new line after seeing a comment
    // This misses leading trivia at first line, although that's typically for license/file
    auto findDocBoundary = [&]() {
        bool lastIsNewline = false;
        for (auto it = triviaSpan.rbegin(); it != triviaSpan.rend(); it++) {
            const auto& trivia = *it;
            switch (trivia.kind) {
                case TriviaKind::EndOfLine:
                    if (lastIsNewline && lastComment) {
                        // found a double newline after a comment, stop here
                        return;
                    }
                    leadingCommentStart = lastComment;
                    lastIsNewline = true;
                    break;
                case TriviaKind::BlockComment:
                    // the first block comment is the start
                    leadingCommentStart = it.base() - 1;
                    return;
                case TriviaKind::LineComment:
                    lastComment = it.base() - 1;
                    [[fallthrough]];
                default:
                    lastIsNewline = false;
            }
        }
    };
    findDocBoundary();

    if (leadingCommentStart) {
        for (auto it = *leadingCommentStart; it != triviaSpan.end(); it++) {
            print(*it);
        }
    }

    return *this;
}

SyntaxPrinter& SyntaxPrinter::printExcludingLeadingComments(const SyntaxNode& node) {
    if (!includeTrivia) {
        print(node);
        return *this;
    }

    auto it = node.tokens_begin();
    auto end = node.tokens_end();

    if (it == end)
        return *this;

    // Print first token without leading trivia
    includeTrivia = false;
    print(*it);
    includeTrivia = true;

    for (++it; it != end; ++it) {
        print(*it);
    }

    return *this;
}

SyntaxPrinter& SyntaxPrinter::printWithLeadingComments(const SyntaxNode& node) {
    printLeadingComments(node);
    printExcludingLeadingComments(node);
    return *this;
}

SyntaxPrinter& SyntaxPrinter::print(const SyntaxTree& tree) {
    print(tree.root());
    if (tree.root().kind != SyntaxKind::CompilationUnit && tree.getMetadata().eofToken)
        print(tree.getMetadata().eofToken);
    return *this;
}

std::string SyntaxPrinter::printFile(const SyntaxTree& tree) {
    return SyntaxPrinter(tree.sourceManager())
        .setIncludeDirectives(true)
        .setIncludeSkipped(true)
        .setIncludeTrivia(true)
        .setSquashNewlines(false)
        .print(tree)
        .str();
}

SyntaxPrinter& SyntaxPrinter::append(std::string_view text) {
    size_t start = buffer.size();
    if (squashNewlines) {
        bool carriage = false;
        bool newline = false;
        size_t i = 0;
        for (; i < text.length(); i++) {
            if (text[i] == '\r')
                carriage = true;
            else if (text[i] == '\n')
                newline = true;
            else
                break;
        }

        text = text.substr(i);

        // A blank line after a continued line ends its directive, so it has to be kept.
        // Trailing space is allowed after the continuation by a compat option.
        std::string_view lastLine = buffer;
        bool continued = false;
        if (lastLine.ends_with('\n')) {
            lastLine.remove_suffix(lastLine.ends_with("\r\n") ? 2 : 1);
            while (lastLine.ends_with(' ') || lastLine.ends_with('\t'))
                lastLine.remove_suffix(1);
            continued = lastLine.ends_with('\\');
        }

        if (buffer.empty() || buffer.back() != '\n' || continued) {
            if (carriage)
                buffer.push_back('\r');
            if (newline)
                buffer.push_back('\n');
        }
    }
    buffer.append(text);

    if (emitLineDirectives) {
        for (char c : std::string_view(buffer).substr(start)) {
            if (c != '\n' && c != '\r') {
                pendingNewline = 0;
            }
            else if (pendingNewline && c != pendingNewline) {
                // Second half of a two character line ending.
                pendingNewline = 0;
            }
            else {
                outputLine++;
                pendingNewline = c;
            }
        }
    }
    return *this;
}

bool SyntaxPrinter::shouldPrint(SourceLocation loc) const {
    if (!sourceManager)
        return true;

    if (sourceManager->isMacroLoc(loc)) {
        if (!expandMacros)
            return false;

        if (expandIncludes)
            return true;

        // If we're expanding macros but not includes,
        // we don't want macros invoked in included files to be printed.
        return !sourceManager->isIncludedFileLoc(loc);
    }

    if (sourceManager->isIncludedFileLoc(loc))
        return expandIncludes;

    // Not a preprocessed location, so we should print it.
    return true;
}

bool SyntaxPrinter::isEvaluated(const SyntaxNode& syntax) const {
    if (ConditionalBranchDirectiveSyntax::isKind(syntax.kind) ||
        UnconditionalBranchDirectiveSyntax::isKind(syntax.kind)) {
        return expandConditionals;
    }

    if (syntax.kind == SyntaxKind::DefineDirective || syntax.kind == SyntaxKind::UndefDirective ||
        syntax.kind == SyntaxKind::UndefineAllDirective) {
        return !includeMacroDefinitions;
    }

    return false;
}

bool SyntaxPrinter::shouldPrint(const SyntaxNode& syntax) const {
    if (isEvaluated(syntax))
        return false;

    if (!sourceManager)
        return includeDirectives;

    if (syntax.kind == SyntaxKind::MacroUsage) {
        if (!expandMacros)
            return true;

        if (expandIncludes)
            return false;

        // If we're expanding macros but not includes,
        // we don't want macros invoked in included files to be printed.
        return sourceManager->isIncludedFileLoc(syntax.getFirstToken().location());
    }

    if (syntax.kind == SyntaxKind::IncludeDirective)
        return !expandIncludes;

    if (syntax.kind == SyntaxKind::LineDirective && emitLineDirectives)
        return false;

    return includeDirectives;
}

} // namespace slang::syntax
