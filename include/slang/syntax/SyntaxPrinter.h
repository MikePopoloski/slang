//------------------------------------------------------------------------------
//! @file SyntaxPrinter.h
//! @brief Support for printing syntax nodes and tokens
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <string>

#include "slang/parsing/Token.h"

namespace slang {
class SourceManager;
}

namespace slang::syntax {

class SyntaxNode;
class SyntaxTree;

/// Provides support for printing tokens, trivia, or whole syntax trees
/// back to source code.
class SLANG_EXPORT SyntaxPrinter {
public:
    /// Construct a printer that prints tokens from any source location.
    SyntaxPrinter() = default;

    /// Construct a printer with configurable macro and include expansion.
    explicit SyntaxPrinter(const SourceManager& sourceManager);

    /// Append raw text to the buffer.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& append(std::string_view text);

    /// Print the provided @a trivia to the internal buffer.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& print(parsing::Trivia trivia);

    /// Print the provided @a token to the internal buffer.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& print(parsing::Token token);

    /// Print the provided @a node to the internal buffer.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& print(const SyntaxNode& node);

    /// Print the leading comments and trivia for the provided @a node.
    /// This will attempt to grab the leading trivia that is intended to provide info for this
    /// syntax node. This includes doc comments, but also other typical annotation styles. See
    /// SyntaxPrinterTests.cpp for more detail.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& printLeadingComments(const SyntaxNode& node);

    /// Print the provided @a node to the internal buffer, with the leading comments and trivia on
    /// the primary node. See @a printLeadingComments for detail on what is considered a leading
    /// comment.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& printWithLeadingComments(const SyntaxNode& node);

    /// Print the provided @a node to the internal buffer, excluding any leading trivia.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& printExcludingLeadingComments(const SyntaxNode& node);

    /// Print the provided @a tree to the internal buffer.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& print(const SyntaxTree& tree);

    /// Sets whether to include trivia when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeTrivia(bool include) {
        includeTrivia = include;
        return *this;
    }

    /// Sets whether to include missing (automatically inserted) nodes when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeMissing(bool include) {
        includeMissing = include;
        return *this;
    }

    /// Sets whether to include skipped (due to some sort of error) nodes when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeSkipped(bool include) {
        includeSkipped = include;
        return *this;
    }

    /// Sets whether to include preprocessor directives when printing syntax.
    /// For controlling expansion of macros, includes, and conditionals, use
    /// `setExpandIncludes`, `setExpandMacros`, and `setExpandConditionals`.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeDirectives(bool include) {
        includeDirectives = include;
        return *this;
    }

    /// Sets whether to expand include directives when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setExpandIncludes(bool expand) {
        expandIncludes = expand;
        return *this;
    }

    /// Sets whether to expand macro directives when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setExpandMacros(bool expand) {
        expandMacros = expand;
        return *this;
    }

    /// Sets whether to expand conditional directives when printing syntax, which omits
    /// the lines of the directives themselves along with the text of their inactive branches.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setExpandConditionals(bool expand) {
        expandConditionals = expand;
        return *this;
    }

    /// Sets whether to include macro definition and undefinition directives when printing
    /// syntax. Has no effect unless directives are included via @a setIncludeDirectives.
    /// When excluded, the rest of each directive's line is omitted with it.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeMacroDefinitions(bool include) {
        includeMacroDefinitions = include;
        return *this;
    }

    /// Sets whether to include comments when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeComments(bool include) {
        includeComments = include;
        return *this;
    }

    /// Sets whether to include source information when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setIncludeSource(bool include) {
        includeSource = include;
        return *this;
    }

    /// Sets whether to emit `line directives that preserve the source file names and
    /// line numbers of printed tokens when the output is parsed again. Requires a source
    /// manager. Existing line directives are dropped since their effect is already
    /// reflected in the generated ones. When combined with @a setIncludeSource the
    /// source comments are placed alongside the generated directives.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setEmitLineDirectives(bool emit) {
        emitLineDirectives = emit;
        return *this;
    }

    /// Sets whether to squash adjacent newlines down into one when printing syntax.
    /// @return a reference to this object, to allow chaining additional method calls.
    SyntaxPrinter& setSquashNewlines(bool include) {
        squashNewlines = include;
        return *this;
    }

    /// @return a copy of the internal text buffer.
    std::string str() const { return buffer; }
    std::string_view view() const { return buffer; }

    /// A helper method that assists in printing an entire syntax tree back to source
    /// text. A SyntaxPrinter with useful defaults is constructed, the tree is printed,
    /// and the resulting text is returned.
    static std::string printFile(const SyntaxTree& tree);

private:
    // Print a token, optionally synchronizing the output's line mapping to it first.
    void print(parsing::Token token, bool syncLine);

    // Emit a line directive if the output's logical position doesn't match location.
    void printLineDirective(SourceLocation location);

    // Whether the syntax is a conditional or macro definition directive that
    // the current options omit along with the rest of its line.
    bool isEvaluated(const SyntaxNode& syntax) const;

    bool shouldPrint(const SyntaxNode& syntax) const;
    bool shouldPrint(SourceLocation loc) const;

    std::string buffer;
    std::string_view currentFileName;

    // Source buffer of the last token mapped by a line directive.
    BufferID lineBuffer;

    // Logical line number at the end of the output, as a reader of it would compute.
    size_t outputLine = 0;

    // The last newline character printed if it could still pair with the next
    // one to form a single line ending, otherwise zero.
    char pendingNewline = 0;

    // Set while printing the tokens of a directive after its first one.
    bool inDirective = false;

    // Set after omitting an evaluated directive, to drop what trails it on its line.
    bool skipRestOfLine = false;

    const SourceManager* sourceManager = nullptr;
    bool includeTrivia = true;
    bool includeMissing = false;
    bool includeSkipped = false;
    bool includeDirectives = false;
    bool expandIncludes = false;
    bool expandMacros = false;
    bool expandConditionals = false;
    bool includeMacroDefinitions = true;
    bool includeComments = true;
    bool includeSource = false;
    bool squashNewlines = true;
    bool emitLineDirectives = false;
};

} // namespace slang::syntax
