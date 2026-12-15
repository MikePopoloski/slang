//------------------------------------------------------------------------------
// Preprocessor.cpp
// SystemVerilog preprocessor and directive support
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/parsing/Preprocessor.h"

#include "slang/diagnostics/LexerDiags.h"
#include "slang/diagnostics/PreprocessorDiags.h"
#include "slang/parsing/TokenKind.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/text/Glob.h"
#include "slang/text/SourceManager.h"
#include "slang/util/BumpAllocator.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/String.h"
#include "slang/util/VersionInfo.h"

namespace slang::parsing {

using namespace syntax;

using LF = LexerFacts;

Preprocessor::Preprocessor(SourceManager& sourceManager, BumpAllocator& alloc,
                           Diagnostics& diagnostics, const Bag& options_,
                           std::span<const DefineDirectiveSyntax* const> inheritedMacros) :
    sourceManager(sourceManager), alloc(alloc), diagnostics(diagnostics),
    options(options_.getOrDefault<PreprocessorOptions>()),
    lexerOptions(options_.getOrDefault<LexerOptions>()),
    numberParser(diagnostics, alloc, options.languageVersion) {

    keywordVersionStack.push_back(LF::getDefaultKeywordVersion(options.languageVersion));
    resetAllDirectives();
    undefineAll();

    // Add in any inherited macros that aren't already set in our map.
    for (auto define : inheritedMacros) {
        auto name = define->name.valueText();
        if (!name.empty())
            macros.emplace(name, define);
    }

    // clang-format off
    pragmaProtectHandlers = {
        { "begin", &Preprocessor::handleProtectBegin },
        { "end", &Preprocessor::handleProtectEnd },
        { "begin_protected", &Preprocessor::handleProtectBeginProtected },
        { "end_protected", &Preprocessor::handleProtectEndProtected },
        { "author", &Preprocessor::handleProtectSingleArgIgnore },
        { "author_info", &Preprocessor::handleProtectSingleArgIgnore },
        { "encrypt_agent", &Preprocessor::handleProtectSingleArgIgnore },
        { "encrypt_agent_info", &Preprocessor::handleProtectSingleArgIgnore },
        { "encoding", &Preprocessor::handleProtectEncoding },
        { "data_keyowner", &Preprocessor::handleProtectSingleArgIgnore },
        { "data_method", &Preprocessor::handleProtectSingleArgIgnore },
        { "data_keyname", &Preprocessor::handleProtectSingleArgIgnore },
        { "data_public_key", &Preprocessor::handleProtectKey },
        { "data_decrypt_key", &Preprocessor::handleProtectKey },
        { "data_block", &Preprocessor::handleProtectBlock },
        { "digest_keyowner", &Preprocessor::handleProtectSingleArgIgnore },
        { "digest_key_method", &Preprocessor::handleProtectSingleArgIgnore },
        { "digest_keyname", &Preprocessor::handleProtectSingleArgIgnore },
        { "digest_public_key", &Preprocessor::handleProtectKey },
        { "digest_decrypt_key", &Preprocessor::handleProtectKey },
        { "digest_method", &Preprocessor::handleProtectSingleArgIgnore },
        { "digest_block", &Preprocessor::handleProtectDigestBlock },
        { "key_keyowner", &Preprocessor::handleProtectSingleArgIgnore },
        { "key_method", &Preprocessor::handleProtectSingleArgIgnore },
        { "key_keyname", &Preprocessor::handleProtectSingleArgIgnore },
        { "key_public_key", &Preprocessor::handleProtectKey },
        { "key_block", &Preprocessor::handleProtectBlock },
        { "decrypt_license", &Preprocessor::handleProtectLicense },
        { "runtime_license", &Preprocessor::handleProtectLicense },
        { "comment", &Preprocessor::handleProtectSingleArgIgnore },
        { "reset", &Preprocessor::handleProtectReset },
        { "viewport", &Preprocessor::handleProtectViewport }
    };
    // clang-format on
}

Preprocessor::Preprocessor(const Preprocessor& other) :
    sourceManager(other.sourceManager), alloc(other.alloc), diagnostics(other.diagnostics),
    options(other.options), lexerOptions(other.lexerOptions),
    numberParser(diagnostics, alloc, options.languageVersion) {

    keywordVersionStack.push_back(LF::getDefaultKeywordVersion(options.languageVersion));
}

void Preprocessor::setFilePathMode(bool enable) {
    if (!lexerStack.empty())
        lexerStack.back()->setFilePathMode(enable);
}

void Preprocessor::pushSource(std::string_view source, std::string_view name) {
    auto buffer = sourceManager.assignText(source);
    pushSource(buffer);

    if (!name.empty())
        sourceManager.addLineDirective(SourceLocation(buffer.id, 0), 2, name, 0);
}

void Preprocessor::pushSource(SourceBuffer buffer) {
    SLANG_ASSERT(buffer.id);
    metadata.sourceBufferIds.push_back(buffer.id);

    if (!options.keywordMapping.empty()) {
        std::optional<KeywordVersion> bufVersion;
        auto canonicalPath = sourceManager.getCanonicalPath(buffer.id);
        for (auto& [pattern, version] : options.keywordMapping) {
            if (svGlobMatches(canonicalPath, pattern)) {
                bufVersion = version;
                break;
            }
        }

        if (bufVersion.has_value()) {
            keywordVersionStack.push_back({*bufVersion, KeywordVersionState::Source::Mapping});
        }
        else if (!keywordVersionStack.empty() &&
                 keywordVersionStack.back().source == KeywordVersionState::Source::Mapping) {
            // This new buffer is unmapped so find the last version we were using prior to
            // a forced mapping and use that (i.e. restore it).
            for (auto it = keywordVersionStack.rbegin(); it != keywordVersionStack.rend(); ++it) {
                if (it->source != KeywordVersionState::Source::Mapping) {
                    keywordVersionStack.push_back(
                        {it->version, KeywordVersionState::Source::Restored});
                    break;
                }
            }
        }
    }

    if (options.bufferChangeCB && includeDepth > 0)
        options.bufferChangeCB(buffer.id, false, false);
    lexerStack.emplace_back(
        std::make_unique<Lexer>(buffer, alloc, diagnostics, sourceManager, lexerOptions));

    headerGuardStack.emplace_back(branchStack.size());

    // If we have an active macro expansion we need to pause it while
    // we process this new buffer.
    if (currentMacroToken) {
        auto& frame = pendingMacroFrames.emplace_back();
        frame.index = currentMacroToken - expandedTokens.begin();
        frame.tokens = std::move(expandedTokens);

        // Record the lexer depth we should return to before restoring this frame.
        // That is the depth after the new buffer's lexer has been popped, i.e.
        // lexerStack.size() - 1 (we already pushed the new lexer above).
        frame.lexerDepth = lexerStack.size() - 1;

        currentMacroToken = nullptr;
        expandedTokens.clear();
    }
}

bool Preprocessor::popSource() {
    auto prevIncludeDepth = includeDepth;
    if (includeDepth)
        includeDepth--;

    if (!keywordVersionStack.empty() &&
        keywordVersionStack.back().source != KeywordVersionState::Source::Directive) {
        keywordVersionStack.pop_back();
    }

    // Check if this file was guarded by a valid header guard. If it was, remember
    // it as an include-once header. If not, and it looks like the user messed up
    // the idiom, issue a diagnostic.
    auto& hg = headerGuardStack.back();
    if (hg.state == HeaderGuardInfo::State::LookingForEof) {
        auto defText = hg.defineToken.valueText();
        auto ifndefText = hg.ifndefToken.valueText();
        if (!defText.empty() && !ifndefText.empty()) {
            if (defText == ifndefText) {
                auto text = sourceManager.getSourceText(hg.ifndefToken.location().buffer());
                if (!text.empty())
                    includeOnceHeaders.emplace(text.data(), defText);
            }
            else {
                auto& d = addDiag(diag::HeaderGuardMismatch, hg.defineToken.range());
                d << defText << ifndefText;
                d.addNote(diag::NoteDeclarationHere, hg.ifndefToken.range());
            }
        }
    }
    headerGuardStack.pop_back();

    lexerStack.pop_back();
    if (options.bufferChangeCB && !lexerStack.empty())
        options.bufferChangeCB(lexerStack.back()->getBufferId(), prevIncludeDepth > 0, false);

    hasProtectedCode = false;
    expectedEndKind = TokenKind::Unknown;

    if (!pendingMacroFrames.empty() && lexerStack.size() == pendingMacroFrames.back().lexerDepth) {
        auto& frame = pendingMacroFrames.back();
        expandedTokens = std::move(frame.tokens);
        currentMacroToken = expandedTokens.begin() + frame.index;
        pendingMacroFrames.pop_back();
        return false;
    }

    if (!lexerStack.empty())
        return false;

    if (!branchStack.empty())
        addDiag(diag::MissingEndIfDirective, branchStack.back().directive.range());

    // Every `begin_keywords needs a matching `end_keywords [22.14].
    if (!openBeginKeywords.empty()) {
        addDiag(diag::MissingEndKeywordsDirective, openBeginKeywords.back().range());
        openBeginKeywords.clear();
    }

    return true;
}

void Preprocessor::predefine(const std::string& definition, std::string_view name) {
    Preprocessor pp(*this);
    pp.pushSource("`define " + definition + "\n", name);

    // Consume all of the definition text.
    while (pp.next().kind != TokenKind::EndOfFile) {
        // Nothing to do but keep going.
    }

    // Look for the macro in the temporary preprocessor's macro map.
    // Any macros found that are not the built-in intrinsic macros should
    // be copied over to our own map.
    for (auto& pair : pp.macros) {
        if (!pair.second.isIntrinsic()) {
            pair.second.commandLine = true;
            macros.insert(pair);
        }
    }
}

bool Preprocessor::undefine(std::string_view name) {
    auto it = macros.find(name);
    if (it != macros.end() && !it->second.isIntrinsic()) {
        macros.erase(it);
        return true;
    }
    return false;
}

void Preprocessor::undefineAll() {
    macros.clear();
    macros["__FILE__"] = MacroIntrinsic::File;
    macros["__LINE__"] = MacroIntrinsic::Line;

#define DEFINE(name, value) createBuiltInMacro(name, value, #value)
    DEFINE("__slang__"sv, 1);
    createBuiltInMacro("__slang_major__"sv, VersionInfo::getMajor());
    createBuiltInMacro("__slang_minor__"sv, VersionInfo::getMinor());

    // The coverage control macros are ordinary predefined text macros [40.3.1],
    // not compiler directives, so they can be redefined or undefined.
#undef DEFINE
#define DEFINE(name, value) createBuiltInMacro(name, value, #value, /* builtIn */ false)
    DEFINE("SV_COV_START"sv, 0);
    DEFINE("SV_COV_STOP"sv, 1);
    DEFINE("SV_COV_RESET"sv, 2);
    DEFINE("SV_COV_CHECK"sv, 3);
    DEFINE("SV_COV_MODULE"sv, 10);
    DEFINE("SV_COV_HIER"sv, 11);
    DEFINE("SV_COV_ASSERTION"sv, 20);
    DEFINE("SV_COV_FSM_STATE"sv, 21);
    DEFINE("SV_COV_STATEMENT"sv, 22);
    DEFINE("SV_COV_TOGGLE"sv, 23);
    DEFINE("SV_COV_OVERFLOW"sv, -2);
    DEFINE("SV_COV_ERROR"sv, -1);
    DEFINE("SV_COV_NOCOV"sv, 0);
    DEFINE("SV_COV_OK"sv, 1);
    DEFINE("SV_COV_PARTIAL"sv, 2);
#undef DEFINE

    for (std::string predef : options.predefines) {
        // Find location of equals sign to indicate start of body.
        // If there is no equals sign, predefine to a value of 1.
        size_t index = predef.find('=');
        if (index != std::string::npos)
            predef[index] = ' ';
        else
            predef += " 1";
        predefine(predef, options.predefineSource);
    }

    for (const std::string& undef : options.undefines)
        undefine(undef);
}

bool Preprocessor::isDefined(std::string_view name) {
    return !name.empty() && macros.find(name) != macros.end();
}

void Preprocessor::setKeywordVersion(KeywordVersion version) {
    keywordVersionStack[0] = version;
}

void Preprocessor::resetAllDirectives() {
    activeTimeScale = std::nullopt;
    defaultNetType = TokenKind::WireKeyword;
    unconnectedDrive = TokenKind::Unknown;
    cellDefine = false;
    resetProtectState();
}

const SourceLibrary* Preprocessor::getCurrentLibrary() const {
    return lexerStack.empty() ? nullptr : lexerStack.back()->getLibrary();
}

std::vector<const DefineDirectiveSyntax*> Preprocessor::getDefinedMacros() const {
    std::vector<const DefineDirectiveSyntax*> results;
    for (auto& [name, def] : macros) {
        if (def.syntax)
            results.push_back(def.syntax);
    }

    std::ranges::sort(results, [](const DefineDirectiveSyntax* a, const DefineDirectiveSyntax* b) {
        return a->name.valueText() < b->name.valueText();
    });
    return results;
}

PreprocessorMetadata&& Preprocessor::getMetadata() {
    metadata.definedMacros = getDefinedMacros();
    return std::move(metadata);
}

Token Preprocessor::next() {
    return consume();
}

Token Preprocessor::nextProcessed() {
    // The core preprocessing routine; this method pulls raw tokens from various text
    // files and converts them into a unified logical stream of sanitized tokens that
    // future stages like a parser can ingest without difficulty.
    //
    // Start off by grabbing the next raw token, either from the current file, an
    // active include file, or an expanded macro.
    auto token = nextRaw();

    // If we're currently within a macro body, return whatever we got right away.
    // If it was a directive it will be deferred until the macro is used.
    if (inMacroBody)
        return token;

    switch (token.kind) {
        // If we found a directive token, process it and pull another. We don't want
        // to return directives to the caller; we handle them ourselves and turn them
        // into trivia.
        case TokenKind::MacroQuote:
        case TokenKind::MacroTripleQuote:
        case TokenKind::MacroEscapedQuote:
        case TokenKind::MacroPaste:
        case TokenKind::LineContinuation:
        case TokenKind::EmptyMacroArgument:
        case TokenKind::Unknown:
            return handleDirectives(token);
        case TokenKind::Directive:
            if (inIfDefLookahead)
                return token;

            // A directive can't appear in the middle of another directive [22.2].
            // A directive on a later line isn't in the middle of anything; it was
            // just reached while looking past the end of the previous one.
            if (directiveArgDepth > 0 && token.directiveKind() != SyntaxKind::MacroUsage &&
                token.isOnSameLine()) {
                addDiag(diag::NestedDirective, token.range());
            }

            if (inIfDefCondition) {
                switch (token.directiveKind()) {
                    case SyntaxKind::IfDefDirective:
                    case SyntaxKind::IfNDefDirective:
                    case SyntaxKind::ElsIfDirective:
                    case SyntaxKind::ElseDirective:
                    case SyntaxKind::EndIfDirective:
                        return token;
                    default:
                        break;
                }
            }
            return handleDirectives(token);
        default:
            return token;
    }
}

Token Preprocessor::handleDirectives(Token token) {
    // burn through any preprocessor directives we find and convert them to trivia
    SmallVector<Trivia, 8> trivia;
    while (true) {
        switch (token.kind) {
            case TokenKind::MacroQuote:
            case TokenKind::MacroTripleQuote:
            case TokenKind::MacroEscapedQuote:
            case TokenKind::MacroPaste:
            case TokenKind::LineContinuation: {
                SmallVector<Token> tokens;
                tokens.push_back(token);
                trivia.push_back(Trivia(TriviaKind::SkippedTokens, tokens.copy(alloc)));
                addDiag(diag::MacroOpsOutsideDefinition, token.range());
                break;
            }
            case TokenKind::EmptyMacroArgument:
                // This can happen when expanding a macro that has trailing synthetic comments
                // that we need to preserve in the trivia.
                trivia.append_range(token.trivia());
                break;
            case TokenKind::Unknown: {
                // This is an error in the lexer. See if we should issue any more
                // specific diagnostics here (that were deferred until we know we're
                // not inside a macro) and then return the token.
                auto raw = token.rawText();
                if (raw == "\\" || raw == "`\\")
                    addDiag(diag::EscapedWhitespace, token.location() + 1);
                else if (raw == "`")
                    addDiag(diag::MisplacedDirectiveChar, token.location());

                trivia.append_range(token.trivia());
                return token.withTrivia(alloc, trivia);
            }
            case TokenKind::Directive: {
                // Cancel header guard detection when the directive isn't the one
                // we're expecting at this stage of the pattern.
                if (!headerGuardStack.empty()) {
                    using HGS = HeaderGuardInfo::State;
                    auto& hg = headerGuardStack.back();
                    if (hg.state == HGS::LookingForIfndef &&
                        token.directiveKind() != SyntaxKind::IfNDefDirective) {
                        hg.state = HGS::Cancelled;
                    }
                    else if (hg.state == HGS::LookingForDefine &&
                             token.directiveKind() != SyntaxKind::DefineDirective) {
                        hg.state = HGS::Cancelled;
                    }
                    else if (hg.state == HGS::LookingForEof) {
                        hg.state = HGS::Cancelled;
                    }
                }

                auto savedLast = std::exchange(lastConsumed, token);

                // Track that we're reading this directive's arguments so that nested
                // directives can be diagnosed; macro usages aren't directives [22.2].
                const bool isDirective = token.directiveKind() != SyntaxKind::MacroUsage;
                if (isDirective)
                    directiveArgDepth++;
                auto depthGuard = ScopeGuard([&] {
                    if (isDirective)
                        directiveArgDepth--;
                });

                switch (token.directiveKind()) {
                    case SyntaxKind::IncludeDirective:
                        trivia.push_back(handleIncludeDirective(token));
                        break;
                    case SyntaxKind::ResetAllDirective:
                        trivia.push_back(handleResetAllDirective(token));
                        break;
                    case SyntaxKind::DefineDirective:
                        trivia.push_back(handleDefineDirective(token));
                        break;
                    case SyntaxKind::MacroUsage: {
                        auto [directive, extra] = handleMacroUsage(token);
                        trivia.push_back(directive);
                        if (extra)
                            trivia.push_back(extra);
                        break;
                    }
                    case SyntaxKind::IfDefDirective:
                        trivia.push_back(handleIfDefDirective(token, false, savedLast));
                        break;
                    case SyntaxKind::IfNDefDirective:
                        trivia.push_back(handleIfDefDirective(token, true, savedLast));
                        break;
                    case SyntaxKind::ElsIfDirective:
                        trivia.push_back(handleElsIfDirective(token));
                        break;
                    case SyntaxKind::ElseDirective:
                        trivia.push_back(handleElseDirective(token));
                        break;
                    case SyntaxKind::EndIfDirective:
                        trivia.push_back(handleEndIfDirective(token));
                        break;
                    case SyntaxKind::TimeScaleDirective:
                        trivia.push_back(handleTimeScaleDirective(token));
                        break;
                    case SyntaxKind::DefaultNetTypeDirective:
                        trivia.push_back(handleDefaultNetTypeDirective(token));
                        break;
                    case SyntaxKind::LineDirective:
                        trivia.push_back(handleLineDirective(token));
                        break;
                    case SyntaxKind::UndefDirective:
                        trivia.push_back(handleUndefDirective(token));
                        break;
                    case SyntaxKind::UndefineAllDirective:
                        trivia.push_back(handleUndefineAllDirective(token));
                        break;
                    case SyntaxKind::BeginKeywordsDirective:
                        trivia.push_back(handleBeginKeywordsDirective(token));
                        break;
                    case SyntaxKind::EndKeywordsDirective:
                        trivia.push_back(handleEndKeywordsDirective(token));
                        break;
                    case SyntaxKind::PragmaDirective: {
                        auto [directive, skipped] = handlePragmaDirective(token);
                        trivia.push_back(directive);
                        if (skipped)
                            trivia.push_back(skipped);
                        break;
                    }
                    case SyntaxKind::UnconnectedDriveDirective:
                        trivia.push_back(handleUnconnectedDriveDirective(token));
                        break;
                    case SyntaxKind::NoUnconnectedDriveDirective:
                        trivia.push_back(handleNoUnconnectedDriveDirective(token));
                        break;
                    case SyntaxKind::CellDefineDirective:
                        trivia.push_back(handleCellDefineDirective(token));
                        break;
                    case SyntaxKind::EndCellDefineDirective:
                        trivia.push_back(handleEndCellDefineDirective(token));
                        break;
                    case SyntaxKind::DefaultDecayTimeDirective:
                        trivia.push_back(handleDefaultDecayTimeDirective(token));
                        break;
                    case SyntaxKind::DefaultTriregStrengthDirective:
                        trivia.push_back(handleDefaultTriregStrengthDirective(token));
                        break;
                    case SyntaxKind::ProtectedDirective: {
                        auto [directive, skipped] = handleProtectedDirective(token);
                        trivia.push_back(directive);
                        if (skipped)
                            trivia.push_back(skipped);
                        break;
                    }
                    case SyntaxKind::DelayModeDistributedDirective:
                    case SyntaxKind::DelayModePathDirective:
                    case SyntaxKind::DelayModeUnitDirective:
                    case SyntaxKind::DelayModeZeroDirective:
                    case SyntaxKind::ProtectDirective:
                    case SyntaxKind::EndProtectDirective:
                    case SyntaxKind::EndProtectedDirective:
                        // we don't do anything with these directives currently
                        trivia.push_back(createSimpleDirective(token));
                        break;
                    default:
                        SLANG_UNREACHABLE;
                }
                lastConsumed = savedLast;
                break;
            }
            default:
                // Any real (non-directive) token cancels header guard detection
                // for states that require the file to have no intervening content.
                if (!headerGuardStack.empty()) {
                    using HGS = HeaderGuardInfo::State;
                    auto& hgs = headerGuardStack.back().state;
                    if (hgs == HGS::LookingForIfndef || hgs == HGS::LookingForDefine ||
                        hgs == HGS::LookingForEof) {
                        hgs = HGS::Cancelled;
                    }
                }
                trivia.append_range(token.trivia());
                return token.withTrivia(alloc, trivia);
        }

        token = nextRaw();
    }
}

Token Preprocessor::nextRaw() {
    // it's possible we have a token buffered from looking ahead when handling a directive
    if (currentToken)
        return std::exchange(currentToken, Token());

    auto getNext = [&] {
        // if we are expandeding a macro we'll have tokens from that to return
        if (currentMacroToken) {
            auto result = *currentMacroToken;
            currentMacroToken++;
            if (currentMacroToken == expandedTokens.end()) {
                currentMacroToken = nullptr;
                expandedTokens.clear();
            }
            return result;
        }

        SLANG_ASSERT(!lexerStack.empty());
        return lexerStack.back()->lex(keywordVersionStack.back().version);
    };

    auto token = getNext();
    if (token.kind != TokenKind::EndOfFile)
        return token;

    // If this include file had protected code with a missing end keyword, fabricate the
    // end token now (before popSource so hasProtectedCode still reflects this file), pop
    // the source, and return the fabricated token directly.
    if (hasProtectedCode && options.allowMissingProtectedScopeEnd && includeDepth > 0 &&
        expectedEndKind != TokenKind::Unknown) {
        auto result = Token::createMissing(alloc, expectedEndKind, token.location())
                          .withTrivia(alloc, token.trivia());
        popSource();
        return result;
    }

    // don't return EndOfFile tokens for included files, fall
    // through to loop to merge trivia
    if (popSource())
        return token;

    // Rare case: we have an EoF from an include file... we don't want to return
    // that one, but we do want to merge its trivia with whatever comes next.
    SmallVector<Trivia, 8> trivia;
    auto appendTrivia = [&trivia, this](Token token) {
        trivia.append_range(token.trivia());
        SourceLocation loc = token.location();
        if (!token.trivia().empty())
            trivia.back() = trivia.back().withLocation(alloc, loc);
    };

    appendTrivia(token);
    do {
        token = getNext();
        appendTrivia(token);
    } while (token.kind == TokenKind::EndOfFile && !popSource());

    // Ensure EoL at the end of trivia to prevent inlining issues
    if (trivia.empty() || trivia.back().kind != TriviaKind::EndOfLine)
        trivia.push_back(Trivia(TriviaKind::EndOfLine, ""sv));

    return token.withTrivia(alloc, trivia);
}

Trivia Preprocessor::handleIncludeDirective(Token directive) {
    // A (valid) macro-expanded include filename will be lexed as either
    // a StringLiteral or the token sequence '<' ... '>'
    Token fileName = peek();
    if (!fileName.isOnSameLine()) {
        fileName = expect(TokenKind::IncludeFileName);
    }
    else if (fileName.kind == TokenKind::LessThan) {
        // Piece together all tokens to form a single filename string.
        SmallVector<Token, 8> tokens;
        consume();

        while (true) {
            Token token = peek();
            if (token.kind == TokenKind::EndOfFile || !token.isOnSameLine()) {
                fileName = expect(TokenKind::IncludeFileName);
                if (!tokens.empty()) {
                    SmallVector<Trivia, 4> trivia;
                    trivia.push_back(Trivia(TriviaKind::SkippedTokens, tokens.copy(alloc)));
                    trivia.append_range(fileName.trivia());
                    fileName = fileName.withTrivia(alloc, trivia);
                }
                break;
            }

            if (token.kind == TokenKind::GreaterThan) {
                consume();
                SmallVector<char> text;
                text.push_back('<');

                for (Token cur : tokens) {
                    for (Trivia t : cur.trivia())
                        text.append_range(t.getRawText());
                    text.append_range(cur.rawText());
                }

                for (Trivia t : token.trivia())
                    text.append_range(t.getRawText());
                text.push_back('>');

                fileName = Token(alloc, TokenKind::IncludeFileName, fileName.trivia(),
                                 toStringView(text.copy(alloc)), fileName.location());
                break;
            }

            tokens.push_back(consume());
        }
    }
    else if (fileName.kind == TokenKind::StringLiteral) {
        consume();
        fileName = Token(alloc, TokenKind::IncludeFileName, fileName.trivia(), fileName.rawText(),
                         fileName.location());
    }
    else {
        fileName = expect(TokenKind::IncludeFileName);
    }

    // path should be at least three chars: "a" or <a>, or two if the
    // closing quote is missing (the lexer has already diagnosed that).
    std::string_view path = fileName.valueText();
    const bool hasClosingDelim = path.length() >= 2 && path.back() == (path[0] == '<' ? '>' : '"');
    auto syntax = alloc.emplace<IncludeDirectiveSyntax>(directive, fileName);
    if (path.length() < (hasClosingDelim ? 3u : 2u)) {
        if (!fileName.isMissing())
            addDiag(diag::ExpectedIncludeFileName, fileName.range());
    }
    else {
        // remove delimiters
        bool isSystem = path[0] == '<';
        path = path.substr(1, path.length() - (hasClosingDelim ? 2 : 1));

        SourceBuffer sourceBuffer;
        if (includeDepth >= options.maxIncludeDepth) {
            addDiag(diag::ExceededMaxIncludeDepth, fileName.range());
        }
        else {
            auto fileRef = sourceManager.resolveHeader(path, directive.location(),
                                                       getCurrentLibrary(), isSystem,
                                                       options.additionalIncludePaths);
            if (!fileRef) {
                addDiag(diag::CouldNotOpenIncludeFile, fileName.range())
                    << path << fileRef.error().message();
            }
            else if (auto onceIt = includeOnceHeaders.find(fileRef->getBufferView().data());
                     onceIt == includeOnceHeaders.end() ||
                     (!onceIt->second.empty() && !isDefined(onceIt->second))) {
                auto buffer = sourceManager.createBuffer(*fileRef, directive.location(),
                                                         getCurrentLibrary());
                includeDepth++;
                hasProtectedCode = false;
                expectedEndKind = TokenKind::Unknown;
                pushSource(buffer);
                sourceBuffer = buffer;
            }
            else if (options.bufferChangeCB) {
                auto buffer = sourceManager.createBuffer(*fileRef, directive.location(),
                                                         getCurrentLibrary());
                options.bufferChangeCB(buffer.id, false, true);
                sourceBuffer = buffer;
            }
        }
        metadata.includeDirectives.push_back(IncludeMetadata{
            .syntax = syntax,
            .path = path,
            .buffer = sourceBuffer,
            .isSystem = isSystem,
        });
    }

    return Trivia(TriviaKind::Directive, syntax);
}

Trivia Preprocessor::handleResetAllDirective(Token directive) {
    checkOutsideDesignElement(directive);
    resetAllDirectives();
    return createSimpleDirective(directive);
}

bool Preprocessor::MacroBodyEndTracker::isPastEnd(Token token, bool allowTrailingSpace) {
    // The definition ends at the first new line that doesn't follow a line continuation.
    if (token.kind == TokenKind::EndOfFile)
        return true;

    if (token.kind == TokenKind::LineContinuation) {
        hasContinuation = true;
        numContinuations++;
        return false;
    }

    // An escaped identifier that ends in a backslash acts as a continuation
    // if it's directly followed by the new line.
    auto triviaList = token.trivia();
    if (std::exchange(escapedContinuation, false) && !triviaList.empty() &&
        triviaList[0].kind == TriviaKind::EndOfLine) {
        hasContinuation = true;
    }

    for (const Trivia& trivia : triviaList) {
        switch (trivia.kind) {
            case TriviaKind::EndOfLine:
                if (!hasContinuation)
                    return true;
                hasContinuation = false;
                break;
            case TriviaKind::LineComment:
                // A line comment can have a trailing line continuation.
                hasContinuation = (trivia.getRawText().back() == '\\');
                break;
            case TriviaKind::Whitespace:
                // Only allow trailing spaces after the continuation if the option is enabled.
                // Also, the trailing space is not allowed for the first line of the macro
                // definition.
                if (!allowTrailingSpace || numContinuations == 1)
                    hasContinuation = false;
                break;
            default:
                hasContinuation = false;
                break;
        }
    }
    return false;
}

void Preprocessor::MacroBodyEndTracker::addToken(Token token) {
    if (token.kind == TokenKind::Identifier) {
        auto raw = token.rawText();
        escapedContinuation = !raw.empty() && raw.back() == '\\';
    }
}

Trivia Preprocessor::handleDefineDirective(Token directive) {
    MacroFormalArgumentListSyntax* formalArguments = nullptr;
    bool bad = false;

    // Next token should be the macro name. We allow the name to be
    // a keyword token for compatibility with other tools.
    Token name;
    if (LF::isKeyword(peek().kind))
        name = consume();
    else
        name = expect(TokenKind::Identifier);

    // Record the define name for the header guard candidate. The state transition
    // from LookingForDefine was already validated in handleDirectives; here we just
    // capture the token and advance the state.
    if (!headerGuardStack.empty() && !name.isMissing()) {
        auto& hg = headerGuardStack.back();
        if (hg.state == HeaderGuardInfo::State::LookingForDefine &&
            branchStack.size() == hg.branchDepthAtPush + 1) {
            hg.defineToken = name;
            hg.state = HeaderGuardInfo::State::LookingForEndif;
        }
    }

    inMacroBody = true;
    if (name.isMissing())
        bad = true;
    else {
        if (LF::getDirectiveKind(name.valueText(), lexerOptions.enableLegacyProtect) !=
            SyntaxKind::MacroUsage) {
            addDiag(diag::InvalidMacroName, name.range());
            bad = true;
        }

        // Check if this is a function-like macro, which requires an opening paren with no
        // leading space unless the macro name is escaped, in which case we have to allow one space.
        if (peek(TokenKind::OpenParenthesis)) {
            bool isEscaped = !name.rawText().empty() && name.rawText()[0] == '\\';
            auto trivia = peek().trivia();
            if (trivia.empty() ||
                (isEscaped && trivia.size() == 1 && trivia[0].getRawText() == " "sv)) {
                MacroParser parser(*this);
                formalArguments = parser.parseFormalArgumentList();
            }
        }
    }

    // consume all remaining tokens as macro text
    scratchTokenBuffer.clear();
    MacroBodyEndTracker endTracker;
    while (true) {
        Token t = peek();
        if (endTracker.isPastEnd(t, lexerOptions.allowMacroTrailingSpace))
            break;

        consume();
        endTracker.addToken(t);

        if (t.kind == TokenKind::Identifier) {
            // Escaped identifiers that end in a backslash act as a continuation;
            // split the backslash off into its own token.
            auto raw = t.rawText();
            if (!raw.empty() && raw.back() == '\\') {
                auto nextTrivia = peek().trivia();
                if (!nextTrivia.empty() && nextTrivia[0].kind == TriviaKind::EndOfLine) {
                    scratchTokenBuffer.push_back(
                        t.withRawText(alloc, raw.substr(0, raw.size() - 1)));
                    scratchTokenBuffer.push_back(Token(alloc, TokenKind::LineContinuation, {}, "\\",
                                                       t.location() + raw.size() - 1));
                    continue;
                }
            }
        }

        scratchTokenBuffer.push_back(t);
    }
    inMacroBody = false;

    auto result = alloc.emplace<DefineDirectiveSyntax>(
        directive, name, formalArguments, syntax::TokenList(alloc, scratchTokenBuffer));

    if (auto it = macros.find(name.valueText()); it != macros.end()) {
        if (it->second.builtIn) {
            addDiag(diag::InvalidMacroName, name.range());
            bad = true;
        }
        else if (it->second.commandLine)
            bad = true; // not really bad, but commandLine args has precedence so we skip this
        else if (!bad && it->second.valid() && !isSameMacro(*result, *it->second.syntax)) {
            auto& diag = addDiag(diag::RedefiningMacro, name.range());
            diag << name.valueText();
            diag.addNote(diag::NotePreviousDefinition, it->second.syntax->name.location());
        }
    }

    if (!bad)
        macros[name.valueText()] = result;
    return Trivia(TriviaKind::Directive, result);
}

std::pair<Trivia, Trivia> Preprocessor::handleMacroUsage(Token directive) {
    auto macroDef = findMacro(directive);

    // delegate to a nested function to simplify the error handling paths
    inMacroBody = true;
    auto [actualArgs, extraTrivia] = handleTopLevelMacro(directive, macroDef);
    inMacroBody = false;

    auto usageSyntax = alloc.emplace<MacroUsageSyntax>(directive, actualArgs);

    if (macroDef.valid() && !macroDef.isIntrinsic()) {
        metadata.macroRefs.push_back(MacroRefMetadata{
            .syntax = usageSyntax,
            .definition = macroDef.syntax,
        });
    }

    return std::make_pair(Trivia(TriviaKind::Directive, usageSyntax), extraTrivia);
}

Trivia Preprocessor::handleIfDefDirective(Token directive, bool inverted, Token savedLastSeen) {
    auto& expr = parseConditionalExprTop();
    bool take = false;
    if (branchStack.empty() || branchStack.back().currentActive) {
        // decide whether the branch is taken or skipped
        take = evalConditionalExpr(expr);
        if (inverted)
            take = !take;
    }

    // Check for a potential header guard: an `ifndef at the outermost level
    // of this file's lexer, with a simple macro name operand.
    if (inverted && !headerGuardStack.empty() &&
        expr.kind == SyntaxKind::NamedConditionalDirectiveExpression &&
        (!savedLastSeen || savedLastSeen.location().buffer() != directive.location().buffer())) {

        auto& hg = headerGuardStack.back();
        auto& named = expr.as<NamedConditionalDirectiveExpressionSyntax>();
        if (hg.state == HeaderGuardInfo::State::LookingForIfndef &&
            branchStack.size() == hg.branchDepthAtPush && !named.name.isMissing()) {
            hg.ifndefToken = named.name;
            hg.state = HeaderGuardInfo::State::LookingForDefine;
        }
    }

    branchStack.emplace_back(BranchEntry(directive, take));

    return parseBranchDirective(directive, &expr, take);
}

Trivia Preprocessor::handleElsIfDirective(Token directive) {
    auto& expr = parseConditionalExprTop();
    bool take = shouldTakeElseBranch(directive.location(), &expr);
    return parseBranchDirective(directive, &expr, take);
}

Trivia Preprocessor::handleElseDirective(Token directive) {
    bool take = shouldTakeElseBranch(directive.location(), nullptr);
    return parseBranchDirective(directive, nullptr, take);
}

bool Preprocessor::shouldTakeElseBranch(SourceLocation location,
                                        const syntax::ConditionalDirectiveExpressionSyntax* expr) {
    // empty stack is an error
    if (branchStack.empty()) {
        addDiag(diag::UnexpectedConditionalDirective, location);
        return true;
    }

    // if we already had an else for this branch, we can't have any more elseifs
    BranchEntry& branch = branchStack.back();
    if (branch.hasElse) {
        addDiag(diag::UnexpectedConditionalDirective, location);
        return true;
    }

    // if part of this branch has already been taken, we can't take this one
    bool taken = false;
    if (!branch.anyTaken) {
        // only take this branch if we're the only one in the stack, or our parent is active
        if (branchStack.size() == 1 || branchStack[branchStack.size() - 2].currentActive)
            taken = !expr || evalConditionalExpr(*expr);
    }

    branch.currentActive = taken;
    branch.anyTaken |= taken;
    branch.hasElse = !expr;
    return taken;
}

Trivia Preprocessor::parseBranchDirective(Token directive,
                                          syntax::ConditionalDirectiveExpressionSyntax* expr,
                                          bool taken) {
    scratchTokenBuffer.clear();
    if (!taken) {
        // Skip over everything until we find a sibling conditional directive
        // (elsif, else, endif) at the same nesting level. Inner ifdef/endif
        // pairs are included in the disabled tokens
        int nestedDepth = 0;

        // Directives within the text of a macro definition are hidden and don't
        // terminate the block [22.6], so track whether we're inside of a `define.
        std::optional<MacroBodyEndTracker> defineTracker;

        while (true) {
            auto token = nextRaw();

            bool done = false;
            if (defineTracker &&
                !defineTracker->isPastEnd(token, lexerOptions.allowMacroTrailingSpace)) {
                // Part of the macro body; skip it.
                defineTracker->addToken(token);
            }
            else if (token.kind == TokenKind::EndOfFile) {
                done = true;
            }
            else if (token.kind == TokenKind::Directive) {
                defineTracker.reset();
                switch (token.directiveKind()) {
                    case SyntaxKind::IfDefDirective:
                    case SyntaxKind::IfNDefDirective:
                        nestedDepth++;
                        break;
                    case SyntaxKind::EndIfDirective:
                        if (nestedDepth > 0)
                            nestedDepth--;
                        else
                            done = true;
                        break;
                    case SyntaxKind::ElsIfDirective:
                    case SyntaxKind::ElseDirective:
                        if (nestedDepth == 0)
                            done = true;
                        break;
                    case SyntaxKind::DefineDirective:
                        defineTracker.emplace();
                        break;
                    default:
                        break;
                }
            }
            else {
                defineTracker.reset();
            }

            if (done) {

                // Make a synthetic token for holding the trailing trivia, to keep it still
                // classified as disabled text.
                scratchTokenBuffer.push_back(
                    Token::createMissing(alloc, TokenKind::Placeholder, token.location())
                        .withTrivia(alloc, token.trivia()));

                currentToken = token.withTrivia(alloc, {});
                break;
            }
            scratchTokenBuffer.push_back(token);
        }
    }

    SyntaxNode* syntax;
    if (expr) {
        syntax = alloc.emplace<ConditionalBranchDirectiveSyntax>(
            directive.directiveKind(), directive, *expr,
            syntax::TokenList(alloc, scratchTokenBuffer));
    }
    else {
        syntax = alloc.emplace<UnconditionalBranchDirectiveSyntax>(
            directive.directiveKind(), directive, syntax::TokenList(alloc, scratchTokenBuffer));
    }
    return Trivia(TriviaKind::Directive, syntax);
}

Trivia Preprocessor::handleEndIfDirective(Token directive) {
    // pop the active branch off the stack
    bool taken = true;
    if (branchStack.empty())
        addDiag(diag::UnexpectedConditionalDirective, directive.range());
    else {
        branchStack.pop_back();
        if (!branchStack.empty() && !branchStack.back().currentActive)
            taken = false;

        // If this endif closes the outermost `ifndef of the file, advance
        // the header guard state: we now only need a clean EOF.
        if (!headerGuardStack.empty()) {
            auto& hg = headerGuardStack.back();
            if (hg.state == HeaderGuardInfo::State::LookingForEndif &&
                branchStack.size() == hg.branchDepthAtPush) {
                hg.state = HeaderGuardInfo::State::LookingForEof;
            }
        }
    }
    return parseBranchDirective(directive, nullptr, taken);
}

bool Preprocessor::expectTimeScaleSpecifier(Token& token, TimeScaleValue& value) {
    if (peek(TokenKind::IntegerLiteral)) {
        // We wanted to see a time literal here, but for directives we will allow there
        // to be a space between the integer and suffix portions of the time.
        token = consume();

        auto suffix = peek();
        if (suffix.kind != TokenKind::Identifier || !suffix.isOnSameLine()) {
            addDiag(diag::ExpectedTimeLiteral, token.range());
            return false;
        }

        size_t lengthConsumed;
        auto unit = suffixToTimeUnit(suffix.rawText(), lengthConsumed);
        if (!unit || lengthConsumed != suffix.rawText().length()) {
            addDiag(diag::ExpectedTimeLiteral, token.range());
            return false;
        }

        // Glue the tokens together to form a "time literal"
        consume();
        auto start = token.rawText().data();
        auto end = suffix.rawText().data() + suffix.rawText().size();
        auto text = std::string_view(start, size_t(end - start));

        token = Token(alloc, TokenKind::TimeLiteral, token.trivia(), text, token.location(),
                      token.intValue().toDouble(), false, unit);
    }
    else {
        token = expect(TokenKind::TimeLiteral);
        if (token.isMissing())
            return false;
    }

    auto checked = TimeScaleValue::fromLiteral(token.realValue(), token.numericFlags().unit());
    if (!checked) {
        addDiag(diag::InvalidTimeScaleSpecifier, token.range());
        return false;
    }

    value = *checked;
    return true;
}

Trivia Preprocessor::handleTimeScaleDirective(Token directive) {
    if (options.languageVersion >= LanguageVersion::v1800_2023)
        checkOutsideDesignElement(directive);

    Token unitToken, precisionToken;
    TimeScaleValue unit, precision;
    bool success = expectTimeScaleSpecifier(unitToken, unit);

    auto slash = expect(TokenKind::Slash);
    success |= expectTimeScaleSpecifier(precisionToken, precision);

    if (success) {
        // Precision must be equal to or smaller than the unit (i.e. more precise).
        if (precision > unit) {
            auto& diag = addDiag(diag::InvalidTimeScalePrecision, precisionToken.range());
            diag << unitToken.range();
        }
        else {
            activeTimeScale = {unit, precision};
        }
    }

    auto timeScale = alloc.emplace<TimeScaleDirectiveSyntax>(directive, unitToken, slash,
                                                             precisionToken);
    return Trivia(TriviaKind::Directive, timeScale);
}

Trivia Preprocessor::handleLineDirective(Token directive) {
    Token lineNumber = expect(TokenKind::IntegerLiteral);
    Token fileName = expect(TokenKind::StringLiteral);
    Token level = expect(TokenKind::IntegerLiteral);

    auto result = alloc.emplace<LineDirectiveSyntax>(directive, lineNumber, fileName, level);

    // The directive can't be split across lines [22.2].
    for (auto arg : {lineNumber, fileName, level}) {
        if (!arg.isMissing() && !arg.isOnSameLine()) {
            addDiag(diag::LineDirectiveMultiline, arg.location());
            break;
        }
    }

    if (!lineNumber.isMissing() && !fileName.isMissing() && !level.isMissing()) {
        auto levNum = level.intValue().as<uint8_t>();
        auto lineNum = lineNumber.intValue().as<size_t>();

        if (!levNum.has_value() || (*levNum != 0 && *levNum != 1 && *levNum != 2)) {
            // We don't actually use the level for anything, but the spec allows
            // only the values 0,1,2
            addDiag(diag::InvalidLineDirectiveLevel, level.range());
        }
        else if (lineNum) {
            // We should only notify the source manager about the line directive if it
            // is well formed, to avoid very strange line number issues.
            sourceManager.addLineDirective(directive.location(), *lineNum, fileName.valueText(),
                                           *levNum);
        }
    }
    return Trivia(TriviaKind::Directive, result);
}

Trivia Preprocessor::handleDefaultNetTypeDirective(Token directive) {
    checkOutsideDesignElement(directive);

    Token netType;
    switch (peek().kind) {
        case TokenKind::WireKeyword:
        case TokenKind::UWireKeyword:
        case TokenKind::WAndKeyword:
        case TokenKind::WOrKeyword:
        case TokenKind::TriKeyword:
        case TokenKind::Tri0Keyword:
        case TokenKind::Tri1Keyword:
        case TokenKind::TriAndKeyword:
        case TokenKind::TriOrKeyword:
        case TokenKind::TriRegKeyword:
            netType = consume();
            defaultNetType = netType.kind;
            break;
        case TokenKind::Identifier:
            // none isn't a keyword but it's special here
            if (peek().rawText() == "none") {
                netType = consume();
                defaultNetType = TokenKind::Unknown;
            }
            break;
        default:
            break;
    }

    if (!netType) {
        auto loc = directive.location() + directive.rawText().length();
        addDiag(diag::ExpectedNetType, loc);
        netType = Token::createMissing(alloc, TokenKind::WireKeyword, loc);
    }

    auto result = alloc.emplace<DefaultNetTypeDirectiveSyntax>(directive, netType);
    return Trivia(TriviaKind::Directive, result);
}

Trivia Preprocessor::handleUndefDirective(Token directive) {
    Token nameToken = expect(TokenKind::Identifier);
    auto result = alloc.emplace<UndefDirectiveSyntax>(directive, nameToken);

    if (!nameToken.isMissing()) {
        std::string_view name = nameToken.valueText();
        auto it = macros.find(name);
        if (it != macros.end()) {
            if (!it->second.builtIn) {
                metadata.macroRefs.push_back(MacroRefMetadata{
                    .syntax = result,
                    .definition = it->second.syntax,
                });
                macros.erase(it);
            }
            else {
                addDiag(diag::UndefineBuiltinDirective, nameToken.range());
            }
        }
    }

    return Trivia(TriviaKind::Directive, result);
}

Trivia Preprocessor::handleUndefineAllDirective(Token directive) {
    undefineAll();
    return createSimpleDirective(directive);
}

Trivia Preprocessor::handleBeginKeywordsDirective(Token directive) {
    checkOutsideDesignElement(directive);

    Token versionToken = expect(TokenKind::StringLiteral);
    if (!versionToken.isMissing()) {
        auto versionOpt = LF::getKeywordVersion(versionToken.valueText());
        if (!versionOpt)
            addDiag(diag::UnrecognizedKeywordVersion, versionToken.range());
        else {
            keywordVersionStack.push_back(*versionOpt);
            openBeginKeywords.push_back(directive);
        }
    }

    auto result = alloc.emplace<BeginKeywordsDirectiveSyntax>(directive, versionToken);
    return Trivia(TriviaKind::Directive, result);
}

Trivia Preprocessor::handleEndKeywordsDirective(Token directive) {
    checkOutsideDesignElement(directive);

    // Find the last entry that came from a directive and remove it.
    // We always have at least the default "Directive" entry at the
    // base of the stack so we're guaranteed to do something in the loop.
    SLANG_ASSERT(!keywordVersionStack.empty());
    for (auto it = keywordVersionStack.rbegin(); it != keywordVersionStack.rend(); ++it) {
        if (it->source == KeywordVersionState::Source::Directive) {
            if (it == keywordVersionStack.rend() - 1) {
                // If we find the end of the stack it means the user has
                // unbalanced begin / end keyword directives.
                addDiag(diag::MismatchedEndKeywordsDirective, directive.range());
            }
            else {
                keywordVersionStack.erase(it.base() - 1);
                if (!openBeginKeywords.empty())
                    openBeginKeywords.pop_back();
            }
            break;
        }
    }

    return createSimpleDirective(directive);
}

std::pair<Trivia, Trivia> Preprocessor::handlePragmaDirective(Token directive) {
    if (peek().kind != TokenKind::Identifier || !peek().isOnSameLine()) {
        addDiag(diag::ExpectedPragmaName, directive.location() + directive.rawText().length());
        auto syntax = alloc.emplace<PragmaDirectiveSyntax>(
            directive, Token(), SeparatedSyntaxList<PragmaExpressionSyntax>(nullptr));
        return {Trivia(TriviaKind::Directive, syntax), Trivia()};
    }

    SmallVector<TokenOrSyntax, 4> args;
    SmallVector<Token, 4> skipped;
    Token name = consume();
    bool wantComma = false;
    bool ok = true;

    // This loop needs to be careful not to prematurely peek() and pull a
    // new token from the lexer, since some pragmas may change how we lex
    // tokens on the following line (such as pragma protect encoded blocks).
    while (peekSameLine()) {
        if (wantComma) {
            args.push_back(expect(TokenKind::Comma));
            wantComma = false;
        }
        else {
            auto [expr, succeeded] = parsePragmaExpression();
            args.push_back(expr);
            wantComma = true;

            if (!succeeded) {
                while (peekSameLine() && peek().kind != TokenKind::EndOfFile)
                    skipped.push_back(consume());

                ok = false;
                break;
            }
        }
    }

    auto result = alloc.emplace<PragmaDirectiveSyntax>(
        directive, name, syntax::SeparatedSyntaxList<syntax::PragmaExpressionSyntax>(alloc, args));
    if (ok)
        applyPragma(*result, skipped);

    Trivia skippedTrivia;
    if (!skipped.empty())
        skippedTrivia = Trivia(TriviaKind::SkippedTokens, skipped.copy(alloc));

    return {Trivia(TriviaKind::Directive, result), skippedTrivia};
}

std::pair<Trivia, Trivia> Preprocessor::handleProtectedDirective(Token directive) {
    // This is handling legacy Verilog-XL style `protected directives.
    SmallVector<Token, 4> skipped;
    skipMacroTokensBeforeProtectRegion(directive, skipped);

    Token token = lexerStack.back()->lexEncodedText(ProtectEncoding::Raw, 0,
                                                    /* isSingleLine */ false,
                                                    /* legacyProtectedMode */ true);
    skipped.push_back(token);
    hasProtectedCode = true;

    addDiag(diag::ProtectedEnvelope, token.location());

    Trivia skippedTrivia;
    if (!skipped.empty())
        skippedTrivia = Trivia(TriviaKind::SkippedTokens, skipped.copy(alloc));

    return {createSimpleDirective(directive), skippedTrivia};
}

Trivia Preprocessor::handleUnconnectedDriveDirective(Token directive) {
    checkOutsideDesignElement(directive);

    Token strength;
    switch (peek().kind) {
        case TokenKind::Pull0Keyword:
        case TokenKind::Pull1Keyword:
            strength = consume();
            unconnectedDrive = strength.kind;
            break;
        default:
            break;
    }

    if (!strength) {
        auto loc = directive.location() + directive.rawText().length();
        addDiag(diag::ExpectedDriveStrength, loc);
        strength = Token::createMissing(alloc, TokenKind::Pull0Keyword, loc);
    }

    auto result = alloc.emplace<UnconnectedDriveDirectiveSyntax>(directive, strength);
    return Trivia(TriviaKind::Directive, result);
}

Trivia Preprocessor::handleNoUnconnectedDriveDirective(Token directive) {
    checkOutsideDesignElement(directive);
    unconnectedDrive = TokenKind::Unknown;
    return createSimpleDirective(directive);
}

Trivia Preprocessor::handleCellDefineDirective(Token directive) {
    cellDefine = true;
    return createSimpleDirective(directive);
}

Trivia Preprocessor::handleEndCellDefineDirective(Token directive) {
    cellDefine = false;
    return createSimpleDirective(directive);
}

Trivia Preprocessor::handleDefaultDecayTimeDirective(Token directive) {
    checkOutsideDesignElement(directive);

    Token time;
    switch (peek().kind) {
        case TokenKind::IntegerLiteral:
        case TokenKind::RealLiteral:
            time = consume();
            break;
        case TokenKind::Identifier:
            if (peek().valueText() == "infinite")
                time = consume();
            break;
        default:
            break;
    }

    if (!time)
        time = expect(TokenKind::IntegerLiteral);

    auto result = alloc.emplace<DefaultDecayTimeDirectiveSyntax>(directive, time);
    return Trivia(TriviaKind::Directive, result);
}

Trivia Preprocessor::handleDefaultTriregStrengthDirective(Token directive) {
    checkOutsideDesignElement(directive);

    auto strength = expect(TokenKind::IntegerLiteral);

    auto result = alloc.emplace<DefaultTriregStrengthDirectiveSyntax>(directive, strength);
    return Trivia(TriviaKind::Directive, result);
}

ConditionalDirectiveExpressionSyntax* Preprocessor::parseConditionalExpr(int minPrec) {
    // Operator precedence (higher binds tighter)
    auto getPrec = [](TokenKind kind) {
        switch (kind) {
            case TokenKind::DoubleAnd:
                return 3;
            case TokenKind::DoubleOr:
                return 2;
            case TokenKind::MinusArrow:
            case TokenKind::LessThanMinusArrow:
                return 1;
            default:
                return -1;
        }
    };

    auto isRightAssoc = [](TokenKind kind) {
        return kind == TokenKind::MinusArrow || kind == TokenKind::LessThanMinusArrow;
    };

    auto parsePrimary = [&]() -> ConditionalDirectiveExpressionSyntax* {
        Token token = peek();
        if (token.kind == TokenKind::OpenParenthesis) {
            auto openParen = consume();
            auto operand = parseConditionalExpr();
            auto closeParen = expect(TokenKind::CloseParenthesis);
            return alloc.emplace<ParenthesizedConditionalDirectiveExpressionSyntax>(openParen,
                                                                                    *operand,
                                                                                    closeParen);
        }
        else {
            auto id = expect(TokenKind::Identifier);
            return alloc.emplace<NamedConditionalDirectiveExpressionSyntax>(id);
        }
    };

    // The operand of '!' is itself an ifdef_macro_expression [22.6], so it can be
    // another '!' expression, as in `ifdef (!!A).
    auto parseUnary = [&](auto& self) -> ConditionalDirectiveExpressionSyntax* {
        if (peek(TokenKind::Exclamation)) {
            auto op = consume();
            auto operand = self(self);
            return alloc.emplace<UnaryConditionalDirectiveExpressionSyntax>(op, *operand);
        }
        return parsePrimary();
    };

    ConditionalDirectiveExpressionSyntax* left = parseUnary(parseUnary);

    while (true) {
        // Looking for another operator can reach past the end of the expression.
        // Any directive found there, including a macro usage, is left unprocessed:
        // it ends the expression and is handled afterward as part of the taken
        // branch, or skipped along with a disabled one.
        inIfDefLookahead = true;
        auto nextKind = peek().kind;
        inIfDefLookahead = false;

        int prec = getPrec(nextKind);
        if (prec < minPrec || (prec == minPrec && !isRightAssoc(nextKind)))
            break;

        auto op = consume();
        auto right = parseConditionalExpr(prec);
        left = alloc.emplace<BinaryConditionalDirectiveExpressionSyntax>(*left, op, *right);
    }

    return left;
}

ConditionalDirectiveExpressionSyntax& Preprocessor::parseConditionalExprTop() {
    SLANG_ASSERT(!inIfDefCondition);
    auto guard = ScopeGuard([this] { inIfDefCondition = false; });
    inIfDefCondition = true;

    if (peek(TokenKind::OpenParenthesis)) {
        auto result = parseConditionalExpr();
        if (options.languageVersion < LanguageVersion::v1800_2023) {
            addDiag(diag::WrongLanguageVersion, result->sourceRange())
                << toString(options.languageVersion);
        }
        return *result;
    }

    auto id = expect(TokenKind::Identifier);
    return *alloc.emplace<NamedConditionalDirectiveExpressionSyntax>(id);
}

bool Preprocessor::evalConditionalExpr(
    const syntax::ConditionalDirectiveExpressionSyntax& expr) const {

    switch (expr.kind) {
        case SyntaxKind::ParenthesizedConditionalDirectiveExpression:
            return evalConditionalExpr(
                *expr.as<ParenthesizedConditionalDirectiveExpressionSyntax>().operand);
        case SyntaxKind::UnaryConditionalDirectiveExpression:
            // Only one kind of unary operator.
            return !evalConditionalExpr(
                *expr.as<UnaryConditionalDirectiveExpressionSyntax>().operand);
        case SyntaxKind::BinaryConditionalDirectiveExpression: {
            auto& bcde = expr.as<BinaryConditionalDirectiveExpressionSyntax>();
            const bool l = evalConditionalExpr(*bcde.left);
            const bool r = evalConditionalExpr(*bcde.right);
            switch (bcde.op.kind) {
                case TokenKind::DoubleAnd:
                    return l && r;
                case TokenKind::DoubleOr:
                    return l || r;
                case TokenKind::MinusArrow:
                    return !l || r;
                case TokenKind::LessThanMinusArrow:
                    return l == r;
                default:
                    SLANG_UNREACHABLE;
            }
        }
        case SyntaxKind::NamedConditionalDirectiveExpression:
            return macros.find(
                       expr.as<NamedConditionalDirectiveExpressionSyntax>().name.valueText()) !=
                   macros.end();
        default:
            SLANG_UNREACHABLE;
    }
}

Trivia Preprocessor::createSimpleDirective(Token directive) {
    auto syntax = alloc.emplace<SimpleDirectiveSyntax>(directive.directiveKind(), directive);
    return Trivia(TriviaKind::Directive, syntax);
}

void Preprocessor::checkOutsideDesignElement(Token directive) {
    if (designElementDepth)
        addDiag(diag::DirectiveInsideDesignElement, directive.range());
}

Token Preprocessor::peek() {
    if (!currentToken)
        currentToken = nextProcessed();
    return currentToken;
}

Token Preprocessor::consume() {
    auto result = peek();
    lastConsumed = currentToken;
    currentToken = Token();
    return result;
}

Token Preprocessor::expect(TokenKind kind) {
    auto result = peek();
    if (result.kind != kind)
        return Token::createExpected(alloc, diagnostics, result, kind, lastConsumed, Token());

    lastConsumed = currentToken;
    currentToken = Token();
    return result;
}

bool Preprocessor::peekSameLine() const {
    if (currentToken)
        return currentToken.isOnSameLine();

    if (currentMacroToken)
        return currentMacroToken->isOnSameLine();

    return lexerStack.back()->isNextTokenOnSameLine();
}

Diagnostic& Preprocessor::addDiag(DiagCode code, SourceLocation location) {
    return diagnostics.add(code, location);
}

Diagnostic& Preprocessor::addDiag(DiagCode code, SourceRange range) {
    return diagnostics.add(code, range);
}

} // namespace slang::parsing
