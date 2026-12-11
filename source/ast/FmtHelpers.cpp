//------------------------------------------------------------------------------
// FmtHelpers.cpp
// Helpers for implementing the string formatting system functions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "FmtHelpers.h"

#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/Expression.h"
#include "slang/ast/SFormat.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/diagnostics/SysFuncsDiags.h"
#include "slang/parsing/Lexer.h"
#include "slang/util/String.h"

namespace slang::ast {

using Args = std::span<const Expression* const>;

static bool isValidForRaw(const Type& type) {
    if (type.isIntegral())
        return true;

    if (type.isUnpackedUnion()) {
        // Unpacked unions are formatted as though the operation were
        // performed on the first member [21.2.1.1].
        auto& uut = type.getCanonicalType().as<UnpackedUnionType>();
        return !uut.fields.empty() && isValidForRaw(uut.fields[0]->getType());
    }
    else if (type.isUnpackedStruct()) {
        auto& ust = type.getCanonicalType().as<UnpackedStructType>();
        for (auto field : ust.fields) {
            if (!isValidForRaw(field->getType()))
                return false;
        }
        return true;
    }

    return false;
}

// Returns true if the given type is (an alias of) a type parameter. The validity
// of format arguments with such types can depend on the specialization, and code
// that uses them may only be reachable for some of them, so they aren't diagnosed.
static bool isFromTypeParam(const Type& type) {
    auto curr = &type;
    while (curr->isAlias()) {
        auto& alias = curr->as<TypeAliasType>();
        if (auto link = alias.targetType.getLinkTarget();
            link && link->getParent().kind == SymbolKind::TypeParameter) {
            return true;
        }
        curr = &alias.targetType.getType();
    }
    return false;
}

// Checks whether a value of the given type is valid for the given format specifier.
static bool isValidArgType(const Type& type, char spec) {
    switch (charToLower(spec)) {
        case 'h':
        case 'x':
        case 'd':
        case 'o':
        case 'b':
        case 'c':
            // Floating point values are implicitly converted (with a warning).
            return type.isIntegral() || type.isString() || type.isClass() || type.isNull() ||
                   type.isCHandle() || type.isFloating();
        case 'e':
        case 'f':
        case 'g':
        case 't':
            return type.isNumeric();
        case 'v':
            return type.isIntegral();
        case 'u':
        case 'z':
            return isValidForRaw(type);
        case 'p':
            return !type.isVoid();
        case 's':
            return type.canBeStringLike();
        default:
            return false;
    }
}

// Checks whether the given argument is valid for the given format specifier,
// issuing diagnostics for invalid or questionable arguments.
template<typename TContext, typename TRangeGetter>
static bool checkArgType(TContext& context, const Expression& arg, char spec,
                         TRangeGetter&& rangeGetter) {
    auto& type = *arg.type;
    if (!isValidArgType(type, spec)) {
        context.addDiag(diag::FormatMismatchedType, arg.sourceRange)
            << type << spec << rangeGetter();
        return false;
    }

    switch (charToLower(spec)) {
        case 'h':
        case 'x':
        case 'd':
        case 'o':
        case 'b':
        case 'c':
            if (type.isFloating()) {
                // Just a warning, we will implicitly convert.
                context.addDiag(diag::FormatRealInt, arg.sourceRange) << spec << rangeGetter();
            }
            break;
        case 'v':
            if (type.getBitWidth() > 1)
                context.addDiag(diag::FormatMultibitStrength, arg.sourceRange) << rangeGetter();
            break;
        default:
            break;
    }
    return true;
}

static bool checkFormatString(const ASTContext& context, const StringLiteral& arg,
                              Args::iterator& argIt, Args::iterator argEnd) {
    auto getRange = [&arg](size_t offset, size_t len) {
        size_t charLen = 1;
        auto sl = arg.sourceRange.start() +
                  parsing::Lexer::getLocForStringChar(arg.getRawValue(), offset, charLen);
        sl -= charLen;
        return SourceRange{sl, sl + len + charLen - 1};
    };

    bool ok = true;
    bool parseOk = SFormat::parse(
        arg.getValue(), [](std::string_view) {},
        [&](char spec, size_t offset, size_t len, const SFormat::FormatOptions&) {
            // Filter out non-consuming arguments.
            switch (charToLower(spec)) {
                case 'l':
                case 'm':
                    return;
                default:
                    break;
            }

            if (argIt == argEnd) {
                // If we've run out of arguments, this is an error by default,
                // but it can be downgraded since it only matters at runtime.
                context.addDiag(diag::FormatNoArgument, getRange(offset, len)) << spec;
                return;
            }

            auto arg = *argIt++;
            if (arg->kind == ExpressionKind::EmptyArgument) {
                // Empty arguments aren't allowed for format args; emit a warning so
                // suppressible-mode users can opt in to tolerating it.
                context.addDiag(diag::FormatEmptyArg, arg->sourceRange)
                    << spec << getRange(offset, len);
                return;
            }

            if (arg->bad()) {
                ok = false;
                return;
            }

            // Mismatched types are an error by default, but they can be
            // downgraded since they only matter at runtime, so they don't
            // invalidate the call. Types that come from type parameters
            // aren't checked here; see isFromTypeParam.
            if (!isFromTypeParam(*arg->type) || isValidArgType(*arg->type, spec))
                checkArgType(context, *arg, spec, [&]() { return getRange(offset, len); });
        },
        [&](DiagCode code, size_t offset, size_t len, std::optional<char> specifier) {
            auto& diag = context.addDiag(code, getRange(offset, len));
            if (specifier)
                diag << *specifier;
        });

    return ok && parseOk;
}

bool FmtHelpers::checkDisplayArgs(const ASTContext& context, const Args& args) {
    auto argIt = args.begin();
    while (argIt != args.end()) {
        auto arg = *argIt++;
        if (arg->bad())
            return false;

        // Handle string literals as format strings.
        if (arg->kind == ExpressionKind::StringLiteral) {
            if (!checkFormatString(context, arg->as<StringLiteral>(), argIt, args.end()))
                return false;
        }
        else {
            const Type& type = *arg->type;
            if (type.isAggregate() && !type.isByteArray() && !isFromTypeParam(type))
                context.addDiag(diag::FormatUnspecifiedType, arg->sourceRange) << type;
        }
    }

    return true;
}

bool FmtHelpers::checkSFormatArgs(const ASTContext& context, const Args& args) {
    // If the format string is known at compile time, check it for correctness now.
    // Otherwise this will wait until runtime.
    auto argIt = args.begin();
    auto arg = *argIt++;
    if (arg->kind != ExpressionKind::StringLiteral)
        return true;

    if (!checkFormatString(context, arg->as<StringLiteral>(), argIt, args.end()))
        return false;

    if (argIt != args.end()) {
        // Extra arguments are tolerated as a suppressible warning so that
        // some tools' lenient behavior can be matched.
        context.addDiag(diag::FormatTooManyArgs, (*argIt)->sourceRange);
    }

    return true;
}

bool FmtHelpers::formatSpecialArg(char spec, const Scope& scope, EvalContext& context,
                                  std::string& result, bool& ok) {
    switch (charToLower(spec)) {
        case 'l': {
            auto& sym = scope.asSymbol();
            if (auto lib = sym.getSourceLibrary()) {
                result += lib->name;
                result.push_back('.');
            }
            if (auto def = sym.getDeclaringDefinition())
                result += def->name;
            else
                result += "$unit";
            return true;
        }
        case 'm': {
            // The result depends on the instance path, which instances sharing
            // a cached body don't have in common. A speculative evaluation only
            // folds values or improves diagnostics, so rather than keep the
            // instance out of the cache it gives up, like it does for static
            // variables. A required constant can't do that, so the enclosing
            // instances can't be cached. Nothing in an uninstantiated scope
            // is ever observed though (e.g. an elaboration task in a generate
            // branch that wasn't taken) so those don't need to block caching.
            if (!context.flags.has(EvalFlags::RequireConstant)) {
                ok = false;
                return true;
            }

            auto& comp = scope.getCompilation();
            if (!comp.isFrozen() && !scope.isUninstantiated())
                comp.noteCannotCache(scope);

            scope.asSymbol().appendHierarchicalPath(result);
            return true;
        }
        default:
            return false;
    }
}

std::optional<std::string> FmtHelpers::formatArgs(std::string_view formatString,
                                                  const Expression& formatExpr, const Scope& scope,
                                                  EvalContext& context,
                                                  const std::span<const Expression* const>& args) {
    std::string result;
    auto argIt = args.begin();

    bool ok = true;
    bool parseOk = SFormat::parse(
        formatString, [&](std::string_view text) { result += text; },
        [&](char spec, size_t, size_t, const SFormat::FormatOptions& options) {
            if (formatSpecialArg(spec, scope, context, result, ok))
                return;

            if (argIt == args.end()) {
                // If we've run out of arguments, this is an error.
                context.addDiag(diag::FormatNoArgument, formatExpr.sourceRange) << spec;
                ok = false;
                return;
            }

            auto arg = *argIt++;
            if (arg->kind == ExpressionKind::EmptyArgument) {
                // Empty arguments are diagnosed separately at bind time;
                // substitute a single space so the format string can still be rendered.
                result.push_back(' ');
                return;
            }

            if (arg->bad() ||
                !checkArgType(context, *arg, spec, [&]() { return formatExpr.sourceRange; })) {
                ok = false;
                return;
            }

            auto&& value = arg->eval(context);
            if (!value) {
                ok = false;
                return;
            }

            SFormat::formatArg(result, value, *arg->type, spec, options, arg->isImplicitString());
        },
        [&](DiagCode code, size_t, size_t, std::optional<char> specifier) {
            // If this is from a string literal format string we already checked
            // the string at expression creation time, so don't re-issue diagnostics.
            if (formatExpr.kind == ExpressionKind::StringLiteral)
                return;

            auto& diag = context.addDiag(code, formatExpr.sourceRange);
            if (specifier)
                diag << *specifier;
        });

    // Leftover arguments are invalid (all must be consumed by the format string).
    if (argIt != args.end())
        context.addDiag(diag::FormatTooManyArgs, (*argIt)->sourceRange);

    ok &= parseOk;
    if (!ok)
        return std::nullopt;

    return result;
}

static char getDefaultSpecifier(const Expression& expr, LiteralBase defaultBase) {
    auto& type = *expr.type;
    if (type.isIntegral()) {
        switch (defaultBase) {
            case LiteralBase::Decimal:
                return 'd';
            case LiteralBase::Octal:
                return 'o';
            case LiteralBase::Hex:
                return 'h';
            case LiteralBase::Binary:
                return 'b';
        }
    }

    if (type.isFloating())
        return 'f';

    // Unpacked arrays of bytes are formatted as strings [21.2.1.1].
    if (type.isString() || type.isByteArray())
        return 's';

    return 'p';
}

std::optional<std::string> FmtHelpers::formatDisplay(
    const Scope& scope, EvalContext& context, const std::span<const Expression* const>& args) {
    std::string result;
    auto argIt = args.begin();
    while (argIt != args.end()) {
        // Empty arguments always print a space.
        auto arg = *argIt++;
        if (arg->kind == ExpressionKind::EmptyArgument) {
            result.push_back(' ');
            continue;
        }

        // Handle string literals as format strings.
        if (arg->kind == ExpressionKind::StringLiteral) {
            bool ok = true;
            bool parseOk = SFormat::parse(
                arg->as<StringLiteral>().getValue(), [&](std::string_view text) { result += text; },
                [&](char specifier, size_t, size_t, const SFormat::FormatOptions& options) {
                    if (formatSpecialArg(specifier, scope, context, result, ok))
                        return;

                    if (argIt != args.end()) {
                        auto currentArg = *argIt++;
                        if (currentArg->kind != ExpressionKind::EmptyArgument &&
                            !isValidArgType(*currentArg->type, specifier)) {
                            // Mismatched types were already diagnosed when the
                            // arguments were checked, unless the type came from a
                            // type parameter, in which case it was deferred to now.
                            if (isFromTypeParam(*currentArg->type)) {
                                context.addDiag(diag::FormatMismatchedType, currentArg->sourceRange)
                                    << *currentArg->type << specifier << arg->sourceRange;
                            }
                            ok = false;
                            return;
                        }

                        auto&& value = currentArg->eval(context);
                        if (!value) {
                            ok = false;
                            return;
                        }

                        SFormat::formatArg(result, value, *currentArg->type, specifier, options,
                                           currentArg->isImplicitString());
                    }
                },
                [](DiagCode, size_t, size_t, std::optional<char>) {});

            ok &= parseOk;
            if (!ok)
                return std::nullopt;
        }
        else {
            // Otherwise, print the value with default options.
            auto&& value = arg->eval(context);
            if (!value)
                return std::nullopt;

            SFormat::formatArg(result, value, *arg->type,
                               getDefaultSpecifier(*arg, LiteralBase::Decimal), {},
                               arg->isImplicitString());
        }
    }

    return result;
}

void FmtHelpers::checkFinishNum(const ASTContext& context, const Expression& arg) {
    ConstantValue cv = context.tryEval(arg);
    if (cv.isInteger()) {
        auto& val = cv.integer();
        if (val == 0 || val == 1 || val == 2)
            return;
    }

    context.addDiag(diag::BadFinishNum, arg.sourceRange);
}

} // namespace slang::ast
