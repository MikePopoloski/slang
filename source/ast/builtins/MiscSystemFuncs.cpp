//------------------------------------------------------------------------------
// MiscSystemFuncs.cpp
// Built-in miscellaneous system functions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "../FmtHelpers.h"
#include "Builtins.h"

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/SystemSubroutine.h"
#include "slang/ast/expressions/AssertionExpr.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/diagnostics/DeclarationsDiags.h"
#include "slang/diagnostics/SysFuncsDiags.h"
#include "slang/syntax/AllSyntax.h"

namespace slang::ast::builtins {

using namespace syntax;

class SFormatFunction : public SystemSubroutine {
public:
    SFormatFunction(KnownSystemName knownNameId, bool isNonStandard) :
        SystemSubroutine(knownNameId, SubroutineKind::Function), isNonStandard(isNonStandard) {}

    // Some tools accept empty arguments to $sformat[f]; we accept them at bind
    // time and emit a suppressible warning when the format string is checked.
    bool allowEmptyArgument(size_t argIndex) const final { return argIndex >= 1; }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 1, INT32_MAX))
            return comp.getErrorType();

        const Type& ft = *args[0]->type;
        if (!ft.canBeStringLike()) {
            context.addDiag(diag::InvalidStringArg, args[0]->sourceRange) << ft;
            return comp.getErrorType();
        }

        if (!FmtHelpers::checkSFormatArgs(context, args))
            return comp.getErrorType();

        if (isNonStandard)
            context.addDiag(diag::NonstandardSysFunc, range) << name;

        return comp.getStringType();
    }

    ConstantValue eval(EvalContext& context, const Args& args, SourceRange,
                       const CallExpression::SystemCallInfo& callInfo) const final {
        ConstantValue formatStr = args[0]->eval(context).convertToStr();
        if (!formatStr)
            return nullptr;

        auto result = FmtHelpers::formatArgs(formatStr.str(), *args[0], *callInfo.scope, context,
                                             args.subspan(1));
        if (!result)
            return nullptr;

        // The result is a string, which holds no "\0" characters [6.16]: $sformatf behaves
        // like $sformat, whose output is assigned with the string literal rules [21.3.3],
        // and those remove them. %c of 0 and the 32-bit units of %u and %z produce them.
        std::erase(*result, '\0');
        return *result;
    }

private:
    bool isNonStandard;
};

class ValuePlusArgsFunction : public SystemSubroutine {
public:
    ValuePlusArgsFunction() :
        SystemSubroutine(KnownSystemName::ValuePlusArgs, SubroutineKind::Function) {
        neverConstant = true;
    }

    bool hasOutputArgs(const Args&) const final { return true; }

    const Expression& bindArgument(size_t argIndex, const ASTContext& context,
                                   const ExpressionSyntax& syntax, const Args&) const final {
        if (argIndex == 1)
            return Expression::bindLValue(syntax, context);
        return Expression::bind(syntax, context);
    }

    // Return type is 'int' but the actual value is always either 0 or 1
    std::optional<bitwidth_t> getEffectiveWidth() const final { return 1; }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 2, 2))
            return comp.getErrorType();

        const Type& ft = *args[0]->type;
        if (!ft.canBeStringLike()) {
            context.addDiag(diag::InvalidStringArg, args[0]->sourceRange) << ft;
            return comp.getErrorType();
        }

        const Type& st = *args[1]->type;
        if (!st.canBeStringLike() && !st.isFloating())
            return badArg(context, *args[1]);

        if (!FmtHelpers::checkValuePlusArgs(context, *args[0], *args[1]))
            return comp.getErrorType();

        return comp.getIntType();
    }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }
};

class ClassRandomizeFunction : public SystemSubroutine {
public:
    ClassRandomizeFunction() :
        SystemSubroutine(KnownSystemName::Randomize, SubroutineKind::Function) {
        neverConstant = true;
        withClauseMode = WithClauseMode::Randomize;
    }

    const Expression& bindArgument(size_t argIndex, const ASTContext& context,
                                   const ExpressionSyntax& syntax,
                                   const Args& previousArgs) const final {
        // The named properties get assigned to, unless this is the special 'null' argument.
        if (syntax.kind == SyntaxKind::NullLiteralExpression)
            return SystemSubroutine::bindArgument(argIndex, context, syntax, previousArgs);

        return Expression::bindLValue(syntax, context);
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression* thisExpr) const final {
        bool isMethod = thisExpr != nullptr;
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, isMethod, args, range, 0, INT32_MAX))
            return comp.getErrorType();

        Args methodArgs = args;
        if (isMethod)
            methodArgs = methodArgs.subspan(1);

        // Special case: a single 'null' argument can be passed to indicate
        // that no variables should be randomized.
        if (methodArgs.size() == 1 && methodArgs[0]->type->isNull())
            return comp.getIntType();

        // This can only be called via a special lookup on a class handle or as a local
        // class member, so we know either the this expression gives us the class type
        // or we can look it up from our current scope.
        const ClassType* ct;
        if (thisExpr)
            ct = &thisExpr->type->getCanonicalType().as<ClassType>();
        else
            ct = Lookup::getContainingClass(*context.scope).first;

        if (!ct)
            return comp.getErrorType();

        for (auto arg : methodArgs) {
            if (!isPropertyName(*arg, *ct)) {
                context.addDiag(diag::ExpectedClassPropertyName, arg->sourceRange);
                return comp.getErrorType();
            }

            // Properties don't have to be declared rand, so their
            // types haven't necessarily been checked yet.
            auto sym = arg->getSymbolReference();
            auto& type = sym->as<ClassPropertySymbol>().getType();
            if (sym->getRandMode() == RandMode::None &&
                !type.isValidForRand(RandMode::Rand, comp.languageVersion())) {
                context.addDiag(diag::InvalidRandType, arg->sourceRange) << type << "rand"sv;
            }
        }

        return comp.getIntType();
    }

    // Return type is 'int' but the actual value is always either 0 or 1
    std::optional<bitwidth_t> getEffectiveWidth() const final { return 1; }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }

private:
    // Checks whether the given argument is the name of a property of the object
    // being randomized, which can be declared in its class or in any base class.
    // The grammar only allows simple identifiers here; those are looked up in the
    // target class first, so any matching property is a member of the target object.
    static bool isPropertyName(const Expression& arg, const ClassType& ct) {
        if (arg.kind != ExpressionKind::Assignment)
            return false;

        auto& name = arg.as<AssignmentExpression>().left();
        if (!name.syntax || name.syntax->kind != SyntaxKind::IdentifierName)
            return false;

        auto sym = arg.getSymbolReference();
        if (!sym || sym->kind != SymbolKind::ClassProperty)
            return false;

        auto& parent = sym->getParentScope()->asSymbol().as<ClassType>();
        return &parent == &ct || ct.isDerivedFrom(parent);
    }
};

class ScopeRandomizeFunction : public SystemSubroutine {
    // 18.12
    // The scope randomize function behaves exactly the same as a class randomize method, except
    // that it operates on the variables of the current scope instead of class member variables.
    // Arguments to this function specify the variables that are to be assigned random values, i.e.,
    // the random variables.
    //
    // It's a common non-standard extension to allow element selects and member accesses
public:
    ScopeRandomizeFunction() :
        SystemSubroutine(KnownSystemName::Randomize, SubroutineKind::Function) {
        neverConstant = true;
        withClauseMode = WithClauseMode::Randomize;
    }

    const Expression& bindArgument(size_t, const ASTContext& context,
                                   const ExpressionSyntax& syntax, const Args&) const final {
        return Expression::bindLValue(syntax, context);
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 0, INT32_MAX))
            return comp.getErrorType();

        for (auto arg : args) {
            if (arg->kind != ExpressionKind::Assignment) {
                context.addDiag(diag::ExpectedVariableName, arg->sourceRange);
                return comp.getErrorType();
            }

            // Allow element selects and member accesses to support randomizing
            // array elements and struct members (non-standard extension).
            auto left = &arg->as<AssignmentExpression>().left();
            bool isNonstandard = false;
            while (true) {
                if (left->kind == ExpressionKind::ElementSelect) {
                    isNonstandard = true;
                    left = &left->as<ElementSelectExpression>().value();
                }
                else if (left->kind == ExpressionKind::MemberAccess) {
                    isNonstandard = true;
                    left = &left->as<MemberAccessExpression>().value();
                }
                else {
                    break;
                }
            }

            if (left->kind != ExpressionKind::NamedValue) {
                context.addDiag(diag::ExpectedVariableName, arg->sourceRange);
                return comp.getErrorType();
            }

            if (isNonstandard)
                context.addDiag(diag::NonstandardScopeRandomize, arg->sourceRange);

            // Use the type of the actual expression (which may be an element type)
            // rather than the declared type of the base symbol.
            auto& targetType = *arg->as<AssignmentExpression>().left().type;
            if (!targetType.isValidForRand(RandMode::Rand, comp.languageVersion())) {
                context.addDiag(diag::InvalidRandType, arg->sourceRange) << targetType << "rand"sv;
            }
        }

        return comp.getIntType();
    }

    // Return type is 'int' but the actual value is always either 0 or 1
    std::optional<bitwidth_t> getEffectiveWidth() const final { return 1; }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }
};

class GlobalClockFunction : public SystemSubroutine {
public:
    GlobalClockFunction() :
        SystemSubroutine(KnownSystemName::GlobalClock, SubroutineKind::Function) {
        neverConstant = true;
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 0, 0))
            return comp.getErrorType();

        if (!context.flags.has(ASTFlags::AllowClockingBlock)) {
            context.addDiag(diag::GlobalClockEventExpr, range);
            return comp.getErrorType();
        }

        // Global clocking referenced in a named sequence or property is looked
        // up from the point where the assertion appears [14.14]. If we're just
        // checking the declaration on its own there's nothing to look up yet.
        auto lookupScope = context.getAssertionInstantiationScope();
        if (lookupScope && !comp.getGlobalClockingAndNoteUse(*lookupScope)) {
            if (!lookupScope->isUninstantiated())
                context.addDiag(diag::MissingGlobalClocking, range);
        }

        return comp.getType(SyntaxKind::EventType);
    }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }
};

class InferredValueFunction : public SystemSubroutine {
public:
    InferredValueFunction(KnownSystemName knownNameId, bool isClockFunc) :
        SystemSubroutine(knownNameId, SubroutineKind::Function), isClockFunc(isClockFunc) {
        neverConstant = true;
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 0, 0))
            return comp.getErrorType();

        // Only allowed as a default value for a property, sequence, or checker formal
        // argument, which excludes let declarations [16.14.7].
        if (!context.flags.has(ASTFlags::AssertionDefaultArg) ||
            context.scope->asSymbol().kind == SymbolKind::LetDecl) {
            context.addDiag(diag::InferredValDefArg, range) << name;
            return comp.getErrorType();
        }

        return isClockFunc ? comp.getType(SyntaxKind::EventType) : comp.getLogicType();
    }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }

private:
    bool isClockFunc;
};

struct SequenceMethodExprVisitor {
    const ASTContext& context;
    std::string name;

    SequenceMethodExprVisitor(const ASTContext& context, std::string name) :
        context(context), name(std::move(name)) {}

    template<typename T>
    void visit(const T& expr) {
        if constexpr (std::is_base_of_v<Expression, T>) {
            if (expr.kind == ExpressionKind::NamedValue) {
                if (auto sym = expr.getSymbolReference()) {
                    if (sym->kind == SymbolKind::LocalAssertionVar ||
                        (sym->kind == SymbolKind::AssertionPort &&
                         sym->template as<AssertionPortSymbol>().isLocalVar())) {
                        context.addDiag(diag::SequenceMethodLocalVar, expr.sourceRange) << name;
                    }
                }
            }
        }

        if constexpr (HasVisitExprs<T, SequenceMethodExprVisitor>)
            expr.visitExprs(*this);
    }
};

class SequenceMethod : public SystemSubroutine {
public:
    bool isMatched;

    SequenceMethod(KnownSystemName knownNameId, bool isMatched) :
        SystemSubroutine(knownNameId, SubroutineKind::Function), isMatched(isMatched) {
        neverConstant = true;
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, true, args, range, 0, 0))
            return comp.getErrorType();

        checkLocalVars(*args[0], context, range);

        if (!context.flags.has(ASTFlags::AssertionExpr) && isMatched) {
            context.addDiag(diag::SequenceMatchedOutsideAssertion, range);
            return comp.getErrorType();
        }

        return comp.getBitType();
    }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }

private:
    template<typename T>
    struct always_false : std::false_type {};

    void checkLocalVars(const Expression& expr, const ASTContext& context,
                        SourceRange range) const {
        if (expr.kind == ExpressionKind::AssertionInstance) {
            auto& aie = expr.as<AssertionInstanceExpression>();
            if (aie.symbol.kind == SymbolKind::AssertionPort) {
                if (aie.body.kind == AssertionExprKind::Simple)
                    checkLocalVars(aie.body.as<SimpleAssertionExpr>().expr, context, range);
                return;
            }

            auto& seq = aie.symbol.as<SequenceSymbol>();
            for (auto& arg : seq.membersOfType<AssertionPortSymbol>()) {
                if (arg.direction == ArgumentDirection::In ||
                    arg.direction == ArgumentDirection::InOut) {
                    auto& diag = context.addDiag(diag::SeqMethodInputLocalVar, range);
                    diag << name;
                    diag.addNote(diag::NoteDeclarationHere, arg.location);
                    return;
                }
            }

            // Arguments to sequence instances that have triggered invoked can only
            // reference local variables if that is the entire argument.
            SequenceMethodExprVisitor visitor(context, name);
            for (auto& [formal, actualArg] : aie.arguments) {
                std::visit(
                    [&visitor](auto&& arg) {
                        // Local vars are allowed at the top level, so we need to check if
                        // the entire argument is a named value and if so don't bother
                        // checking it.
                        using T = std::decay_t<decltype(arg)>;
                        if constexpr (std::is_same_v<T, const Expression*>) {
                            if (arg->kind != ExpressionKind::NamedValue)
                                arg->visit(visitor);
                        }
                        else if constexpr (std::is_same_v<T, const AssertionExpr*>) {
                            if (arg->kind == AssertionExprKind::Simple) {
                                auto& sae = arg->template as<SimpleAssertionExpr>();
                                if (sae.repetition || sae.expr.kind != ExpressionKind::NamedValue)
                                    arg->visit(visitor);
                            }
                            else {
                                arg->visit(visitor);
                            }
                        }
                        else if constexpr (std::is_same_v<T, const TimingControl*>) {
                            if (arg->kind == TimingControlKind::SignalEvent) {
                                auto& sec = arg->template as<SignalEventControl>();
                                if (sec.edge != EdgeKind::None || sec.iffCondition ||
                                    sec.expr.kind != ExpressionKind::NamedValue) {
                                    arg->visit(visitor);
                                }
                            }
                            else {
                                arg->visit(visitor);
                            }
                        }
                        else {
                            static_assert(always_false<T>::value, "Missing case");
                        }
                    },
                    actualArg);
            }
        }
    }
};

// Implements $timeunit and $timeprecision, which take an optional module or
// scope name argument.
class TimeScaleFunction : public SystemSubroutine {
public:
    explicit TimeScaleFunction(KnownSystemName knownNameId) :
        SystemSubroutine(knownNameId, SubroutineKind::Function) {}

    const Expression& bindArgument(size_t argIndex, const ASTContext& context,
                                   const ExpressionSyntax& syntax, const Args& args) const final {
        if (argIndex == 0) {
            auto& comp = context.getCompilation();
            if (!NameSyntax::isKind(syntax.kind)) {
                context.addDiag(diag::ExpectedModuleName, syntax.sourceRange());
                return *comp.emplace<InvalidExpression>(nullptr, comp.getErrorType());
            }

            return ArbitrarySymbolExpression::fromSyntax(comp, syntax.as<NameSyntax>(), context,
                                                         LookupFlags::AllowUpwardInstances |
                                                             LookupFlags::AllowRoot |
                                                             LookupFlags::AllowUnit);
        }

        return SystemSubroutine::bindArgument(argIndex, context, syntax, args);
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 0, 1))
            return comp.getErrorType();

        auto languageVersion = comp.languageVersion();
        if (languageVersion < LanguageVersion::v1800_2023)
            context.addDiag(diag::WrongLanguageVersion, range) << toString(languageVersion);

        if (args.size() > 0) {
            auto& sym = *args[0]->as<ArbitrarySymbolExpression>().symbol;
            if (sym.kind != SymbolKind::Instance && sym.kind != SymbolKind::CompilationUnit &&
                sym.kind != SymbolKind::Root) {
                if (!context.scope->isUninstantiated())
                    context.addDiag(diag::ExpectedModuleName, args[0]->sourceRange);
                return comp.getErrorType();
            }
        }

        return comp.getIntType();
    }

    ConstantValue eval(EvalContext& context, const Args& args, SourceRange,
                       const CallExpression::SystemCallInfo& callInfo) const final {
        const bool isUnit = knownNameId == KnownSystemName::TimeUnit;
        auto& comp = context.getCompilation();
        TimeScale ts;
        if (args.empty()) {
            ts = callInfo.scope->getTimeScale().value_or(TimeScale());
        }
        else {
            auto& sym = *args[0]->as<ArbitrarySymbolExpression>().symbol;
            switch (sym.kind) {
                case SymbolKind::Instance:
                    ts = sym.as<InstanceSymbol>().body.getTimeScale().value_or(TimeScale());
                    break;
                case SymbolKind::CompilationUnit:
                    ts = sym.as<CompilationUnitSymbol>().timeScale.value_or(TimeScale());
                    break;
                case SymbolKind::Root:
                    // Both functions return the simulation time unit, which is the
                    // smallest time precision in the design [20.4.1, 3.14.3].
                    return SVInt(32, uint64_t(toExponent(comp.getSimulationTimeUnit())), true);
                default:
                    return nullptr;
            }
        }

        return SVInt(32, uint64_t(toExponent(isUnit ? ts.base : ts.precision)), true);
    }

private:
    // Converts a time value to the power of ten used by these functions [Table 20-2].
    static int32_t toExponent(const TimeScaleValue& value) {
        int32_t exp = -3 * int32_t(value.unit);
        if (value.magnitude == TimeScaleMagnitude::Ten)
            exp += 1;
        else if (value.magnitude == TimeScaleMagnitude::Hundred)
            exp += 2;
        return exp;
    }
};

// $scale takes a time value from a module with a different time unit and
// converts it to the time unit of the calling module [D.10].
class ScaleFunction : public SystemSubroutine {
public:
    ScaleFunction() : SystemSubroutine(KnownSystemName::Scale, SubroutineKind::Function) {
        neverConstant = true;
    }

    const Type& checkArguments(const ASTContext& context, const Args& args, SourceRange range,
                               const Expression*) const final {
        auto& comp = context.getCompilation();
        if (!checkArgCount(context, false, args, range, 1, 1))
            return comp.getErrorType();

        // The argument is a hierarchical reference to a time value.
        auto& arg = *args[0];
        if ((arg.kind != ExpressionKind::NamedValue &&
             arg.kind != ExpressionKind::HierarchicalValue) ||
            !arg.type->isNumeric()) {
            return badArg(context, arg);
        }

        return comp.getRealType();
    }

    ConstantValue eval(EvalContext& context, const Args&, SourceRange range,
                       const CallExpression::SystemCallInfo&) const final {
        notConst(context, range);
        return nullptr;
    }
};

void Builtins::registerMiscSystemFuncs() {
    using parsing::KnownSystemName;

#define REGISTER(name) addSystemSubroutine(std::make_shared<name##Function>())
    REGISTER(ValuePlusArgs);
    REGISTER(ScopeRandomize);
    REGISTER(GlobalClock);
#undef REGISTER

    addSystemSubroutine(std::make_shared<SFormatFunction>(KnownSystemName::SFormatF, false));
    addSystemSubroutine(std::make_shared<SFormatFunction>(KnownSystemName::PSPrintF, true));

    addSystemSubroutine(
        std::make_shared<InferredValueFunction>(KnownSystemName::InferredClock, true));
    addSystemSubroutine(
        std::make_shared<InferredValueFunction>(KnownSystemName::InferredDisable, false));

    addSystemSubroutine(std::make_shared<TimeScaleFunction>(KnownSystemName::TimeUnit));
    addSystemSubroutine(std::make_shared<TimeScaleFunction>(KnownSystemName::TimePrecision));
    addSystemSubroutine(std::make_shared<ScaleFunction>());

    addSystemMethod(SymbolKind::ClassType, std::make_shared<ClassRandomizeFunction>());
    addSystemMethod(SymbolKind::SequenceType,
                    std::make_shared<SequenceMethod>(KnownSystemName::Triggered, false));
    addSystemMethod(SymbolKind::SequenceType,
                    std::make_shared<SequenceMethod>(KnownSystemName::Matched, true));
}

} // namespace slang::ast::builtins
