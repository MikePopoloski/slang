//------------------------------------------------------------------------------
// CoverSymbols.cpp
// Contains coverage-related symbol definitions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/symbols/CoverSymbols.h"

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/TimingControl.h"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/SymbolBuilders.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/diagnostics/DeclarationsDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/util/String.h"

namespace {

using namespace slang;
using namespace slang::syntax;
using namespace slang::ast;

class OptionBuilder {
public:
    explicit OptionBuilder(const Scope& scope) : scope(scope) {}

    void add(const CoverageOptionSyntax& syntax) {
        options.emplace_back(scope, syntax);

        if (auto name = options.back().getName(); !name.empty()) {
            auto names = options.back().isTypeOption() ? &typeNames : &instNames;
            auto [it, inserted] = names->emplace(name, syntax.expr);
            if (!inserted) {
                auto& diag = scope.addDiag(diag::CoverageOptionDup, syntax.expr->sourceRange());
                diag << name;
                diag.addNote(diag::NotePreviousUsage, it->second->getFirstToken().location());
            }
        }
    }

    std::span<const CoverageOptionSetter> get() const {
        return options.copy(scope.getCompilation());
    }

private:
    const Scope& scope;
    SmallVector<CoverageOptionSetter, 4> options;
    SmallMap<std::string_view, const SyntaxNode*, 4> instNames;
    SmallMap<std::string_view, const SyntaxNode*, 4> typeNames;
};

} // namespace

namespace slang::ast {

using namespace parsing;
using namespace syntax;

CoverageOptionSetter::CoverageOptionSetter(const Scope& scope, const CoverageOptionSyntax& syntax) :
    scope(&scope), syntax(&syntax) {
}

bool CoverageOptionSetter::isTypeOption() const {
    if (syntax->expr->kind == SyntaxKind::AssignmentExpression) {
        auto& assign = syntax->expr->as<BinaryExpressionSyntax>();
        if (assign.left->kind == SyntaxKind::ScopedName) {
            auto& scoped = assign.left->as<ScopedNameSyntax>();
            if (scoped.left->kind == SyntaxKind::IdentifierName) {
                return scoped.left->as<IdentifierNameSyntax>().identifier.valueText() ==
                       "type_option"sv;
            }
        }
    }
    return false;
}

std::string_view CoverageOptionSetter::getName() const {
    if (syntax->expr->kind == SyntaxKind::AssignmentExpression) {
        auto& assign = syntax->expr->as<BinaryExpressionSyntax>();
        if (assign.left->kind == SyntaxKind::ScopedName) {
            auto& scoped = assign.left->as<ScopedNameSyntax>();
            if (scoped.left->kind == SyntaxKind::IdentifierName &&
                scoped.right->kind == SyntaxKind::IdentifierName) {
                return scoped.right->as<IdentifierNameSyntax>().identifier.valueText();
            }
        }
    }
    return ""sv;
}

const Expression& CoverageOptionSetter::getExpression() const {
    if (!expr) {
        bitmask<ASTFlags> flags = ASTFlags::AssignmentAllowed;
        bool isTypeOpt = isTypeOption();
        if (isTypeOpt)
            flags |= ASTFlags::StaticInitializer;

        ASTContext context(*scope, LookupLocation(scope, 3));
        context.addTemporaryEnums(*syntax->expr);
        expr = &Expression::bind(*syntax->expr, context, flags);
        context.setAttributes(*expr, syntax->attributes);

        if (isTypeOpt && expr->kind == ExpressionKind::Assignment)
            context.eval(expr->as<AssignmentExpression>().right());
    }
    return *expr;
}

void CoverageOptionSetter::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", getExpression());
}

static void addProperty(Scope& scope, std::string_view name, VariableLifetime lifetime,
                        StructBuilder& structBuilder) {
    auto& comp = scope.getCompilation();
    auto& prop = *comp.emplace<ClassPropertySymbol>(name, SourceLocation::NoLocation, lifetime,
                                                    Visibility::Public);
    prop.setType(structBuilder.finish());
    prop.flags |= VariableFlags::CompilerGenerated;
    scope.addMember(prop);
}

// Creates the built-in coverage methods [19.8] of the given covergroup body, coverpoint,
// or cross. They aren't added as members of the scope, since they aren't declared in
// it; a member or argument can have the same name as one of them.
static CoverageMethodList createBuiltInMethods(const Scope& scope, bool isCovergroup) {
    auto& comp = scope.getCompilation();
    SmallVector<const SubroutineSymbol*> methods;
    auto makeFunc = [&](std::string_view funcName, const Type& returnType) {
        MethodBuilder builder(comp, funcName, returnType, SubroutineKind::Function);
        builder.symbol.setParent(scope);
        methods.push_back(&builder.symbol);
        return builder;
    };

    auto& void_t = comp.getVoidType();
    auto& int_t = comp.getIntType();
    auto& real_t = comp.getRealType();
    auto& string_t = comp.getStringType();

    if (isCovergroup)
        makeFunc("set_inst_name"sv, void_t).addArg("name"sv, string_t);

    auto get_coverage = makeFunc("get_coverage"sv, real_t);
    get_coverage.addFlags(MethodFlags::Static);
    get_coverage.addArg("covered_bins"sv, int_t, ArgumentDirection::Ref, SVInt(32, 0, true));
    get_coverage.addArg("total_bins"sv, int_t, ArgumentDirection::Ref, SVInt(32, 0, true));

    auto get_inst_coverage = makeFunc("get_inst_coverage"sv, real_t);
    get_inst_coverage.addArg("covered_bins"sv, int_t, ArgumentDirection::Ref, SVInt(32, 0, true));
    get_inst_coverage.addArg("total_bins"sv, int_t, ArgumentDirection::Ref, SVInt(32, 0, true));

    makeFunc("start"sv, void_t);
    makeFunc("stop"sv, void_t);
    return methods.copy(comp);
}

const SubroutineSymbol* CovergroupBodySymbol::findBuiltInMethod(const Scope& scope,
                                                                std::string_view name) {
    CoverageMethodList methods;
    auto& sym = scope.asSymbol();
    switch (sym.kind) {
        case SymbolKind::CovergroupBody:
            methods = sym.as<CovergroupBodySymbol>().builtInMethods;
            break;
        case SymbolKind::Coverpoint:
            methods = sym.as<CoverpointSymbol>().builtInMethods;
            break;
        case SymbolKind::CoverCross:
            methods = sym.as<CoverCrossSymbol>().builtInMethods;
            break;
        default:
            return nullptr;
    }

    for (auto method : methods) {
        if (method->name == name)
            return method;
    }
    return nullptr;
}

CovergroupBodySymbol::CovergroupBodySymbol(Compilation& comp, SourceLocation loc) :
    Symbol(SymbolKind::CovergroupBody, ""sv, loc), Scope(comp, this) {

    auto& int_t = comp.getIntType();
    auto& bit_t = comp.getBitType();
    auto& string_t = comp.getStringType();
    auto& real_t = comp.getRealType();
    auto lv = comp.languageVersion();

    StructBuilder option(*this, LookupLocation::min);
    option.addField("name"sv, string_t);
    option.addField("weight"sv, int_t);
    option.addField("goal"sv, int_t);
    option.addField("comment"sv, string_t);
    option.addField("at_least"sv, int_t);
    option.addField("auto_bin_max"sv, int_t, VariableFlags::ImmutableCoverageOption);
    if (comp.hasFlag(CompilationFlags::AllowCrossAutoBinMax))
        option.addField("cross_auto_bin_max"sv, int_t, VariableFlags::ImmutableCoverageOption);
    option.addField("cross_num_print_missing"sv, int_t);
    if (lv >= LanguageVersion::v1800_2023)
        option.addField("cross_retain_auto_bins"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    option.addField("detect_overlap"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    option.addField("per_instance"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    option.addField("get_inst_coverage"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    addProperty(*this, "option"sv, VariableLifetime::Automatic, option);

    StructBuilder type_option(*this, LookupLocation::min);
    type_option.addField("weight"sv, int_t);
    type_option.addField("goal"sv, int_t);
    type_option.addField("comment"sv, string_t);
    type_option.addField("strobe"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    type_option.addField("merge_instances"sv, bit_t);
    type_option.addField("distribute_first"sv, bit_t);
    if (lv >= LanguageVersion::v1800_2023)
        type_option.addField("real_interval"sv, real_t, VariableFlags::ImmutableCoverageOption);
    addProperty(*this, "type_option"sv, VariableLifetime::Static, type_option);

    builtInMethods = createBuiltInMethods(*this, true);

    lastBuiltinMember = getLastMember();
}

void CovergroupBodySymbol::serializeTo(ASTSerializer& serializer) const {
    if (!options.empty()) {
        serializer.startArray("options");
        for (auto& opt : options) {
            serializer.startObject();
            opt.serializeTo(serializer);
            serializer.endObject();
        }
        serializer.endArray();
    }
}

CovergroupType::CovergroupType(Compilation& compilation, std::string_view name, SourceLocation loc,
                               const CovergroupBodySymbol& body) :
    Type(SymbolKind::CovergroupType, name, loc), Scope(compilation, this), body(body) {
}

const CovergroupType& CovergroupType::fromSyntax(const Scope& scope,
                                                 const CovergroupDeclarationSyntax& syntax,
                                                 const Symbol*& classProperty) {
    // If we're inside a class, this covergroup is actually anonymous and the name
    // is used to implicitly declare a property of the covergroup type.
    bool inClass = scope.asSymbol().kind == SymbolKind::ClassType;
    std::string_view name = inClass ? ""sv : syntax.name.valueText();

    auto& comp = scope.getCompilation();
    auto body = comp.emplace<CovergroupBodySymbol>(comp, syntax.name.location());
    auto result = comp.emplace<CovergroupType>(comp, name, syntax.name.location(), *body);
    result->setSyntax(syntax);
    result->setAttributes(scope, syntax.attributes);

    if (!syntax.extends) {
        if (syntax.portList) {
            SmallVector<FormalArgumentSymbol*> args;
            SubroutineSymbol::buildArguments(*result, scope, *syntax.portList,
                                             VariableLifetime::Automatic, args);
            result->arguments = args.copy(comp);

            for (auto arg : args) {
                arg->flags |= VariableFlags::Const;
                if (arg->direction == ArgumentDirection::Out ||
                    arg->direction == ArgumentDirection::InOut) {
                    scope.addDiag(diag::CovergroupOutArg, arg->location);
                }
            }
        }

        MethodBuilder sample(comp, "sample"sv, comp.getVoidType(), SubroutineKind::Function);
        body->addMember(sample.symbol);

        if (syntax.event && syntax.event->kind == SyntaxKind::WithFunctionSample) {
            auto& wfs = syntax.event->as<WithFunctionSampleSyntax>();
            if (wfs.portList) {
                SmallVector<FormalArgumentSymbol*> args;
                SubroutineSymbol::buildArguments(*result, scope, *wfs.portList,
                                                 VariableLifetime::Automatic, args);

                for (auto arg : args) {
                    if (arg->direction == ArgumentDirection::Out ||
                        arg->direction == ArgumentDirection::InOut) {
                        scope.addDiag(diag::CovergroupOutArg, arg->location);
                    }

                    arg->flags |= VariableFlags::CoverageSampleFormal;
                    sample.copyArg(*arg);
                }
            }
        }
    }

    result->addMember(*body);

    OptionBuilder options(*body);
    for (auto member : syntax.members) {
        if (member->kind == SyntaxKind::CoverageOption)
            options.add(member->as<CoverageOptionSyntax>());
        else
            body->addMembers(*member);
    }

    body->options = options.get();

    if (inClass) {
        auto var = comp.emplace<ClassPropertySymbol>(syntax.name.valueText(),
                                                     syntax.name.location(),
                                                     VariableLifetime::Automatic,
                                                     Visibility::Public);
        var->setType(*result);
        var->flags |= VariableFlags::Const;
        classProperty = var;

        if (syntax.extends)
            result->setNeedElaboration();
    }

    return *result;
}

void CovergroupType::inheritMembers(function_ref<void(const Symbol&)> insertCB) const {
    auto syntax = getSyntax();
    auto scope = getParentScope();
    SLANG_ASSERT(syntax && scope);

    // If this covergroup doesn't inherit from anything then there's nothing to do.
    auto& cds = syntax->as<CovergroupDeclarationSyntax>();
    if (!cds.extends)
        return;

    auto& comp = scope->getCompilation();
    baseGroup = &comp.getErrorType();

    // Find the base class's group from which we are inheriting.
    auto baseClass = scope->asSymbol().as<ClassType>().getBaseClass();
    if (!baseClass || baseClass->kind != SymbolKind::ClassType)
        return;

    auto baseName = cds.name.valueText();
    auto candidateBase = baseClass->as<ClassType>().find(baseName);
    if (candidateBase && candidateBase->kind == SymbolKind::ClassProperty) {
        auto& ct = candidateBase->as<ClassPropertySymbol>().getType();
        if (ct.kind == SymbolKind::CovergroupType)
            baseGroup = &ct;
    }

    if (baseGroup->isError()) {
        if (!baseName.empty()) {
            scope->addDiag(diag::UnknownCovergroupBase, cds.name.range())
                << baseName << baseClass->name;
        }
        return;
    }

    auto& baseCG = baseGroup->as<CovergroupType>();
    arguments = baseCG.getArguments();
    event = baseCG.event;

    // We have the base group -- inherit all of the members from it.
    auto& scopeNameMap = body.getUnelaboratedNameMap();
    for (auto& member : baseCG.getBody().members()) {
        if (member.name.empty())
            continue;

        // Don't inherit if the member is already overridden.
        if (auto it = scopeNameMap.find(member.name); it != scopeNameMap.end())
            continue;

        // If the symbol itself was already inherited, create a new wrapper around
        // it for our own scope.
        const Symbol* toWrap = &member;
        if (member.kind == SymbolKind::TransparentMember)
            toWrap = &member.as<TransparentMemberSymbol>().wrapped;

        // All symbols get inserted into the beginning of the scope using the
        // provided insertion callback. We insert them as TransparentMemberSymbols
        // so that we can trace a path back to the actual location they are declared.
        auto wrapper = comp.emplace<TransparentMemberSymbol>(*toWrap);
        body.insertMember(wrapper, body.lastBuiltinMember, false);
    }

    // Also inherit any argument symbols are in the base covergroup type itself,
    // as opposed to the body which we already looked at above.
    for (auto& member : baseCG.members()) {
        const Symbol* toWrap = &member;
        if (member.kind == SymbolKind::TransparentMember)
            toWrap = &member.as<TransparentMemberSymbol>().wrapped;

        if (toWrap->kind == SymbolKind::FormalArgument) {
            auto wrapper = comp.emplace<TransparentMemberSymbol>(*toWrap);
            insertCB(*wrapper);
        }
    }
}

const TimingControl* CovergroupType::getCoverageEvent() const {
    if (event)
        return *event;

    auto scope = getParentScope();
    auto syntax = getSyntax();
    if (scope && syntax) {
        if (auto evSyntax = syntax->as<CovergroupDeclarationSyntax>().event) {
            LookupLocation ll = LookupLocation::min;
            if (!arguments.empty())
                ll = LookupLocation::after(*arguments.back());

            // A 'with function sample' clause isn't bound here; its arguments are
            // members of the covergroup, which declares any enums they have.
            ASTContext context(*this, ll);
            if (evSyntax->kind != SyntaxKind::WithFunctionSample)
                context.addTemporaryEnums(*evSyntax);

            if (evSyntax->kind == SyntaxKind::BlockCoverageEvent) {
                event = &BlockEventListControl::fromSyntax(
                    *evSyntax->as<BlockCoverageEventSyntax>().expr, context);
                return *event;
            }
            else if (evSyntax->kind == SyntaxKind::EventControlWithExpression) {
                event = &TimingControl::bind(evSyntax->as<EventControlWithExpressionSyntax>(),
                                             context);
                return *event;
            }
        }
    }

    event = nullptr;
    return nullptr;
}

ConstantValue CovergroupType::getDefaultValueImpl() const {
    return NullConstant;
}

void CovergroupType::serializeTo(ASTSerializer& serializer) const {
    if (auto ev = getCoverageEvent())
        serializer.write("event", *ev);
    if (auto bg = getBaseGroup())
        serializer.writeLink("baseGroup", *bg);
}

const Expression* CoverageBinSymbol::getIffExpr() const {
    if (!isResolved)
        resolve();
    return iffExpr;
}

const Expression* CoverageBinSymbol::getNumberOfBinsExpr() const {
    if (!isResolved)
        resolve();
    return numberOfBinsExpr;
}

const Expression* CoverageBinSymbol::getSetCoverageExpr() const {
    if (!isResolved)
        resolve();
    return setCoverageExpr;
}

const Expression* CoverageBinSymbol::getWithExpr() const {
    if (!isResolved)
        resolve();
    return withExpr;
}

const BinsSelectExpr* CoverageBinSymbol::getCrossSelectExpr() const {
    if (!isResolved)
        resolve();
    return selectExpr;
}

std::span<const Expression* const> CoverageBinSymbol::getValues() const {
    if (!isResolved)
        resolve();
    return values;
}

std::span<const CoverageBinSymbol::TransSet> CoverageBinSymbol::getTransList() const {
    if (!isResolved)
        resolve();
    return transList;
}

void CoverageBinSymbol::serializeTo(ASTSerializer& serializer) const {
    switch (binsKind) {
        case Bins:
            serializer.write("binsKind"sv, "Bins"sv);
            break;
        case IllegalBins:
            serializer.write("binsKind"sv, "IllegalBins"sv);
            break;
        case IgnoreBins:
            serializer.write("binsKind"sv, "IgnoreBins"sv);
            break;
    }

    serializer.write("isArray", isArray);
    serializer.write("isWildcard", isWildcard);
    serializer.write("isDefault", isDefault);
    serializer.write("isDefaultSequence", isDefaultSequence);

    if (auto expr = getIffExpr())
        serializer.write("iff", *expr);

    if (auto expr = getNumberOfBinsExpr())
        serializer.write("numberOfBins", *expr);

    if (auto expr = getSetCoverageExpr())
        serializer.write("setCoverage", *expr);

    if (auto expr = getWithExpr())
        serializer.write("with", *expr);

    if (auto expr = getCrossSelectExpr())
        serializer.write("crossSelect", *expr);

    auto valArray = getValues();
    if (!valArray.empty()) {
        serializer.startArray("values");
        for (auto val : valArray)
            serializer.serialize(*val);
        serializer.endArray();
    }

    auto trans = getTransList();
    if (!trans.empty()) {
        serializer.startArray("trans");
        for (auto& set : trans) {
            serializer.startArray();
            for (auto& rangeList : set) {
                serializer.startObject();
                rangeList.serializeTo(serializer);
                serializer.endObject();
            }
            serializer.endArray();
        }
        serializer.endArray();
    }
}

CoverageBinSymbol& CoverageBinSymbol::fromSyntax(const Scope& scope,
                                                 const CoverageBinsSyntax& syntax) {
    auto& comp = scope.getCompilation();
    auto result = comp.emplace<CoverageBinSymbol>(syntax.name.valueText(), syntax.name.location());
    result->setSyntax(syntax);
    result->setAttributes(scope, syntax.attributes);

    result->isWildcard = syntax.wildcard.kind == TokenKind::WildcardKeyword;

    if (syntax.keyword.kind == TokenKind::IgnoreBinsKeyword)
        result->binsKind = IgnoreBins;
    else if (syntax.keyword.kind == TokenKind::IllegalBinsKeyword)
        result->binsKind = IllegalBins;

    if (syntax.size)
        result->isArray = true;

    if (syntax.initializer->kind == SyntaxKind::DefaultCoverageBinInitializer) {
        result->isDefault = true;
        if (syntax.initializer->as<DefaultCoverageBinInitializerSyntax>().sequenceKeyword)
            result->isDefaultSequence = true;
    }

    return *result;
}

CoverageBinSymbol& CoverageBinSymbol::fromSyntax(const Scope& scope,
                                                 const BinsSelectionSyntax& syntax) {
    auto& comp = scope.getCompilation();
    auto result = comp.emplace<CoverageBinSymbol>(syntax.name.valueText(), syntax.name.location());
    result->setSyntax(syntax);
    result->setAttributes(scope, syntax.attributes);

    if (syntax.keyword.kind == TokenKind::IgnoreBinsKeyword)
        result->binsKind = IgnoreBins;
    else if (syntax.keyword.kind == TokenKind::IllegalBinsKeyword)
        result->binsKind = IllegalBins;

    return *result;
}

// Bin values are statically cast to the coverpoint type [19.5.7]. For the types a
// coverpoint can have, that only differs from assignment conversion when the target
// is an enum, which doesn't allow implicit conversions from other types, so bind
// against the enum's base type and then explicitly convert the result.
static const Expression& bindBinValue(const Type& type, const ExpressionSyntax& syntax,
                                      const ASTContext& context) {
    auto& ct = type.getCanonicalType();
    if (!ct.isEnum())
        return Expression::bindRValue(type, syntax, {}, context);

    auto& expr = Expression::bindRValue(ct.as<EnumType>().baseType, syntax, {}, context);
    if (expr.bad())
        return expr;

    auto& comp = context.getCompilation();
    auto cast = [&](const Expression& e) -> Expression& {
        auto& operand = const_cast<Expression&>(e);
        if (e.kind == ExpressionKind::UnboundedLiteral)
            return operand;
        return *comp.emplace<ConversionExpression>(type, ConversionKind::Explicit, operand,
                                                   e.sourceRange);
    };

    if (expr.kind == ExpressionKind::ValueRange) {
        auto& vre = expr.as<ValueRangeExpression>();
        auto result = comp.emplace<ValueRangeExpression>(*expr.type, vre.rangeKind,
                                                         cast(vre.left()), cast(vre.right()),
                                                         expr.sourceRange);
        result->syntax = expr.syntax;
        return *result;
    }

    return cast(expr);
}

static const Expression* bindIffExpr(const CoverageIffClauseSyntax* syntax,
                                     const ASTContext& context) {
    if (!syntax)
        return nullptr;

    auto& result = Expression::bind(*syntax->expr, context, ASTFlags::AllowCoverageSampleFormal);
    context.requireBooleanConvertible(result);
    return &result;
}

// Checks that a bin count or transition repeat count only references values
// allowed in a covergroup_expression [19.5]: constants, global and instance
// constants, and non-ref covergroup arguments. Function and system calls
// are not checked here.
static void checkCoverageCount(const Expression& expr, const ASTContext& context,
                               std::string_view what) {
    struct Visitor : public ASTVisitor<Visitor, VisitFlags::Expressions> {
        const ValueSymbol* bad = nullptr;

        void check(const ValueExpressionBase& expr) {
            if (bad)
                return;

            auto& sym = expr.symbol;
            switch (sym.kind) {
                case SymbolKind::Parameter:
                case SymbolKind::EnumValue:
                case SymbolKind::Specparam:
                    return;
                case SymbolKind::FormalArgument: {
                    auto& arg = sym.as<FormalArgumentSymbol>();
                    if (arg.flags.has(VariableFlags::Const) &&
                        arg.direction == ArgumentDirection::In) {
                        return;
                    }
                    break;
                }
                default:
                    if (VariableSymbol::isKind(sym.kind) &&
                        sym.as<VariableSymbol>().flags.has(VariableFlags::Const)) {
                        return;
                    }
                    break;
            }
            bad = &sym;
        }

        void handle(const NamedValueExpression& expr) { check(expr); }
        void handle(const HierarchicalValueExpression& expr) { check(expr); }
    };

    if (expr.bad())
        return;

    Visitor visitor;
    expr.visit(visitor);
    if (visitor.bad) {
        auto& d = context.addDiag(diag::CoverageCountNotConst, expr.sourceRange);
        d << what;
        d.addNote(diag::NoteDeclarationHere, visitor.bad->location);
    }
}

void CoverageBinSymbol::resolve() const {
    SLANG_ASSERT(!isResolved);
    isResolved = true;

    auto syntax = getSyntax();
    auto scope = getParentScope();
    SLANG_ASSERT(syntax && scope);

    auto& comp = scope->getCompilation();
    ASTContext context(*scope, LookupLocation::before(*this));

    if (syntax->kind == SyntaxKind::BinsSelection) {
        auto& binsSyntax = syntax->as<BinsSelectionSyntax>();
        iffExpr = bindIffExpr(binsSyntax.iff, context);
        selectExpr = &BinsSelectExpr::bind(*binsSyntax.expr, context);
        return;
    }

    auto& coverpoint = scope->asSymbol().as<CoverpointSymbol>();
    auto& type = coverpoint.getType();

    auto& binsSyntax = syntax->as<CoverageBinsSyntax>();
    iffExpr = bindIffExpr(binsSyntax.iff, context);

    if (binsSyntax.size && binsSyntax.size->expr) {
        numberOfBinsExpr = &Expression::bind(*binsSyntax.size->expr, context);
        if (context.requireIntegral(*numberOfBinsExpr)) {
            checkCoverageCount(*numberOfBinsExpr, context, "bin count"sv);

            // The count must be positive [19.5.1]. It can depend on covergroup
            // arguments, so only a constant value can be checked here.
            auto cv = context.tryEval(*numberOfBinsExpr);
            if (cv.isInteger() && !cv.integer().hasUnknown()) {
                auto& count = cv.integer();
                if (count == 0 || (count.isSigned() && count.isNegative())) {
                    context.addDiag(diag::CoverageBinCountNotPositive,
                                    numberOfBinsExpr->sourceRange)
                        << count;
                }
            }
        }
    }

    if (isWildcard && type.isFloating())
        context.addDiag(diag::RealCoverpointWildcardBins, binsSyntax.wildcard.range());

    auto bindWithExpr = [&](const WithClauseSyntax& withSyntax) {
        // Create the iterator variable and set it up with an AST context so that it
        // can be found by the iteration expression.
        auto arrayType = comp.emplace<DynamicArrayType>(type);
        auto it = comp.emplace<IteratorSymbol>(*context.scope, "item"sv, coverpoint.location,
                                               *arrayType, ""sv);

        ASTContext iterCtx = context;
        it->nextTemp = std::exchange(iterCtx.firstTempVar, it);

        iterCtx.addTemporaryEnums(*withSyntax.expr);
        withExpr = &Expression::bind(*withSyntax.expr, iterCtx);

        // The result must be assignment compatible with an integral type
        // (Syntax 19-2, footnote 31), which rules out strings and other
        // types that are otherwise boolean convertible.
        if (!withExpr->bad() && !withExpr->type->isNumeric() &&
            withExpr->type->isBooleanConvertible()) {
            iterCtx.addDiag(diag::CoverageWithExprType, withExpr->sourceRange) << *withExpr->type;
        }
        else {
            iterCtx.requireBooleanConvertible(*withExpr);
        }

        if (type.isFloating())
            context.addDiag(diag::RealCoverpointWithExpr, withSyntax.sourceRange());
    };

    auto init = binsSyntax.initializer;
    switch (init->kind) {
        case SyntaxKind::RangeCoverageBinInitializer: {
            SmallVector<const Expression*> buffer;
            auto& rcbis = init->as<RangeCoverageBinInitializerSyntax>();
            for (auto elem : rcbis.ranges->valueRanges)
                buffer.push_back(&bindBinValue(type, *elem, context));
            values = buffer.copy(comp);

            if (rcbis.withClause)
                bindWithExpr(*rcbis.withClause);
            break;
        }
        case SyntaxKind::IdWithExprCoverageBinInitializer: {
            auto& iwecbi = init->as<IdWithExprCoverageBinInitializerSyntax>();
            bindWithExpr(*iwecbi.withClause);

            auto targetName = iwecbi.id.valueText();
            if (!targetName.empty() && targetName != coverpoint.name)
                context.addDiag(diag::CoverageBinTargetName, iwecbi.id.range());
            break;
        }
        case SyntaxKind::TransListCoverageBinInitializer: {
            SmallVector<TransSet, 4> listBuffer;
            for (auto setElem : init->as<TransListCoverageBinInitializerSyntax>().sets) {
                SmallVector<TransRangeList, 4> setBuffer;
                for (auto rangeElem : setElem->ranges) {
                    auto& range = setBuffer.emplace_back(*rangeElem, type, context);

                    // Sequences of unbounded or varying length can't be used
                    // with the multiple bins construct [19.5.2], or in ignore
                    // or illegal bins [19.5.5, 19.5.6].
                    if (range.repeatKind == TransRangeList::Nonconsecutive ||
                        range.repeatKind == TransRangeList::GoTo) {
                        std::string_view where;
                        if (binsKind == IgnoreBins)
                            where = "in ignore_bins"sv;
                        else if (binsKind == IllegalBins)
                            where = "in illegal_bins"sv;
                        else if (isArray)
                            where = "with multiple bins ('[]')"sv;

                        if (!where.empty()) {
                            context.addDiag(diag::CoverageBinTransUnbounded,
                                            rangeElem->repeat->sourceRange())
                                << where;
                        }
                    }
                }

                // A transition consisting of a single value range, with no
                // repetition or a repetition count of exactly 1, has length 0,
                // which is illegal [19.5.2].
                if (setBuffer.size() == 1) {
                    auto& range = setBuffer[0];
                    bool isZeroLength = range.repeatKind == TransRangeList::None;
                    if (range.repeatKind == TransRangeList::Consecutive && range.repeatFrom) {
                        auto isOne = [&](const Expression* e) {
                            auto cv = context.tryEval(*e);
                            if (!cv.isInteger())
                                return false;
                            return cv.integer().as<int32_t>() == 1;
                        };
                        isZeroLength = isOne(range.repeatFrom) &&
                                       (!range.repeatTo || isOne(range.repeatTo));
                    }

                    if (isZeroLength)
                        context.addDiag(diag::CoverageBinTransZeroLength, setElem->sourceRange());
                }

                listBuffer.push_back(setBuffer.copy(comp));
            }
            transList = listBuffer.copy(comp);

            if (type.isFloating())
                context.addDiag(diag::RealCoverpointTransBins, init->sourceRange());

            break;
        }
        case SyntaxKind::ExpressionCoverageBinInitializer:
            setCoverageExpr = &Expression::bind(
                *init->as<ExpressionCoverageBinInitializerSyntax>().expr, context);

            if (!setCoverageExpr->bad() && !type.isError()) {
                auto& t = *setCoverageExpr->type;
                if (!t.isArray() || t.isAssociativeArray() ||
                    !type.isAssignmentCompatible(*t.getArrayElementType())) {

                    auto& diag = context.addDiag(diag::CoverageSetType,
                                                 setCoverageExpr->sourceRange);
                    diag << t << type;
                }
            }
            break;
        case SyntaxKind::DefaultCoverageBinInitializer:
            if (binsSyntax.size && type.isFloating())
                context.addDiag(diag::RealCoverpointDefaultArray, binsSyntax.size->sourceRange());
            break;
        default:
            SLANG_UNREACHABLE;
    }

    checkValueResolution(type, context);
}

void CoverageBinSymbol::checkValueResolution(const Type& type, const ASTContext& context) const {
    // Bin values are converted to the type of the coverpoint, and the LRM
    // requires a warning when that changes the value (including a negative
    // value for an unsigned coverpoint) or when a value has x or z bits
    // outside of a wildcard bin [19.5.7].
    auto& ct = type.getCanonicalType();
    auto& targetType = ct.isEnum() ? ct.as<EnumType>().baseType.getCanonicalType() : ct;
    if (!targetType.isIntegral())
        return;

    // Evaluates a single bin value. Returns false if no warning applies,
    // either because the value is fine or because it isn't a constant integer
    // (e.g. a covergroup argument or an unbounded '$').
    auto evalValue = [&](const Expression& expr, const Expression*& operand, SVInt& value) {
        operand = &expr;

        // For enum coverpoints the value is wrapped in an explicit cast
        // to the enum type; look at the value being cast.
        if (ct.isEnum() && expr.kind == ExpressionKind::Conversion &&
            expr.type->getCanonicalType().isEnum()) {
            operand = &expr.as<ConversionExpression>().operand();
        }

        operand = &operand->unwrapImplicitConversions();
        auto cv = context.tryEval(*operand);
        if (!cv.isInteger())
            return false;

        value = cv.integer();
        return true;
    };

    auto isUnknown = [&](const SVInt& value) { return value.hasUnknown() && !isWildcard; };

    auto convert = [&](const SVInt& value) {
        return ConstantValue(value).convertToInt(targetType.getBitWidth(), targetType.isSigned(),
                                                 targetType.isFourState());
    };

    auto changes = [&](const SVInt& value) {
        if (value.hasUnknown())
            return false;

        auto converted = convert(value);
        auto& newValue = converted.integer();
        auto isNegative = [](const SVInt& v) { return v.isSigned() && v.isNegative(); };
        return bool(value != newValue) || isNegative(value) != isNegative(newValue);
    };

    auto checkItem = [&](const Expression* expr) {
        if (!expr || expr->bad())
            return;

        if (expr->kind == ExpressionKind::ValueRange) {
            // Each range gets at most one warning [19.5.7].
            auto& vre = expr->as<ValueRangeExpression>();
            if (vre.rangeKind != ValueRangeKind::Simple)
                return;

            const Expression* ops[2];
            SVInt vals[2];
            bool have[2] = {evalValue(vre.left(), ops[0], vals[0]),
                            evalValue(vre.right(), ops[1], vals[1])};

            for (int i = 0; i < 2; i++) {
                if (have[i] && isUnknown(vals[i])) {
                    context.addDiag(diag::CoverageBinValueUnknown, ops[i]->sourceRange) << vals[i];
                    return;
                }
            }

            if ((have[0] && changes(vals[0])) || (have[1] && changes(vals[1])))
                context.addDiag(diag::CoverageBinRangeChanged, vre.sourceRange) << type;
            return;
        }

        const Expression* operand;
        SVInt value;
        if (!evalValue(*expr, operand, value))
            return;

        if (isUnknown(value)) {
            context.addDiag(diag::CoverageBinValueUnknown, operand->sourceRange) << value;
        }
        else if (changes(value)) {
            context.addDiag(diag::CoverageBinValueChanged, operand->sourceRange)
                << value << type << convert(value).integer();
        }
    };

    for (auto value : values)
        checkItem(value);

    for (auto& set : transList) {
        for (auto& range : set) {
            for (auto item : range.items)
                checkItem(item);
        }
    }
}

CoverageBinSymbol::TransRangeList::TransRangeList(const TransRangeSyntax& syntax, const Type& type,
                                                  const ASTContext& context) {
    SmallVector<const Expression*> buffer;
    for (auto elem : syntax.items) {
        buffer.push_back(&bindBinValue(type, *elem, context));
    }

    auto& comp = context.getCompilation();
    items = buffer.copy(comp);

    if (syntax.repeat) {
        switch (syntax.repeat->specifier.kind) {
            case TokenKind::Star:
                repeatKind = Consecutive;
                break;
            case TokenKind::Equals:
                repeatKind = Nonconsecutive;
                break;
            case TokenKind::MinusArrow:
                repeatKind = GoTo;
                break;
            default:
                SLANG_UNREACHABLE;
        }

        auto bindCount = [&](const ExpressionSyntax& exprSyntax) {
            auto& expr = Expression::bind(exprSyntax, context);
            if (context.requireIntegral(expr))
                checkCoverageCount(expr, context, "transition repeat count"sv);
            return &expr;
        };

        if (auto sel = syntax.repeat->selector) {
            if (sel->kind == SyntaxKind::BitSelect) {
                repeatFrom = bindCount(*sel->as<BitSelectSyntax>().expr);
            }
            else {
                auto& rss = sel->as<RangeSelectSyntax>();
                repeatFrom = bindCount(*rss.left);
                repeatTo = bindCount(*rss.right);
            }
        }
    }
}

void CoverageBinSymbol::TransRangeList::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("items");
    for (auto item : items)
        serializer.serialize(*item);
    serializer.endArray();

    if (repeatFrom)
        serializer.write("repeatFrom", *repeatFrom);
    if (repeatTo)
        serializer.write("repeatTo", *repeatTo);

    switch (repeatKind) {
        case Consecutive:
            serializer.write("repeatKind", "Consecutive"sv);
            break;
        case Nonconsecutive:
            serializer.write("repeatKind", "Nonconsecutive"sv);
            break;
        case GoTo:
            serializer.write("repeatKind", "GoTo"sv);
            break;
        default:
            break;
    }
}

CoverpointSymbol::CoverpointSymbol(Compilation& comp, std::string_view name, SourceLocation loc) :
    Symbol(SymbolKind::Coverpoint, name, loc), Scope(comp, this),
    declaredType(*this, DeclaredTypeFlags::InferImplicit | DeclaredTypeFlags::AutomaticInitializer |
                            DeclaredTypeFlags::CoverageType) {

    // Set the overrideIndex for the type and expression so that they cannot refer to
    // other members of the parent covergroup. This allows coverpoints named the same
    // as formal arguments to not interfere with lookup.
    declaredType.setOverrideIndex(SymbolIndex(1));

    auto& int_t = comp.getIntType();
    auto& bit_t = comp.getBitType();
    auto& string_t = comp.getStringType();
    auto& real_t = comp.getRealType();
    auto lv = comp.languageVersion();

    StructBuilder option(*this, LookupLocation::min);
    option.addField("weight"sv, int_t);
    option.addField("goal"sv, int_t);
    option.addField("comment"sv, string_t);
    option.addField("at_least"sv, int_t);
    option.addField("auto_bin_max"sv, int_t, VariableFlags::ImmutableCoverageOption);
    option.addField("detect_overlap"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    addProperty(*this, "option"sv, VariableLifetime::Automatic, option);

    StructBuilder type_option(*this, LookupLocation::min);
    type_option.addField("weight"sv, int_t);
    type_option.addField("goal"sv, int_t);
    type_option.addField("comment"sv, string_t);
    if (lv >= LanguageVersion::v1800_2023)
        type_option.addField("real_interval"sv, real_t, VariableFlags::ImmutableCoverageOption);
    addProperty(*this, "type_option"sv, VariableLifetime::Static, type_option);

    builtInMethods = createBuiltInMethods(*this, false);
}

CoverpointSymbol& CoverpointSymbol::fromSyntax(const Scope& scope, const CoverpointSyntax& syntax) {
    // It's possible for invalid syntax to parse as a coverpoint. If the keyword wasn't
    // given just give up and return a placeholder.
    auto& comp = scope.getCompilation();
    if (syntax.coverpoint.isMissing()) {
        auto result = comp.emplace<CoverpointSymbol>(comp, ""sv, syntax.getFirstToken().location());
        result->declaredType.setType(comp.getErrorType());
        return *result;
    }

    // Figure out the name of the coverpoint. If there's a label, it provides the name.
    // Otherwise check if the expression is a simple variable reference. If so, we take
    // that variable name as the name of the coverpoint. Otherwise it's unnamed.
    std::string_view name;
    SourceLocation loc;
    if (syntax.label) {
        name = syntax.label->name.valueText();
        loc = syntax.label->name.location();
    }
    else if (syntax.expr->kind == SyntaxKind::IdentifierName) {
        auto id = syntax.expr->as<IdentifierNameSyntax>().identifier;
        name = id.valueText();
        loc = id.location();
    }
    else {
        loc = syntax.expr->getFirstToken().location();
    }

    auto result = comp.emplace<CoverpointSymbol>(comp, name, loc);
    result->setSyntax(syntax);
    result->setAttributes(scope, syntax.attributes);

    result->declaredType.setTypeSyntax(*syntax.type);
    result->declaredType.setInitializerSyntax(*syntax.expr,
                                              syntax.expr->getFirstToken().location());

    OptionBuilder options(*result);
    for (auto member : syntax.members) {
        if (member->kind == SyntaxKind::CoverageOption)
            options.add(member->as<CoverageOptionSyntax>());
        else
            result->addMembers(*member);
    }

    result->options = options.get();
    return *result;
}

CoverpointSymbol& CoverpointSymbol::fromImplicit(const Scope& scope, const NameSyntax& syntax) {
    auto loc = syntax.getFirstToken().location();
    auto& comp = scope.getCompilation();

    std::string_view name;
    if (syntax.kind == SyntaxKind::IdentifierName) {
        name = syntax.as<IdentifierNameSyntax>().identifier.valueText();
    }
    else {
        // '.' is replaced with '_' when naming the implicit coverpoint
        auto str = syntax.toString();
        std::ranges::replace(str, '.', '_');
        name = toStringView(comp.copyFrom(std::span<const char>(str.data(), str.size())));
    }

    auto result = comp.emplace<CoverpointSymbol>(comp, name, loc);
    result->isImplicit = true;
    result->declaredType.setTypeSyntax(comp.createEmptyTypeSyntax(loc));
    result->declaredType.setInitializerSyntax(syntax, loc);
    return *result;
}

const Expression* CoverpointSymbol::getIffExpr() const {
    if (!iffExpr) {
        auto scope = getParentScope();
        auto syntax = getSyntax();
        SLANG_ASSERT(scope);

        if (!syntax) {
            iffExpr = nullptr;
        }
        else {
            ASTContext context(*scope, LookupLocation::min);
            if (auto iff = syntax->as<CoverpointSyntax>().iff)
                context.addTemporaryEnums(*iff);
            iffExpr = bindIffExpr(syntax->as<CoverpointSyntax>().iff, context);
        }
    }
    return *iffExpr;
}

void CoverpointSymbol::checkBins() const {
    if (getType().isFloating()) {
        auto scope = getParentScope();
        SLANG_ASSERT(scope);

        if (isImplicit && !name.empty()) {
            scope->addDiag(diag::RealCoverpointImplicit, location) << name;
        }
        else if (scope->getCompilation().languageVersion() >= LanguageVersion::v1800_2023) {
            // At least one explicit bins construct is required [19.5]; ignore_bins
            // and illegal_bins don't count since they don't define any bins.
            bool anyBins = false;
            for (auto& bin : membersOfType<CoverageBinSymbol>()) {
                if (bin.binsKind == CoverageBinSymbol::Bins) {
                    anyBins = true;
                    break;
                }
            }

            if (!anyBins)
                scope->addDiag(diag::RealCoverpointBins, location);
        }
    }
}

void CoverpointSymbol::serializeTo(ASTSerializer& serializer) const {
    if (!options.empty()) {
        serializer.startArray("options");
        for (auto& opt : options) {
            serializer.startObject();
            opt.serializeTo(serializer);
            serializer.endObject();
        }
        serializer.endArray();
    }

    if (auto iff = getIffExpr())
        serializer.write("iff", *iff);
}

CoverCrossSymbol::CoverCrossSymbol(Compilation& comp, std::string_view name, SourceLocation loc,
                                   std::span<const CoverpointSymbol* const> targets) :
    Symbol(SymbolKind::CoverCross, name, loc), Scope(comp, this), targets(targets) {

    auto& bit_t = comp.getBitType();
    auto& int_t = comp.getIntType();
    auto& string_t = comp.getStringType();
    auto lv = comp.languageVersion();

    StructBuilder option(*this, LookupLocation::min);
    option.addField("weight"sv, int_t);
    option.addField("goal"sv, int_t);
    option.addField("comment"sv, string_t);
    option.addField("at_least"sv, int_t);
    if (comp.hasFlag(CompilationFlags::AllowCrossAutoBinMax))
        option.addField("cross_auto_bin_max"sv, int_t, VariableFlags::ImmutableCoverageOption);
    option.addField("cross_num_print_missing"sv, int_t);
    if (lv >= LanguageVersion::v1800_2023)
        option.addField("cross_retain_auto_bins"sv, bit_t, VariableFlags::ImmutableCoverageOption);
    addProperty(*this, "option"sv, VariableLifetime::Automatic, option);

    StructBuilder type_option(*this, LookupLocation::min);
    type_option.addField("weight"sv, int_t);
    type_option.addField("goal"sv, int_t);
    type_option.addField("comment"sv, string_t);
    addProperty(*this, "type_option"sv, VariableLifetime::Static, type_option);

    builtInMethods = createBuiltInMethods(*this, false);
}

CoverCrossSymbol& CoverCrossSymbol::fromSyntax(const Scope& scope, const CoverCrossSyntax& syntax,
                                               SmallVectorBase<const Symbol*>& implicitMembers) {
    std::string_view name;
    SourceLocation loc;
    if (syntax.label) {
        name = syntax.label->name.valueText();
        loc = syntax.label->name.location();
    }
    else {
        loc = syntax.cross.location();
    }

    SmallVector<const CoverpointSymbol*> targets;
    auto addTarget = [&](const CoverpointSymbol& cp, const ExpressionSyntax& item) {
        if (std::ranges::find(targets, &cp) != targets.end()) {
            auto& diag = scope.addDiag(diag::DuplicateCrossTarget, item.sourceRange());
            diag << cp.name;
            return;
        }
        targets.push_back(&cp);
    };

    for (auto item : syntax.items) {
        // For simple identifier names, try to look up an existing coverpoint or cross.
        const Symbol* symbol = nullptr;
        if (item->kind == SyntaxKind::IdentifierName)
            symbol = scope.find(item->as<IdentifierNameSyntax>().identifier.valueText());

        if (symbol && symbol->kind == SymbolKind::Coverpoint) {
            addTarget(symbol->as<CoverpointSymbol>(), *item);
        }
        else if (symbol && symbol->kind == SymbolKind::CoverCross) {
            // If it's a cross, then we'll add all the targets of the cross.
            auto& cross = symbol->as<CoverCrossSymbol>();
            for (auto cp : cross.targets)
                addTarget(*cp, *item);
        }
        else {
            // If we didn't find a coverpoint, create one implicitly
            // that will be initialized with this expression.
            auto& newPoint = CoverpointSymbol::fromImplicit(scope, *item);
            targets.push_back(&newPoint);
            implicitMembers.push_back(&newPoint);
        }
    }

    auto& comp = scope.getCompilation();
    auto result = comp.emplace<CoverCrossSymbol>(comp, name, loc, targets.copy(comp));
    result->setSyntax(syntax);
    result->setAttributes(scope, syntax.attributes);
    return *result;
}

void CoverCrossSymbol::addBody(const syntax::CoverCrossSyntax& syntax, const Scope& scope) {
    auto& comp = scope.getCompilation();
    auto body = comp.emplace<CoverCrossBodySymbol>(comp, location);
    addMember(*body);

    StructBuilder valType(*body, LookupLocation::min);
    for (auto item : targets)
        valType.addField(item->name, item->declaredType.getType());

    auto valType_t = comp.emplace<TypeAliasType>("CrossValType", location);
    valType_t->targetType.setType(valType.finish());
    body->addMember(*valType_t);

    auto queueType = comp.emplace<QueueType>(*valType_t, 0u);
    auto queueType_t = comp.emplace<TypeAliasType>("CrossQueueType", location);
    queueType_t->targetType.setType(*queueType);
    body->addMember(*queueType_t);
    body->crossQueueType = queueType_t;

    OptionBuilder optionBuilder(*this);
    for (auto member : syntax.members) {
        if (member->kind == SyntaxKind::CoverageOption)
            optionBuilder.add(member->as<CoverageOptionSyntax>());
        else
            body->addMembers(*member);
    }

    options = optionBuilder.get();
}

const Expression* CoverCrossSymbol::getIffExpr() const {
    if (!iffExpr) {
        auto scope = getParentScope();
        auto syntax = getSyntax();
        SLANG_ASSERT(scope);

        if (!syntax) {
            iffExpr = nullptr;
        }
        else {
            ASTContext context(*scope, LookupLocation::min);
            if (auto iff = syntax->as<CoverCrossSyntax>().iff)
                context.addTemporaryEnums(*iff);
            iffExpr = bindIffExpr(syntax->as<CoverCrossSyntax>().iff, context);
        }
    }
    return *iffExpr;
}

void CoverCrossSymbol::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("targets");
    for (auto target : targets) {
        serializer.startObject();
        serializer.writeLink("coverpoint", *target);
        serializer.endObject();
    }
    serializer.endArray();

    if (!options.empty()) {
        serializer.startArray("options");
        for (auto& opt : options) {
            serializer.startObject();
            opt.serializeTo(serializer);
            serializer.endObject();
        }
        serializer.endArray();
    }

    if (auto iff = getIffExpr())
        serializer.write("iff", *iff);
}

const BinsSelectExpr& BinsSelectExpr::bind(const BinsSelectExpressionSyntax& syntax,
                                           const ASTContext& context) {
    BinsSelectExpr* result;
    switch (syntax.kind) {
        case SyntaxKind::ParenthesizedBinsSelectExpr:
            return bind(*syntax.as<ParenthesizedBinsSelectExprSyntax>().expr, context);
        case SyntaxKind::BinsSelectConditionExpr:
            result = &ConditionBinsSelectExpr::fromSyntax(
                syntax.as<BinsSelectConditionExprSyntax>(), context);
            break;
        case SyntaxKind::UnaryBinsSelectExpr:
            result = &UnaryBinsSelectExpr::fromSyntax(syntax.as<UnaryBinsSelectExprSyntax>(),
                                                      context);
            break;
        case SyntaxKind::BinaryBinsSelectExpr:
            result = &BinaryBinsSelectExpr::fromSyntax(syntax.as<BinaryBinsSelectExprSyntax>(),
                                                       context);
            break;
        case SyntaxKind::SimpleBinsSelectExpr:
            result = &SetExprBinsSelectExpr::fromSyntax(syntax.as<SimpleBinsSelectExprSyntax>(),
                                                        context);
            break;
        case SyntaxKind::BinSelectWithFilterExpr:
            result = &BinSelectWithFilterExpr::fromSyntax(
                syntax.as<BinSelectWithFilterExprSyntax>(), context);
            break;
        default:
            SLANG_UNREACHABLE;
    }

    result->syntax = &syntax;
    return *result;
}

BinsSelectExpr& BinsSelectExpr::badExpr(Compilation& compilation, const BinsSelectExpr* expr) {
    return *compilation.emplace<InvalidBinsSelectExpr>(expr);
}

void InvalidBinsSelectExpr::serializeTo(ASTSerializer& serializer) const {
    if (child)
        serializer.write("child", *child);
}

BinsSelectExpr& ConditionBinsSelectExpr::fromSyntax(const BinsSelectConditionExprSyntax& syntax,
                                                    const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& nameExpr = Expression::bind(*syntax.name, context, ASTFlags::AllowCoverpoint);
    if (nameExpr.bad())
        return badExpr(comp, nullptr);

    auto sym = nameExpr.getSymbolReference();
    if (sym && sym->kind == SymbolKind::CoverCross) {
        auto& diag = context.addDiag(diag::CrossIdentInBinsof, syntax.name->sourceRange());
        diag << sym->name;
        diag.addNote(diag::NoteDeclarationHere, sym->location);
        return *comp.emplace<ConditionBinsSelectExpr>(*sym);
    }
    if (!sym || (sym->kind != SymbolKind::Coverpoint &&
                 (sym->kind != SymbolKind::CoverageBin ||
                  sym->getParentScope()->asSymbol().kind != SymbolKind::Coverpoint))) {
        auto& diag = context.addDiag(diag::InvalidBinsTarget, syntax.name->sourceRange());
        if (sym)
            diag << sym->name;
        else
            diag << syntax.name->toString();
        return badExpr(comp, nullptr);
    }

    // The cross's bins only contain bins of its own coverpoints, so the
    // target must be one of those (or a bin of one of them).
    auto& coverpoint = sym->kind == SymbolKind::Coverpoint ? *sym
                                                           : sym->getParentScope()->asSymbol();
    if (auto crossScope = context.scope->asSymbol().getParentScope();
        crossScope && crossScope->asSymbol().kind == SymbolKind::CoverCross) {
        auto& cross = crossScope->asSymbol().as<CoverCrossSymbol>();
        if (std::ranges::find(cross.targets, &coverpoint) == cross.targets.end()) {
            auto& diag = context.addDiag(diag::BinsTargetNotInCross, syntax.name->sourceRange());
            diag << coverpoint.name;
            diag.addNote(diag::NoteDeclarationHere, coverpoint.location);
            return badExpr(comp, nullptr);
        }
    }

    auto expr = comp.emplace<ConditionBinsSelectExpr>(*sym);

    if (syntax.intersects) {
        const Type* type;
        if (sym->kind == SymbolKind::Coverpoint)
            type = &sym->as<CoverpointSymbol>().declaredType.getType();
        else
            type = &sym->getParentScope()->asSymbol().as<CoverpointSymbol>().declaredType.getType();

        SmallVector<const Expression*> buffer;
        for (auto elem : syntax.intersects->ranges->valueRanges)
            buffer.push_back(&Expression::bindRValue(*type, *elem, {}, context));
        expr->intersects = buffer.copy(comp);
    }

    return *expr;
}

void ConditionBinsSelectExpr::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("target", target);
    if (!intersects.empty()) {
        serializer.startArray("intersects");
        for (auto item : intersects)
            serializer.serialize(*item);
        serializer.endArray();
    }
}

BinsSelectExpr& UnaryBinsSelectExpr::fromSyntax(const UnaryBinsSelectExprSyntax& syntax,
                                                const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& expr = bind(*syntax.expr, context);
    return *comp.emplace<UnaryBinsSelectExpr>(expr);
}

void UnaryBinsSelectExpr::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
    serializer.write("op", "negation"sv);
}

BinsSelectExpr& BinaryBinsSelectExpr::fromSyntax(const BinaryBinsSelectExprSyntax& syntax,
                                                 const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& left = bind(*syntax.left, context);
    auto& right = bind(*syntax.right, context);
    Op op = syntax.op.kind == TokenKind::DoubleAnd ? And : Or;
    return *comp.emplace<BinaryBinsSelectExpr>(left, right, op);
}

void BinaryBinsSelectExpr::serializeTo(ASTSerializer& serializer) const {
    serializer.write("left", left);
    serializer.write("right", right);
    serializer.write("op", op == And ? "and"sv : "or"sv);
}

BinsSelectExpr& SetExprBinsSelectExpr::fromSyntax(const SimpleBinsSelectExprSyntax& syntax,
                                                  const ASTContext& context) {
    auto& body = context.scope->asSymbol().as<CoverCrossBodySymbol>();
    SLANG_ASSERT(body.crossQueueType);

    auto parent = body.getParentScope();
    SLANG_ASSERT(parent);

    // If the syntax is a simple identifier that names our parent cross,
    // we're selecting the whole cross (which is otherwise not an expression).
    auto& comp = context.getCompilation();
    auto& cross = parent->asSymbol().as<CoverCrossSymbol>();
    if (syntax.expr->kind == SyntaxKind::IdentifierName &&
        syntax.expr->as<IdentifierNameSyntax>().identifier.valueText() == cross.name) {

        if (syntax.matchesClause)
            context.addDiag(diag::InvalidBinsMatches, syntax.matchesClause->sourceRange());

        return *comp.emplace<CrossIdBinsSelectExpr>();
    }

    const Expression* matches = nullptr;
    if (syntax.matchesClause) {
        matches =
            &Expression::bind(*syntax.matchesClause->pattern->as<ExpressionPatternSyntax>().expr,
                              context, ASTFlags::AllowUnboundedLiteral);
        if (!matches->bad() && !matches->type->isUnbounded() && context.requireIntegral(*matches)) {
            checkCoverageCount(*matches, context, "matches value"sv);
        }
    }

    auto& expr = Expression::bindRValue(*body.crossQueueType, *syntax.expr, {}, context);
    return *comp.emplace<SetExprBinsSelectExpr>(expr, matches);
}

void SetExprBinsSelectExpr::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
    if (matchesExpr)
        serializer.write("matchesExpr", *matchesExpr);
}

BinsSelectExpr& BinSelectWithFilterExpr::fromSyntax(const BinSelectWithFilterExprSyntax& syntax,
                                                    const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& expr = bind(*syntax.expr, context);

    // Create the iterator variables for all of the parent cross items
    // and then bind the filter expression.
    ASTContext iterCtx = context;

    auto& cross = context.scope->asSymbol().getParentScope()->asSymbol().as<CoverCrossSymbol>();
    for (auto target : cross.targets) {
        auto arrayType = comp.emplace<DynamicArrayType>(target->getType());
        auto it = comp.emplace<IteratorSymbol>(*context.scope, target->name, target->location,
                                               *arrayType, ""sv);
        it->nextTemp = std::exchange(iterCtx.firstTempVar, it);
    }

    iterCtx.addTemporaryEnums(*syntax.filter);
    auto& filter = Expression::bind(*syntax.filter, iterCtx);
    iterCtx.requireBooleanConvertible(filter);

    const Expression* matches = nullptr;
    if (syntax.matchesClause) {
        matches =
            &Expression::bind(*syntax.matchesClause->pattern->as<ExpressionPatternSyntax>().expr,
                              context, ASTFlags::AllowUnboundedLiteral);
        if (!matches->bad() && !matches->type->isUnbounded() && context.requireIntegral(*matches)) {
            checkCoverageCount(*matches, context, "matches value"sv);
        }
    }

    return *comp.emplace<BinSelectWithFilterExpr>(expr, filter, matches);
}

void BinSelectWithFilterExpr::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
    serializer.write("filter", filter);
    if (matchesExpr)
        serializer.write("matchesExpr", *matchesExpr);
}

} // namespace slang::ast
