//------------------------------------------------------------------------------
// Constraints.cpp
// Constraint creation and analysis
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/Constraints.h"

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/diagnostics/StatementsDiags.h"
#include "slang/syntax/AllSyntax.h"

namespace {

using namespace slang::ast;

struct EquivalentToVisitor {
    template<typename T>
    bool visit(const T& lhs, const Constraint& rhs) {
        if (lhs.kind != rhs.kind)
            return false;

        return lhs.isEquivalentImpl(rhs.as<T>());
    }
};

} // namespace

namespace slang::ast {

using namespace parsing;
using namespace syntax;

const Constraint& Constraint::bind(const ConstraintItemSyntax& syntax, const ASTContext& context) {
    ASTContext ctx(context);
    ctx.flags |= ASTFlags::AssignmentDisallowed;

    Constraint* result;
    switch (syntax.kind) {
        case SyntaxKind::ConstraintBlock:
            result = &ConstraintList::fromSyntax(syntax.as<ConstraintBlockSyntax>(), ctx);
            break;
        case SyntaxKind::ExpressionConstraint:
            result = &ExpressionConstraint::fromSyntax(syntax.as<ExpressionConstraintSyntax>(),
                                                       ctx);
            break;
        case SyntaxKind::ImplicationConstraint:
            result = &ImplicationConstraint::fromSyntax(syntax.as<ImplicationConstraintSyntax>(),
                                                        ctx);
            break;
        case SyntaxKind::ConditionalConstraint:
            result = &ConditionalConstraint::fromSyntax(syntax.as<ConditionalConstraintSyntax>(),
                                                        ctx);
            break;
        case SyntaxKind::UniquenessConstraint:
            result = &UniquenessConstraint::fromSyntax(syntax.as<UniquenessConstraintSyntax>(),
                                                       ctx);
            break;
        case SyntaxKind::DisableConstraint:
            result = &DisableSoftConstraint::fromSyntax(syntax.as<DisableConstraintSyntax>(), ctx);
            break;
        case SyntaxKind::SolveBeforeConstraint:
            result = &SolveBeforeConstraint::fromSyntax(syntax.as<SolveBeforeConstraintSyntax>(),
                                                        ctx);
            break;
        case SyntaxKind::LoopConstraint:
            result = &ForeachConstraint::fromSyntax(syntax.as<LoopConstraintSyntax>(), ctx);
            break;
        default:
            SLANG_UNREACHABLE;
    }

    result->syntax = &syntax;
    return *result;
}

bool Constraint::isEquivalentTo(const Constraint& other) const {
    EquivalentToVisitor visitor;
    return visit(visitor, other);
}

Constraint& Constraint::badConstraint(Compilation& compilation, const Constraint* ctrl) {
    return *compilation.emplace<InvalidConstraint>(ctrl);
}

void InvalidConstraint::serializeTo(ASTSerializer& serializer) const {
    if (child)
        serializer.write("child", *child);
}

Constraint& ConstraintList::fromSyntax(const ConstraintBlockSyntax& syntax,
                                       const ASTContext& context) {
    bool anyBad = false;
    SmallVector<const Constraint*> buffer;
    for (auto item : syntax.items) {
        auto& constraint = Constraint::bind(*item, context);
        buffer.push_back(&constraint);
        anyBad |= constraint.bad();
    }

    auto& comp = context.getCompilation();
    auto list = comp.emplace<ConstraintList>(buffer.copy(comp));
    if (anyBad)
        return badConstraint(comp, list);

    return *list;
}

bool ConstraintList::isEquivalentImpl(const ConstraintList& rhs) const {
    return std::ranges::equal(list, rhs.list, [](const Constraint* a, const Constraint* b) {
        return a->isEquivalentTo(*b);
    });
}

void ConstraintList::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("list");
    for (auto constraint : list) {
        serializer.serialize(*constraint);
    }
    serializer.endArray();
}

// Gets the symbol whose rand mode determines whether the given expression
// refers to a random variable. A packed structure or union is treated as a single
// integral variable whose members cannot be individually rand [18.4], so members
// and selects of packed values refer to the containing variable.
static const Symbol* getRandVarReference(const Expression& expr) {
    const Expression* value = nullptr;
    switch (expr.kind) {
        case ExpressionKind::ElementSelect:
            value = &expr.as<ElementSelectExpression>().value();
            break;
        case ExpressionKind::RangeSelect:
            value = &expr.as<RangeSelectExpression>().value();
            break;
        case ExpressionKind::MemberAccess:
            value = &expr.as<MemberAccessExpression>().value();
            break;
        case ExpressionKind::Conversion:
            if (auto& conv = expr.as<ConversionExpression>(); conv.isImplicit())
                return getRandVarReference(conv.operand());
            break;
        default:
            break;
    }

    if (value && value->type->isIntegral())
        return getRandVarReference(*value);

    return expr.getSymbolReference();
}

// Reports that a constraint target is not a random variable. Members of unpacked
// structs and unions are only random if they are individually declared rand [18.4];
// other tools accept references to such members and simply don't randomize them,
// so that case gets its own downgradable diagnostic.
// Returns true if the reported diagnostic is a hard error.
static bool reportNonRandom(const ASTContext& context, const Symbol* sym, DiagCode code,
                            SourceRange range) {
    if (sym && sym->kind == SymbolKind::Field && context.getRandMode(*sym) == RandMode::None) {
        context.addDiag(diag::NonRandStructMember, range) << sym->name;
        return false;
    }

    context.addDiag(code, range);
    return true;
}

struct ConstraintExprVisitor {
    const ASTContext& context;
    bool failed = false;
    bool isTop = true;
    bool sawRandVars = false;
    bool isSoft;

    ConstraintExprVisitor(const ASTContext& context, bool isSoft) :
        context(context), isSoft(isSoft) {}

    template<typename T>
    bool visit(const T& expr) {
        if (failed || expr.bad())
            return fail();

        if constexpr (std::is_base_of_v<Expression, T>) {
            if (auto sym = getRandVarReference(expr)) {
                RandMode mode = context.getRandMode(*sym);
                if (mode != RandMode::None)
                    sawRandVars = true;

                if (isSoft && mode == RandMode::RandC)
                    context.addDiag(diag::RandCInSoft, expr.sourceRange);
            }

            bool childrenHaveRand = false;

            if constexpr (HasVisitExprs<T, ConstraintExprVisitor>) {
                // Inside call and select expressions we don't care about the types.
                // This allows things like selections of associative arrays and built-in methods
                // on arrays of strings to work as long as the actual operators at the top level
                // don't have those types.
                if (expr.kind != ExpressionKind::ElementSelect &&
                    expr.kind != ExpressionKind::MemberAccess &&
                    expr.kind != ExpressionKind::Call) {

                    const bool oldTop = std::exchange(isTop, false);
                    const bool oldSawRand = std::exchange(sawRandVars, false);
                    expr.visitExprs(*this);
                    isTop = oldTop;
                    childrenHaveRand = sawRandVars;
                    sawRandVars = oldSawRand;
                }
            }

            switch (expr.kind) {
                case ExpressionKind::Streaming:
                case ExpressionKind::NewArray:
                case ExpressionKind::NewClass:
                case ExpressionKind::CopyClass:
                    context.addDiag(diag::ExprNotConstraint, expr.sourceRange);
                    return fail();
                case ExpressionKind::RealLiteral:
                case ExpressionKind::TimeLiteral:
                    if (context.getCompilation().languageVersion() < LanguageVersion::v1800_2023) {
                        context.addDiag(diag::NonIntegralConstraintLiteral, expr.sourceRange);
                        return fail();
                    }
                    break;
                case ExpressionKind::IntegerLiteral:
                    if (expr.template as<IntegerLiteral>().getValue().hasUnknown()) {
                        context.addDiag(diag::UnknownConstraintLiteral, expr.sourceRange);
                        return fail();
                    }
                    return true;
                case ExpressionKind::UnbasedUnsizedIntegerLiteral:
                    if (expr.template as<UnbasedUnsizedIntegerLiteral>().getValue().hasUnknown()) {
                        context.addDiag(diag::UnknownConstraintLiteral, expr.sourceRange);
                        return fail();
                    }
                    return true;
                case ExpressionKind::BinaryOp: {
                    auto& binExpr = expr.template as<BinaryExpression>();
                    switch (binExpr.op) {
                        case BinaryOperator::CaseEquality:
                        case BinaryOperator::CaseInequality:
                        case BinaryOperator::WildcardEquality:
                        case BinaryOperator::WildcardInequality:
                            context.addDiag(diag::ExprNotConstraint, expr.sourceRange);
                            return fail();
                        case BinaryOperator::Equality:
                        case BinaryOperator::Inequality:
                        case BinaryOperator::GreaterThanEqual:
                        case BinaryOperator::GreaterThan:
                        case BinaryOperator::LessThanEqual:
                        case BinaryOperator::LessThan:
                        case BinaryOperator::LogicalAnd:
                        case BinaryOperator::LogicalOr:
                        case BinaryOperator::LogicalImplication:
                        case BinaryOperator::LogicalEquivalence:
                            // We previously ignored invalid types of NamedValues when
                            // we visited subexpressions. If there were any rand vars
                            // used in our subexpressions we should re-check named values
                            // for the stricter integral / numeric type requirements.
                            if (childrenHaveRand) {
                                if (ValueExpressionBase::isKind(binExpr.left().kind) &&
                                    !checkType(binExpr.left())) {
                                    return fail();
                                }

                                if (ValueExpressionBase::isKind(binExpr.right().kind) &&
                                    !checkType(binExpr.right())) {
                                    return fail();
                                }
                            }
                            break;
                        default:
                            break;
                    }
                    break;
                }
                case ExpressionKind::NamedValue:
                case ExpressionKind::HierarchicalValue:
                    if (!isTop)
                        return true;
                    break;
                case ExpressionKind::ValueRange:
                    return true;
                case ExpressionKind::Dist: {
                    // Additional restrictions on dist expressions:
                    // - must contain at least one 'rand' var
                    // - cannot contain any 'randc' vars
                    bool anyRandVars = false;
                    auto& left = expr.template as<DistExpression>().left();
                    left.visitSymbolReferences([&](const Expression& subExpr, const Symbol& sym) {
                        RandMode mode = context.getRandMode(sym);
                        if (mode == RandMode::Rand)
                            anyRandVars = true;
                        else if (mode == RandMode::RandC)
                            context.addDiag(diag::RandCInDist, subExpr.sourceRange);
                    });

                    if (!anyRandVars)
                        context.addDiag(diag::RandNeededInDist, left.sourceRange);
                    return true;
                }
                case ExpressionKind::Call: {
                    auto& call = expr.template as<CallExpression>();
                    if (call.getSubroutineKind() == SubroutineKind::Task) {
                        context.addDiag(diag::TaskInConstraint, expr.sourceRange);
                        return fail();
                    }

                    if (!call.isSystemCall()) {
                        const SubroutineSymbol& sub = *std::get<0>(call.subroutine);
                        for (auto arg : sub.getArguments()) {
                            if (arg->direction == ArgumentDirection::Out ||
                                arg->direction == ArgumentDirection::InOut ||
                                (arg->direction == ArgumentDirection::Ref &&
                                 !arg->flags.has(VariableFlags::Const))) {
                                context.addDiag(diag::OutRefFuncConstraint, expr.sourceRange);
                                return fail();
                            }
                        }
                    }
                    break;
                }
                default:
                    break;
            }

            if (!checkType(expr))
                return fail();
        }

        return true;
    }

private:
    bool hasRandVars(const Expression& expr) const {
        bool result = false;
        expr.visitSymbolReferences([&](const Expression&, const Symbol& sym) {
            if (context.getRandMode(sym) != RandMode::None)
                result = true;
        });
        return result;
    }

    bool fail() {
        failed = true;
        return false;
    }

    bool checkType(const Expression& expr) {
        auto languageVersion = context.getCompilation().languageVersion();
        if (!expr.type->isValidForRand(RandMode::Rand, languageVersion) &&
            !expr.type->isUnbounded()) {
            // Subexpressions may have operands that are neither integral nor real
            // as long as they contain no random variables [18.3].
            if (!isTop && languageVersion >= LanguageVersion::v1800_2023 && !hasRandVars(expr)) {
                return true;
            }

            // Some tools allow 'string' expressions (typically equality comparisons)
            // within constraint if-conditions. The LRM requires the predicate to be
            // boolean-convertible but does not explicitly require all sub-expressions to be
            // rand-valid types. Only emit the softer diagnostic when we are inside a
            // sub-expression (e.g. a function call inside an if-condition comparison);
            // a string value used directly as a top-level constraint expression is always wrong.
            if (expr.type->isString() && !isTop) {
                context.addDiag(diag::StringConstraintExpr, expr.sourceRange);
                return true;
            }
            context.addDiag(diag::InvalidConstraintExpr, expr.sourceRange) << *expr.type;
            return false;
        }
        return true;
    }
};

Constraint& ExpressionConstraint::fromSyntax(const ExpressionConstraintSyntax& syntax,
                                             const ASTContext& context) {
    auto& comp = context.getCompilation();
    bool isSoft = syntax.soft.kind == TokenKind::SoftKeyword;
    auto& expr = Expression::bind(*syntax.expr, context);
    auto result = comp.emplace<ExpressionConstraint>(expr, isSoft);
    if (expr.bad())
        return badConstraint(comp, result);

    ConstraintExprVisitor visitor(context, isSoft);
    if (!expr.visit(visitor))
        return badConstraint(comp, result);

    return *result;
}

bool ExpressionConstraint::isEquivalentImpl(const ExpressionConstraint& rhs) const {
    return expr.isEquivalentTo(rhs.expr) && isSoft == rhs.isSoft;
}

void ExpressionConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
    serializer.write("isSoft", isSoft);
}

Constraint& ImplicationConstraint::fromSyntax(const ImplicationConstraintSyntax& syntax,
                                              const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& pred = Expression::bind(*syntax.left, context);
    auto& body = Constraint::bind(*syntax.constraints, context);
    auto result = comp.emplace<ImplicationConstraint>(pred, body);
    if (pred.bad() || body.bad())
        return badConstraint(comp, result);

    ConstraintExprVisitor visitor(context, /* isSoft */ false);
    if (!pred.visit(visitor))
        return badConstraint(comp, result);

    return *result;
}

bool ImplicationConstraint::isEquivalentImpl(const ImplicationConstraint& rhs) const {
    return predicate.isEquivalentTo(rhs.predicate) && body.isEquivalentTo(rhs.body);
}

void ImplicationConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.write("predicate", predicate);
    serializer.write("body", body);
}

Constraint& ConditionalConstraint::fromSyntax(const ConditionalConstraintSyntax& syntax,
                                              const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& pred = Expression::bind(*syntax.condition, context);
    auto& ifBody = Constraint::bind(*syntax.constraints, context);

    const Constraint* elseBody = nullptr;
    if (syntax.elseClause)
        elseBody = &Constraint::bind(*syntax.elseClause->constraints, context);

    auto result = comp.emplace<ConditionalConstraint>(pred, ifBody, elseBody);
    if (pred.bad() || ifBody.bad() || (elseBody && elseBody->bad()))
        return badConstraint(comp, result);

    ConstraintExprVisitor visitor(context, /* isSoft */ false);
    if (!pred.visit(visitor) || !context.requireBooleanConvertible(pred))
        return badConstraint(comp, result);

    return *result;
}

bool ConditionalConstraint::isEquivalentImpl(const ConditionalConstraint& rhs) const {
    return predicate.isEquivalentTo(rhs.predicate) && ifBody.isEquivalentTo(rhs.ifBody) &&
           bool(elseBody) == bool(rhs.elseBody) &&
           (!elseBody || elseBody->isEquivalentTo(*rhs.elseBody));
}

void ConditionalConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.write("predicate", predicate);
    serializer.write("ifBody", ifBody);
    if (elseBody)
        serializer.write("elseBody", *elseBody);
}

static bool isAllowedForUniqueness(const Type& type, LanguageVersion languageVersion) {
    if (type.isIntegral())
        return true;

    if (languageVersion >= LanguageVersion::v1800_2023 && type.isFloating())
        return true;

    if (type.isUnpackedArray())
        return isAllowedForUniqueness(*type.getArrayElementType(), languageVersion);

    return false;
}

Constraint& UniquenessConstraint::fromSyntax(const UniquenessConstraintSyntax& syntax,
                                             const ASTContext& context) {
    auto& comp = context.getCompilation();
    const auto lv = comp.languageVersion();

    bool bad = false;
    const Type* commonType = nullptr;
    SmallVector<const Expression*> items;
    for (auto item : syntax.ranges->valueRanges) {
        // Ranges are allowed by the grammar but not as uniqueness items.
        if (item->kind == SyntaxKind::ValueRangeExpression) {
            context.addDiag(diag::InvalidUniquenessExpr, item->sourceRange());
            bad = true;
            continue;
        }

        auto& expr = Expression::bind(*item, context);
        items.push_back(&expr);

        if (expr.bad()) {
            bad = true;
        }
        else {
            // Item types are compared after stripping unpacked array dimensions,
            // since whole arrays contribute their elements to the set.
            const Type* itemType = expr.type;
            while (itemType->isUnpackedArray())
                itemType = itemType->getArrayElementType();

            // Items may be any variables; non-random ones act as state
            // variables, which other tools accept.
            auto sym = getRandVarReference(expr);
            if (sym && !VariableSymbol::isKind(sym->kind))
                sym = nullptr;

            if (!sym || !isAllowedForUniqueness(*itemType, lv)) {
                if (!sym)
                    context.addDiag(diag::InvalidUniquenessExpr, expr.sourceRange);
                else
                    context.addDiag(diag::BadUniquenessType, expr.sourceRange) << *expr.type;
                bad = true;
            }
            else {
                RandMode mode = context.getRandMode(*sym);
                if (mode == RandMode::RandC)
                    context.addDiag(diag::RandCInUnique, expr.sourceRange);
                else if (!commonType)
                    commonType = itemType;
                else if (!commonType->isEquivalent(*itemType)) {
                    // All variables used in a uniqueness constraint must have equivalent types.
                    if (!bad && !commonType->isError() && !itemType->isError()) {
                        auto& diag = context.addDiag(diag::InequivalentUniquenessTypes,
                                                     expr.sourceRange);
                        diag << sym->name << *itemType << *commonType;
                        bad = true;
                    }
                }
            }
        }
    }

    auto result = comp.emplace<UniquenessConstraint>(items.copy(comp));
    if (bad)
        return badConstraint(comp, result);

    return *result;
}

bool UniquenessConstraint::isEquivalentImpl(const UniquenessConstraint& rhs) const {
    return std::ranges::equal(items, rhs.items, [](const Expression* a, const Expression* b) {
        return a->isEquivalentTo(*b);
    });
}

void UniquenessConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("items");
    for (auto item : items)
        serializer.serialize(*item);
    serializer.endArray();
}

static std::pair<const Symbol*, SourceRange> getConstraintPrimary(const Expression& expr) {
    auto sym = getRandVarReference(expr);
    if (expr.kind == ExpressionKind::Call) {
        auto& call = expr.template as<CallExpression>();
        if (call.getKnownSystemName() == parsing::KnownSystemName::ArraySize &&
            call.arguments().size() == 1) {
            // Only the size of a dynamic array or queue is random; the size of an
            // associative array is not randomizable [18.4].
            auto& arg0 = *call.arguments()[0];
            if (arg0.type->isAssociativeArray())
                return {nullptr, expr.sourceRange};
            return {getRandVarReference(arg0), arg0.sourceRange};
        }
    }
    return {sym, expr.sourceRange};
}

Constraint& DisableSoftConstraint::fromSyntax(const DisableConstraintSyntax& syntax,
                                              const ASTContext& context) {
    auto& comp = context.getCompilation();
    auto& expr = Expression::bind(*syntax.name, context);
    auto result = comp.emplace<DisableSoftConstraint>(expr);
    if (expr.bad())
        return badConstraint(comp, result);

    auto [sym, sourceRange] = getConstraintPrimary(expr);
    if (!sym || context.getRandMode(*sym) != RandMode::Rand) {
        if (reportNonRandom(context, sym, diag::BadDisableSoft, sourceRange))
            return badConstraint(comp, result);
    }

    return *result;
}

bool DisableSoftConstraint::isEquivalentImpl(const DisableSoftConstraint& rhs) const {
    return target.isEquivalentTo(rhs.target);
}

void DisableSoftConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.write("target", target);
}

Constraint& SolveBeforeConstraint::fromSyntax(const SolveBeforeConstraintSyntax& syntax,
                                              const ASTContext& context) {
    bool bad = false;
    auto bindExprs = [&](auto& list, auto& results) {
        for (auto item : list) {
            auto& expr = Expression::bind(*item, context);
            results.push_back(&expr);

            if (expr.bad()) {
                bad = true;
                continue;
            }

            auto [sym, sourceRange] = getConstraintPrimary(expr);
            if (!sym || context.getRandMode(*sym) == RandMode::None)
                reportNonRandom(context, sym, diag::BadSolveBefore, sourceRange);
            else if (sym && context.getRandMode(*sym) == RandMode::RandC)
                context.addDiag(diag::RandCInSolveBefore, sourceRange);
            else if (!expr.type->isNumeric())
                context.addDiag(diag::BadSolveBeforeType, expr.sourceRange) << *expr.type;
        }
    };

    auto& comp = context.getCompilation();
    SmallVector<const Expression*> solve;
    SmallVector<const Expression*> after;
    bindExprs(syntax.beforeExpr, solve);
    bindExprs(syntax.afterExpr, after);

    auto result = comp.emplace<SolveBeforeConstraint>(solve.copy(comp), after.copy(comp));
    if (bad)
        return badConstraint(comp, result);

    return *result;
}

bool SolveBeforeConstraint::isEquivalentImpl(const SolveBeforeConstraint& rhs) const {
    return std::ranges::equal(solve, rhs.solve,
                              [](const Expression* a, const Expression* b) {
                                  return a->isEquivalentTo(*b);
                              }) &&
           std::ranges::equal(after, rhs.after, [](const Expression* a, const Expression* b) {
               return a->isEquivalentTo(*b);
           });
}

void SolveBeforeConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("solve");
    for (auto item : solve)
        serializer.serialize(*item);
    serializer.endArray();

    serializer.startArray("after");
    for (auto item : after)
        serializer.serialize(*item);
    serializer.endArray();
}

Constraint& ForeachConstraint::fromSyntax(const LoopConstraintSyntax& syntax,
                                          const ASTContext& context) {
    auto& comp = context.getCompilation();

    ASTContext iterCtx = context;
    SmallVector<ForeachLoopStatement::LoopDim, 4> dims;
    auto arrayRef = ForeachLoopStatement::buildLoopDims(*syntax.loopList, iterCtx, dims);
    if (!arrayRef)
        return badConstraint(comp, nullptr);

    // Set the parent pointer on the iterator variables in case
    // someone inspects them later. We just created these in the
    // method above so the const_cast is safe.
    for (auto& dim : dims) {
        if (dim.loopVar)
            const_cast<IteratorSymbol*>(dim.loopVar)->setParent(*context.scope);
    }

    // The loop variables share the scope of the foreach constraint [18.5.7.1], so
    // their names must be distinct, as they are for a procedural foreach loop.
    for (size_t i = 0; i < dims.size(); i++) {
        auto var = dims[i].loopVar;
        if (!var)
            continue;

        for (size_t j = 0; j < i; j++) {
            auto prev = dims[j].loopVar;
            if (prev && prev->name == var->name) {
                auto& diag = context.addDiag(diag::Redefinition, var->location);
                diag << var->name;
                diag.addNote(diag::NotePreviousDefinition, prev->location);
                break;
            }
        }
    }

    iterCtx.addTemporaryEnums(*syntax.constraints);
    auto& body = Constraint::bind(*syntax.constraints, iterCtx);
    auto result = comp.emplace<ForeachConstraint>(*arrayRef, dims.copy(comp), body);
    if (body.bad())
        return badConstraint(comp, result);

    return *result;
}

bool ForeachConstraint::isEquivalentImpl(const ForeachConstraint& rhs) const {
    return arrayRef.isEquivalentTo(rhs.arrayRef) && body.isEquivalentTo(rhs.body) &&
           std::ranges::equal(loopDims, rhs.loopDims,
                              [](auto& a, auto& b) { return a.isEquivalentTo(b); });
}

void ForeachConstraint::serializeTo(ASTSerializer& serializer) const {
    serializer.write("arrayRef", arrayRef);

    serializer.startArray("loopDims");
    for (auto& r : loopDims) {
        serializer.startObject();
        serializer.write("range", r.range ? r.range->toString() : "[]");
        if (r.loopVar)
            serializer.write("var", *r.loopVar);
        serializer.endObject();
    }
    serializer.endArray();

    serializer.write("body", body);
}

} // namespace slang::ast
