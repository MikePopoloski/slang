//------------------------------------------------------------------------------
// SelectExpressions.cpp
// Definitions for selection expressions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/expressions/SelectExpressions.h"

#include <fmt/format.h>

#include "slang/ast/ASTSerializer.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/Lookup.h"
#include "slang/ast/TypeProvider.h"
#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CoverSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/NetType.h"
#include "slang/diagnostics/ConstEvalDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/syntax/AllSyntax.h"

namespace slang::ast {

using namespace syntax;

// The number of bits in each element of the outermost packed dimension
// of an interconnect, or nullopt if the type isn't one.
static std::optional<int32_t> getUntypedElementWidth(const Type& type) {
    auto& ct = type.getCanonicalType();
    if (!ct.isUntypedType())
        return std::nullopt;

    auto& ut = ct.as<UntypedType>();
    return int32_t(ut.getPackedWidth() / ut.getOuterRange().width());
}

static BumpAllocator& allocOf(Compilation& comp) {
    return comp;
}

static BumpAllocator& allocOf(const TypeProvider& typeProvider) {
    return typeProvider.alloc;
}

template<typename TTypeProvider>
static const Type& getIndexedType(TTypeProvider& typeProvider, const ASTContext& context,
                                  const Type& valueType, SourceRange exprRange,
                                  SourceRange valueRange, bool isRangeSelect) {
    const Type& ct = valueType.getCanonicalType();
    if (ct.isUntypedType()) {
        // Selects of an interconnect net are also untyped; their type comes
        // from what they connect to. If the net has packed dimensions, the
        // select removes the outermost one (range selects replace it later).
        auto& ut = ct.as<UntypedType>();
        if (ut.packedDims.empty())
            context.addDiag(diag::CannotIndexScalar, exprRange) << valueRange;
        return ut.getSelectedType(allocOf(typeProvider), std::nullopt);
    }
    else if (ct.isArray()) {
        auto& elemType = *ct.getArrayElementType();
        if (ct.kind == SymbolKind::PackedArrayType && ct.isSigned())
            return elemType.makeUnsigned(typeProvider);

        return elemType;
    }
    else if (ct.kind == SymbolKind::StringType && !isRangeSelect) {
        return typeProvider.getByteType();
    }
    else if (!ct.isIntegral()) {
        if (!ct.isError()) {
            auto code = isRangeSelect ? diag::BadSliceType : diag::BadIndexExpression;
            auto& diag = context.addDiag(code, exprRange);
            diag << valueRange;
            diag << valueType;
        }
        return typeProvider.getErrorType();
    }
    else if (ct.isScalar()) {
        // Some tools allow bit-select on a scalar; the result is the scalar's element
        // type. The diagnostic can be downgraded for compatibility.
        auto& diag = context.addDiag(diag::CannotIndexScalar, exprRange);
        diag << valueRange;
        return ct.isFourState() ? typeProvider.getLogicType() : typeProvider.getBitType();
    }
    else if (ct.isFourState()) {
        return typeProvider.getLogicType();
    }
    else {
        return typeProvider.getBitType();
    }
}

static void checkForVectoredSelect(const Expression& value, SourceRange range,
                                   const ASTContext& context) {
    if (auto sym = value.getSymbolReference();
        sym && sym->kind == SymbolKind::Net &&
        sym->as<NetSymbol>().expansionHint == NetSymbol::Vectored) {

        auto& diag = context.addDiag(diag::SelectOfVectoredNet, range);
        diag.addNote(diag::NoteDeclarationHere, sym->location);
    }
}

// Returns true if the given select operand refers to one of the unpacked
// dimensions of an array of nets, as opposed to the data type of the nettype.
static bool isSelectOfNetArray(const Expression& val, const NetSymbol& net) {
    // Count how many of the net's unpacked dimensions are already consumed by
    // element selects. Range selects don't consume a dimension.
    uint32_t depth = 0;
    for (auto curr = &val;;) {
        if (curr->kind == ExpressionKind::ElementSelect) {
            depth++;
            curr = &curr->as<ElementSelectExpression>().value();
        }
        else if (curr->kind == ExpressionKind::RangeSelect) {
            curr = &curr->as<RangeSelectExpression>().value();
        }
        else {
            break;
        }
    }

    // Count the unpacked dimensions of the net array itself, which wrap the
    // data type of the nettype.
    auto& dataType = net.netType.getDataType();
    auto type = &net.getType();
    uint32_t arrayDims = 0;
    while (!type->isMatching(dataType) && type->isUnpackedArray()) {
        arrayDims++;
        type = type->getArrayElementType();
    }

    return depth < arrayDims;
}

template<typename T>
bool requireLValueHelper(const T& expr, const ASTContext& context, SourceLocation location,
                         bitmask<AssignFlags> flags) {
    auto& val = expr.value();
    if (val.kind == ExpressionKind::Concatenation || val.kind == ExpressionKind::Streaming) {
        // Selects of concatenations are not allowed to be lvalues.
        if (!location)
            location = expr.sourceRange.start();

        auto& diag = context.addDiag(diag::ExpressionNotAssignable, location);
        diag << expr.sourceRange;
        return false;
    }

    if (auto sym = val.getSymbolReference(); sym && sym->isValue()) {
        // Selecting a whole net from an array of nets of a user-defined nettype
        // is fine, but selects into the nettype's data type are not [10.3.2].
        if (auto net = sym->template as_if<NetSymbol>();
            net && net->netType.netKind == NetType::UserDefined && !isSelectOfNetArray(val, *net)) {
            context.addDiag(diag::UserDefPartialDriver, expr.sourceRange) << sym->name;
            return false;
        }
    }

    // Check the type of the selected value rather than the root symbol's type
    // so that dynamic arrays nested in fixed-size arrays are caught too.
    if (flags.has(AssignFlags::NonBlocking) && val.type->isDynamicallySizedArray()) {
        if (!location)
            location = expr.sourceRange.start();

        context.addDiag(diag::NonblockingDynamicAssign, location) << expr.sourceRange;
        return false;
    }

    if (context.flags.has(ASTFlags::NonProcedural)) {
        if constexpr (std::is_same_v<T, RangeSelectExpression>) {
            if (!context.eval(expr.left()) || !context.eval(expr.right()))
                return false;
        }
        else {
            if (!context.eval(expr.selector()))
                return false;
        }
    }

    return val.requireLValue(context, location, flags);
}

Expression& ElementSelectExpression::fromSyntax(Compilation& compilation, Expression& value,
                                                const ExpressionSyntax& syntax,
                                                SourceRange fullRange, const ASTContext& context) {
    // Selects of vectored nets are disallowed.
    checkForVectoredSelect(value, fullRange, context);

    const Type& valueType = *value.type;
    const Type& resultType = getIndexedType(compilation, context, valueType, syntax.sourceRange(),
                                            value.sourceRange, false);

    // The selector expression is never an lvalue, even if we are otherwise
    // in an lvalue context.
    ASTContext selectorCtx = context;
    selectorCtx.flags &= ~ASTFlags::LValue;

    // If the selector has an error, keep the bound value so its references
    // can still be found.
    auto badSelect = [&](const Expression& sel) -> Expression& {
        return badExpr(compilation, compilation.emplace<ElementSelectExpression>(resultType, value,
                                                                                 sel, fullRange));
    };

    // If this is an associative array with a specific index target, we need to bind
    // as an rvalue to get the right conversion applied.
    const Expression* selector = nullptr;
    if (valueType.isAssociativeArray()) {
        auto indexType = valueType.getAssociativeIndexType();
        if (indexType) {
            selector = &bindRValue(*indexType, syntax, {}, selectorCtx);

            // A floating point index isn't implicitly converted to an integral
            // index type [7.8.4].
            if (indexType->isIntegral() && selector->kind == ExpressionKind::Conversion) {
                auto& conv = selector->as<ConversionExpression>();
                if (conv.isImplicit() && conv.operand().type->isFloating()) {
                    selectorCtx.addDiag(diag::ExprMustBeIntegral, conv.operand().sourceRange)
                        << *conv.operand().type;
                    return badSelect(*selector);
                }
            }
        }
    }

    if (!selector) {
        bitmask<ASTFlags> flags;
        if (valueType.isQueue() || valueType.isError())
            flags = ASTFlags::AllowUnboundedLiteral | ASTFlags::AllowUnboundedLiteralArithmetic;

        selector = &selfDetermined(compilation, syntax, selectorCtx, flags);
        if (!selector->type->isUnbounded() && !value.bad() &&
            !selectorCtx.requireIntegral(*selector)) {
            return badSelect(*selector);
        }
    }

    auto result = compilation.emplace<ElementSelectExpression>(resultType, value, *selector,
                                                               fullRange);
    if (value.bad() || selector->bad() || result->bad())
        return badExpr(compilation, result);

    // If the selector is constant, and the underlying type has a fixed range,
    // we can do checking at compile time that it's within bounds.
    // Only do that if we're not in an unevaluated conditional branch.
    if (valueType.hasFixedRange()) {
        ConstantValue selVal;
        if (!context.inUnevaluatedBranch() && (selVal = context.tryEval(*selector))) {
            std::optional<int32_t> index = selVal.integer().as<int32_t>();
            if (!index || !valueType.getFixedRange().containsPoint(*index)) {
                auto& diag = context.addDiag(diag::IndexOOB, selector->sourceRange);
                diag << selVal;
                diag << *value.type;

                // Don't return an error -- this diagnostic can be suppressed
                // and the LRM defines what an out of bounds access resolves to.
                result->warnedAboutIndex = true;
            }
        }
    }
    else if (context.flags.has(ASTFlags::NonProcedural)) {
        context.addDiag(diag::DynamicNotProcedural, fullRange);
    }

    return *result;
}

Expression& ElementSelectExpression::fromConstant(const TypeProvider& typeProvider,
                                                  Expression& value, int32_t index,
                                                  const ASTContext& context) {
    auto& indexExpr = IntegerLiteral::fromConstant(typeProvider, index);
    auto& resultType = getIndexedType(typeProvider, context, *value.type, indexExpr.sourceRange,
                                      value.sourceRange, false);

    auto& alloc = typeProvider.alloc;
    auto result = alloc.emplace<ElementSelectExpression>(resultType, value, indexExpr,
                                                         value.sourceRange);
    if (value.bad() || indexExpr.bad() || result->bad())
        return badExpr(alloc, result);

    return *result;
}

bool ElementSelectExpression::isConstantSelect(EvalContext& context) const {
    return value().type->hasFixedRange() && !selector().eval(context).bad();
}

// Returns true if evaluating the given expression could modify a variable.
static bool hasSideEffects(const Expression& expr) {
    bool result = false;
    auto visitor = makeVisitor([&](auto&, const AssignmentExpression&) { result = true; },
                               [&](auto& v, const CallExpression& call) {
                                   // Constant functions can only take input arguments
                                   // and can't access variables outside of themselves,
                                   // so only system subroutines (e.g. queue methods)
                                   // can modify anything.
                                   if (call.isSystemCall())
                                       result = true;
                                   else
                                       v.visitDefault(call);
                               },
                               [&](auto& v, const UnaryExpression& unary) {
                                   switch (unary.op) {
                                       case UnaryOperator::Preincrement:
                                       case UnaryOperator::Predecrement:
                                       case UnaryOperator::Postincrement:
                                       case UnaryOperator::Postdecrement:
                                           result = true;
                                           break;
                                       default:
                                           v.visitDefault(unary);
                                           break;
                                   }
                               });
    expr.visit(visitor);
    return result;
}

// The functions below evaluate select expressions without copying the entire
// value being selected from when only a small part of it is needed. The value
// operand is evaluated by reference where possible: to a cached constant, a
// parameter value, a local variable, or a part of one of those.
//
// A local variable can only be read in place if none of the selectors in
// the expression can modify a variable; otherwise a selector could change
// the value being selected from after it has been read. Checking for that
// requires walking the whole expression, so it's done lazily, only once we
// find a local that is expensive to copy.
namespace {

class LocalRefCheck {
public:
    explicit LocalRefCheck(const Expression& select) : select(select) {}

    bool allowed() {
        if (!result)
            result = !hasSideEffects(select);
        return *result;
    }

private:
    const Expression& select;
    std::optional<bool> result;
};

} // namespace

static const ConstantValue& evalValueRef(const Expression& expr, EvalContext& context,
                                         ConstantValue& storage, LocalRefCheck& localRefs);

// The select functions below perform a selection on @a cv, the already evaluated
// value operand of a select expression. If the selected value is a part of @a cv,
// @a part is set to point at it and the returned value is unused. Otherwise the
// computed result is returned, which is a bad value if the selection failed.

static ConstantValue selectElement(const ElementSelectExpression& expr, EvalContext& context,
                                   const ConstantValue& cv, const ConstantValue*& part) {
    if (!cv)
        return nullptr;

    bool softFail = false;
    ConstantValue associativeIndex;
    auto range = expr.evalIndex(context, cv, associativeIndex, softFail);
    if (!range && associativeIndex.bad()) {
        if (softFail)
            return expr.type->getDefaultValue();
        else
            return nullptr;
    }

    // Handling for packed and unpacked arrays, all integer types.
    const Type& valType = *expr.value().type;
    if (valType.hasFixedRange()) {
        // For fixed types, we know we will always be in range, so just do the selection.
        if (valType.isUnpackedArray()) {
            part = &cv.elements()[size_t(range->left)];
            return nullptr;
        }

        // Make sure sign and four-statedness are correct.
        auto& type = *expr.type;
        ConstantValue slice = cv.integer().slice(range->left, range->right);
        return slice.convertToInt(type.getBitWidth(), type.isSigned(), type.isFourState());
    }

    // Handling for associative arrays.
    if (valType.isAssociativeArray()) {
        auto& map = *cv.map();
        if (auto it = map.find(associativeIndex); it != map.end()) {
            part = &it->second;
            return nullptr;
        }

        // If there is a user specified default, return that without warning.
        if (map.defaultValue) {
            part = &map.defaultValue;
            return nullptr;
        }

        // Otherwise issue a warning and use the default default.
        context.addDiag(diag::ConstEvalAssociativeElementNotFound, expr.selector().sourceRange)
            << expr.value().sourceRange << associativeIndex;
        return expr.type->getDefaultValue();
    }

    // Handling for strings, dynamic arrays, and queues.
    SLANG_ASSERT(range->left == range->right);
    if (valType.isString())
        return cv.getSlice(range->left, range->right, nullptr);

    part = &cv.at(size_t(range->left));
    return nullptr;
}

static ConstantValue selectMember(const MemberAccessExpression& expr, EvalContext& context,
                                  const ConstantValue& cv, const ConstantValue*& part);

// Evaluates a select expression to a value.
template<auto Select, typename T>
static ConstantValue evalSelect(const T& expr, EvalContext& context) {
    LocalRefCheck localRefs(expr);
    ConstantValue storage;
    auto& cv = evalValueRef(expr.value(), context, storage, localRefs);

    // Note: every path returns `result` so that it can be constructed in place.
    const ConstantValue* part = nullptr;
    ConstantValue result = Select(expr, context, cv, part);
    if (part) {
        if (&cv == &storage)
            result = std::move(*const_cast<ConstantValue*>(part));
        else
            result = *part;
    }
    return result;
}

// Evaluates a select expression by reference, for use as the value operand
// of another select.
template<auto Select, typename T>
static const ConstantValue& evalSelectRef(const T& expr, EvalContext& context,
                                          ConstantValue& storage, LocalRefCheck& localRefs) {
    auto& cv = evalValueRef(expr.value(), context, storage, localRefs);

    const ConstantValue* part = nullptr;
    ConstantValue result = Select(expr, context, cv, part);
    if (!part) {
        storage = std::move(result);
        return storage;
    }

    if (&cv != &storage)
        return *part;

    // The part lives within the temporary storage, so move it out
    // to become the new value of that storage.
    result = std::move(*const_cast<ConstantValue*>(part));
    storage = std::move(result);
    return storage;
}

static const ConstantValue& evalNamedValueRef(const NamedValueExpression& expr,
                                              EvalContext& context, ConstantValue& storage,
                                              LocalRefCheck& localRefs) {
    auto& result = expr.evalRef(context, storage);
    if (&result == &storage || !result)
        return result;

    switch (expr.symbol.kind) {
        case SymbolKind::Parameter:
        case SymbolKind::EnumValue:
        case SymbolKind::Specparam:
            // These values are immutable, so it's always safe to refer to them.
            return result;
        default:
            break;
    }

    // This is a local variable. Copy it unless doing so would be expensive
    // and it's safe to refer to it in place.
    bool cheapToCopy = result.isInteger() ? result.integer().isSingleWord()
                                          : result.isReal() || result.isShortReal();
    if (cheapToCopy || !localRefs.allowed()) {
        storage = result;
        return storage;
    }

    return result;
}

static const ConstantValue& evalValueRef(const Expression& expr, EvalContext& context,
                                         ConstantValue& storage, LocalRefCheck& localRefs) {
    switch (expr.kind) {
        case ExpressionKind::NamedValue:
        case ExpressionKind::ElementSelect:
        case ExpressionKind::MemberAccess:
            break;
        default:
            storage = expr.eval(context);
            return storage;
    }

    // Mirror what Expression::eval does before calling evalImpl. If results
    // are being cached we go through eval so that they get stored.
    if (auto constant = expr.getConstant())
        return *constant;

    if (expr.bad() || context.cacheResults()) {
        storage = expr.eval(context);
        return storage;
    }

    if (!expr.type->isClass() &&
        !context.checkBitCount(expr.type->getBitstreamWidth(), expr.sourceRange)) {
        return ConstantValue::Invalid;
    }

    switch (expr.kind) {
        case ExpressionKind::NamedValue:
            return evalNamedValueRef(expr.as<NamedValueExpression>(), context, storage, localRefs);
        case ExpressionKind::ElementSelect:
            return evalSelectRef<selectElement>(expr.as<ElementSelectExpression>(), context,
                                                storage, localRefs);
        case ExpressionKind::MemberAccess:
            return evalSelectRef<selectMember>(expr.as<MemberAccessExpression>(), context, storage,
                                               localRefs);
        default:
            SLANG_UNREACHABLE;
    }
}

ConstantValue ElementSelectExpression::evalImpl(EvalContext& context) const {
    return evalSelect<selectElement>(*this, context);
}

LValue ElementSelectExpression::evalLValueImpl(EvalContext& context) const {
    LValue lval = value().evalLValue(context);
    if (!lval)
        return nullptr;

    ConstantValue loadedVal;
    if (!value().type->hasFixedRange())
        loadedVal = lval.load();

    bool softFail = false;
    ConstantValue associativeIndex;
    auto range = evalIndex(context, loadedVal, associativeIndex, softFail,
                           /* allowQueueAppend */ true);
    if (!range && associativeIndex.bad()) {
        if (!softFail)
            return nullptr;

        // Add an out of bounds entry so that reads will return the default
        // and writes will be ignored.
        lval.addIndexOutOfBounds(type->getDefaultValue());
        return lval;
    }

    // Handling for packed and unpacked arrays, all integer types.
    const Type& valType = *value().type;
    if (valType.hasFixedRange()) {
        // For fixed types, we know we will always be in range, so just do the selection.
        if (valType.isUnpackedArray())
            lval.addIndex(range->left, type->getDefaultValue());
        else
            lval.addBitSlice(*range);
        return lval;
    }

    // Handling for associative arrays.
    if (valType.isAssociativeArray()) {
        lval.addArrayLookup(std::move(associativeIndex), type->getDefaultValue());
        return lval;
    }

    // Handling for strings, dynamic arrays, and queues.
    SLANG_ASSERT(range->left == range->right);
    lval.addIndex(range->left, type->getDefaultValue());

    return lval;
}

std::optional<ConstantRange> ElementSelectExpression::evalIndex(EvalContext& context,
                                                                const ConstantValue& val,
                                                                ConstantValue& associativeIndex,
                                                                bool& softFail,
                                                                bool allowQueueAppend) const {
    auto prevQ = context.getQueueTarget();
    if (val.isQueue())
        context.setQueueTarget(&val);

    ConstantValue cs = selector().eval(context);

    context.setQueueTarget(prevQ);
    if (!cs)
        return std::nullopt;

    const Type& valType = *value().type;
    if (valType.isAssociativeArray()) {
        if (cs.hasUnknown())
            context.addDiag(diag::ConstEvalAssociativeIndexInvalid, selector().sourceRange) << cs;
        else
            associativeIndex = std::move(cs);
        softFail = true;
        return std::nullopt;
    }

    std::optional<int32_t> index = cs.integer().as<int32_t>();
    if (!index && valType.isUnpackedArray() && !valType.hasFixedRange() &&
        cs.integer().hasUnknown()) {
        // An index with x or z bits into a dynamic array or queue is
        // invalid; reads return the default value and writes are ignored.
        context.addDiag(diag::ConstEvalDynamicArrayIndex, sourceRange)
            << cs << valType << (val ? val.size() : 0);
        softFail = true;
        return std::nullopt;
    }

    if (!index) {
        if (!warnedAboutIndex)
            context.addDiag(diag::IndexOOB, sourceRange) << cs << valType;
        softFail = true;
        return std::nullopt;
    }

    if (valType.hasFixedRange()) {
        ConstantRange range = valType.getFixedRange();
        if (!range.containsPoint(*index)) {
            if (!warnedAboutIndex)
                context.addDiag(diag::IndexOOB, sourceRange) << cs << valType;
            softFail = true;
            return std::nullopt;
        }

        if (valType.isUnpackedArray()) {
            // Unpacked arrays are stored reversed in memory, so reverse the range here.
            range = range.reverse();
            int32_t i = range.translateIndex(*index);
            return ConstantRange{i, i};
        }

        // For packed arrays, we're selecting bit ranges, not necessarily single bits,
        // so multiply out by the width of each element.
        int32_t width = getUntypedElementWidth(valType).value_or((int32_t)type->getBitWidth());
        int32_t i = range.translateIndex(*index) * width;
        return ConstantRange{i + width - 1, i};
    }

    if (val) {
        // A write may target the append slot one past the end of a queue; a
        // read at that index is out of bounds and returns the element default.
        size_t maxIndex = val.size();
        if (val.isQueue() && allowQueueAppend)
            maxIndex++;

        if (*index < 0 || size_t(*index) >= maxIndex) {
            context.addDiag(diag::ConstEvalDynamicArrayIndex, sourceRange)
                << cs << valType << maxIndex;
            softFail = true;
            return std::nullopt;
        }
    }
    else if (*index < 0) {
        context.addDiag(diag::IndexOOB, sourceRange) << cs << valType;
        softFail = true;
        return std::nullopt;
    }

    return ConstantRange{*index, *index};
}

bool ElementSelectExpression::requireLValueImpl(const ASTContext& context, SourceLocation location,
                                                bitmask<AssignFlags> flags) const {
    return requireLValueHelper(*this, context, location, flags);
}

bool ElementSelectExpression::isEquivalentImpl(const ElementSelectExpression& rhs) const {
    return value().isEquivalentTo(rhs.value()) && selector().isEquivalentTo(rhs.selector());
}

void ElementSelectExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.write("value", value());
    serializer.write("selector", selector());
}

template<typename TContext>
static bool checkRangeOverflow(ConstantRange range, TContext& context, SourceRange sourceRange) {
    if (range.fullWidth() > INT32_MAX) {
        context.addDiag(diag::RangeWidthOverflow, sourceRange);
        return true;
    }
    return false;
}

Expression& RangeSelectExpression::fromSyntax(Compilation& comp, Expression& value,
                                              const RangeSelectSyntax& syntax,
                                              SourceRange fullRange, const ASTContext& context) {
    // Left and right are either the extents of a part-select, in which case they must
    // both be constant, or the left hand side is the start and the right hand side is
    // the width of an indexed part select, in which case only the rhs need be constant.
    RangeSelectionKind selectionKind;
    switch (syntax.kind) {
        case SyntaxKind::SimpleRangeSelect:
            selectionKind = RangeSelectionKind::Simple;
            break;
        case SyntaxKind::AscendingRangeSelect:
            selectionKind = RangeSelectionKind::IndexedUp;
            break;
        case SyntaxKind::DescendingRangeSelect:
            selectionKind = RangeSelectionKind::IndexedDown;
            break;
        default:
            SLANG_UNREACHABLE;
    }

    if (!value.bad() && value.type->isAssociativeArray()) {
        context.addDiag(diag::RangeSelectAssociative, fullRange);
        return badExpr(comp, nullptr);
    }

    // Selection expressions don't need to be const if we're selecting from a queue.
    bitmask<ASTFlags> extraFlags;
    bool isQueue = value.type->isQueue();
    if (isQueue || value.bad())
        extraFlags = ASTFlags::AllowUnboundedLiteral | ASTFlags::AllowUnboundedLiteralArithmetic;

    // The selector expressions are never lvalues, even if we are otherwise
    // in an lvalue context.
    ASTContext selectorCtx = context;
    selectorCtx.flags &= ~ASTFlags::LValue;

    auto& left = bind(*syntax.left, selectorCtx, extraFlags);
    auto& right = bind(*syntax.right, selectorCtx, extraFlags);

    auto result = comp.emplace<RangeSelectExpression>(selectionKind, comp.getErrorType(), value,
                                                      left, right, fullRange);

    if (value.bad() || left.bad() || right.bad())
        return badExpr(comp, result);

    if (!left.type->isUnbounded() && !context.requireIntegral(left))
        return badExpr(comp, result);

    if (!right.type->isUnbounded() && !context.requireIntegral(right))
        return badExpr(comp, result);

    const Type& valueType = *value.type;
    const Type& elementType = getIndexedType(comp, context, valueType, syntax.sourceRange(),
                                             value.sourceRange, true);
    if (elementType.isError())
        return badExpr(comp, result);

    // Selects of vectored nets are disallowed.
    checkForVectoredSelect(value, fullRange, context);

    if (!valueType.hasFixedRange() && context.flags.has(ASTFlags::NonProcedural)) {
        context.addDiag(diag::DynamicNotProcedural, fullRange);
    }

    // If this is selecting from a queue, the result is always a queue.
    if (isQueue) {
        result->type = comp.emplace<QueueType>(elementType, 0u);
        return *result;
    }

    // If this is a streaming concatenation's "with" range, we also don't
    // require a constant width, but we'll try to validate it if we see
    // that the bounds are constant anyway.
    if (context.flags.has(ASTFlags::StreamingWithRange)) {
        if (context.inUnevaluatedBranch() || !context.tryEval(right) ||
            (selectionKind == RangeSelectionKind::Simple && !context.tryEval(left))) {
            result->type = comp.emplace<QueueType>(elementType, 0u);
            return *result;
        }
    }

    std::optional<int32_t> rv = context.evalInteger(right);
    if (!rv)
        return badExpr(comp, result);

    // If the array type has a fixed range, validate that the range we're selecting is allowed.
    SourceRange errorRange{left.sourceRange.start(), right.sourceRange.end()};
    if (valueType.hasFixedRange()) {
        ConstantRange selectionRange;
        ConstantRange valueRange = valueType.getFixedRange();

        // Helper function for validating the bounds of the selection.
        auto validateRange = [&](ConstantRange range) {
            if (!valueRange.containsPoint(range.left) || !valueRange.containsPoint(range.right)) {
                auto& diag = context.addDiag(diag::RangeOOB, errorRange);
                diag << range.left << range.right;
                diag << valueType;

                result->warnedAboutRange = true;
            }
        };

        if (selectionKind == RangeSelectionKind::Simple) {
            std::optional<int32_t> lv = context.evalInteger(left);
            if (!lv)
                return badExpr(comp, result);

            selectionRange = {*lv, *rv};
            if (checkRangeOverflow(selectionRange, context, errorRange))
                return badExpr(comp, result);

            if (selectionRange.isDescending() != valueRange.isDescending() &&
                selectionRange.width() > 1 && valueRange.width() > 1) {
                if (!context.inUnevaluatedBranch()) {
                    auto& diag = context.addDiag(diag::RangeSelectReversed, errorRange);
                    diag << selectionRange.left << selectionRange.right;
                    diag << valueType;
                }

                // The LRM doesn't specify behavior here; we treat the select as
                // entirely out of bounds at runtime (reads yield the default value
                // and writes are ignored), but the width is still well defined so
                // we give it a type in the same direction as the value's range.
                selectionRange = selectionRange.reverse();
                result->warnedAboutRange = true;
            }
            else if (!context.inUnevaluatedBranch()) {
                validateRange(selectionRange);
            }
        }
        else {
            if (!context.requireGtZero(rv, right.sourceRange))
                return badExpr(comp, result);

            // If the lhs is a known constant, we can check that now too.
            ConstantValue leftVal;
            std::optional<int32_t> index;
            if (!context.inUnevaluatedBranch() && (leftVal = context.tryEval(left))) {
                index = leftVal.integer().as<int32_t>();
                if (!index) {
                    // Don't return an error -- this diagnostic can be suppressed
                    // and the LRM defines what an invalid part-select resolves to.
                    auto& diag = context.addDiag(diag::IndexOOB, left.sourceRange);
                    diag << leftVal;
                    diag << valueType;
                    result->warnedAboutRange = true;
                }
            }

            if (index) {
                auto range = ConstantRange::getIndexedRange(*index, *rv, valueRange.isDescending(),
                                                            selectionKind ==
                                                                RangeSelectionKind::IndexedUp);
                if (!range) {
                    context.addDiag(diag::RangeWidthOverflow, errorRange);
                    return badExpr(comp, result);
                }

                selectionRange = *range;
                validateRange(selectionRange);
            }
            else {
                // Otherwise, the resulting range will start with the fixed lower bound of the type.
                int32_t l = selectionKind == RangeSelectionKind::IndexedUp ? valueRange.lower()
                                                                           : valueRange.upper();
                auto range = ConstantRange::getIndexedRange(l, *rv, valueRange.isDescending(),
                                                            selectionKind ==
                                                                RangeSelectionKind::IndexedUp);
                if (!range) {
                    context.addDiag(diag::RangeWidthOverflow, errorRange);
                    return badExpr(comp, result);
                }

                selectionRange = *range;

                if (bitwidth_t(*rv) > valueRange.width()) {
                    auto& diag = context.addDiag(diag::RangeWidthOOB, right.sourceRange);
                    diag << *rv;
                    diag << valueType;
                }
            }
        }

        // At this point, all expressions are good, ranges have been validated and
        // we know the final width of the selection, so pick the result type and we're done.
        if (auto& ct = valueType.getCanonicalType(); ct.isUntypedType()) {
            result->type = &ct.as<UntypedType>().getSelectedType(comp, selectionRange);
        }
        else if (valueType.isUnpackedArray()) {
            result->type = &FixedSizeUnpackedArrayType::fromDim(comp, context, elementType,
                                                                selectionRange, errorRange);
        }
        else {
            result->type = &PackedArrayType::fromDim(comp, context, elementType, selectionRange,
                                                     errorRange);
        }
    }
    else {
        // Otherwise, this is a dynamic array so we can't validate much. We should check that
        // the selection order is correct for simple ranges -- dynamic arrays only permit
        // ascending [0..N] ordering.
        ConstantRange selectionRange;
        if (selectionKind == RangeSelectionKind::Simple) {
            std::optional<int32_t> lv = context.evalInteger(left);
            if (!lv)
                return badExpr(comp, result);

            selectionRange = {*lv, *rv};
            if (selectionRange.isDescending() && selectionRange.width() > 1) {
                if (!context.inUnevaluatedBranch()) {
                    auto& diag = context.addDiag(diag::RangeSelectReversed, errorRange);
                    diag << selectionRange.left << selectionRange.right;
                    diag << valueType;
                }

                // As above, treat this as out of bounds at runtime but
                // still give it a well defined type.
                selectionRange = selectionRange.reverse();
                result->warnedAboutRange = true;
            }
        }
        else {
            if (!context.requireGtZero(rv, right.sourceRange))
                return badExpr(comp, result);

            selectionRange.left = 0;
            selectionRange.right = *rv - 1;
        }

        result->type = &FixedSizeUnpackedArrayType::fromDim(comp, context, elementType,
                                                            selectionRange, errorRange);
    }

    return *result;
}

Expression& RangeSelectExpression::fromConstant(const TypeProvider& typeProvider, Expression& value,
                                                ConstantRange range, const ASTContext& context,
                                                RangeSelectionKind selectionKind) {
    auto& left = IntegerLiteral::fromConstant(typeProvider, range.left);
    auto& right = IntegerLiteral::fromConstant(typeProvider, range.right);

    auto& alloc = typeProvider.alloc;
    auto result = alloc.emplace<RangeSelectExpression>(selectionKind, typeProvider.getErrorType(),
                                                       value, left, right, value.sourceRange);
    if (value.bad() || left.bad() || right.bad())
        return badExpr(alloc, result);

    const Type& valueType = *value.type;
    const Type& elementType = getIndexedType(typeProvider, context, valueType, value.sourceRange,
                                             value.sourceRange, true);

    if (elementType.isError())
        return badExpr(alloc, result);

    const auto valueRange = valueType.getFixedRange();
    if (selectionKind != RangeSelectionKind::Simple) {
        range = ConstantRange::getIndexedRange(range.left, range.right, valueRange.isDescending(),
                                               selectionKind == RangeSelectionKind::IndexedUp)
                    .value();
    }

    // This method is only called on expressions with a fixed range type.
    SLANG_ASSERT(valueType.hasFixedRange());

    // A reversed selection is treated as out of bounds when evaluated,
    // but the type still follows the direction of the value's range.
    if (range.isDescending() != valueRange.isDescending() && range.width() > 1 &&
        valueRange.width() > 1) {
        range = range.reverse();
    }

    if (auto& ct = valueType.getCanonicalType(); ct.isUntypedType()) {
        result->type = &ct.as<UntypedType>().getSelectedType(alloc, range);
    }
    else if (valueType.isUnpackedArray()) {
        result->type = &FixedSizeUnpackedArrayType::fromDim(alloc, context, elementType, range,
                                                            result->sourceRange);
    }
    else {
        result->type = &PackedArrayType::fromDim(alloc, context, elementType, range,
                                                 result->sourceRange);
    }

    return *result;
}

bool RangeSelectExpression::isConstantSelect(EvalContext& context) const {
    return value().type->hasFixedRange() && left().eval(context) && right().eval(context);
}

ConstantValue RangeSelectExpression::evalImpl(EvalContext& context) const {
    ConstantValue storage;
    LocalRefCheck localRefs(*this);
    auto& cv = evalValueRef(value(), context, storage, localRefs);
    if (!cv)
        return nullptr;

    bool softFail = false;
    auto range = evalRange(context, cv, /* enforceBounds */ false, softFail);
    if (!range)
        return softFail ? type->getDefaultValue() : nullptr;

    // If this is a queue, we didn't verify the ordering of the selection.
    // Check if it's reversed here and issue a warning if so.
    if (value().type->isQueue() && range->isDescending() && range->left != range->right) {
        context.addDiag(diag::ConstEvalQueueRange, sourceRange) << range->left << range->right;
        return value().type->getDefaultValue();
    }

    auto result = cv.getSlice(range->upper(), range->lower(),
                              type->getArrayElementType()->getDefaultValue());

    // Out of bounds bits are sliced out as X, so for two-state
    // types we need to convert them to zero.
    if (result.isInteger() && !type->isFourState())
        result.integer().flattenUnknowns();

    return result;
}

LValue RangeSelectExpression::evalLValueImpl(EvalContext& context) const {
    LValue lval = value().evalLValue(context);
    if (!lval)
        return nullptr;

    ConstantValue loadedVal;
    if (!value().type->hasFixedRange())
        loadedVal = lval.load();

    bool softFail = false;
    auto range = evalRange(context, loadedVal, /* enforceBounds */ false, softFail);
    if (!range) {
        if (!softFail)
            return nullptr;

        // Add an out of bounds entry so that reads will return the default
        // and writes will be ignored.
        lval.addIndexOutOfBounds(type->getDefaultValue());
        return lval;
    }

    if (value().type->isIntegral())
        lval.addBitSlice(*range);
    else
        lval.addArraySlice(*range, type->getArrayElementType()->getDefaultValue());

    return lval;
}

std::optional<ConstantRange> RangeSelectExpression::evalRange(EvalContext& context,
                                                              const ConstantValue& val,
                                                              bool enforceBounds,
                                                              bool& softFail) const {
    auto prevQ = context.getQueueTarget();
    if (val.isQueue())
        context.setQueueTarget(&val);

    ConstantValue cl = left().eval(context);
    ConstantValue cr = right().eval(context);

    context.setQueueTarget(prevQ);
    if (!cl || !cr)
        return std::nullopt;

    const Type& valueType = *value().type;

    // A queue slice with x or z bits in either bound yields the empty queue.
    if (valueType.isQueue() && selectionKind == RangeSelectionKind::Simple &&
        (cl.integer().hasUnknown() || cr.integer().hasUnknown())) {
        softFail = true;
        return std::nullopt;
    }

    std::optional<int32_t> li = cl.integer().as<int32_t>();
    std::optional<int32_t> ri = cr.integer().as<int32_t>();
    if (!li) {
        // An indexed part-select with an invalid base (x / z bits or out of range)
        // is out of bounds, which the LRM defines to read as the default value
        // and to have no effect when written.
        if (selectionKind != RangeSelectionKind::Simple) {
            if (!warnedAboutRange)
                context.addDiag(diag::IndexOOB, left().sourceRange) << cl << valueType;
            softFail = true;
            return std::nullopt;
        }

        context.addDiag(diag::IndexValueInvalid, left().sourceRange) << cl << valueType;
        return std::nullopt;
    }
    if (!ri) {
        context.addDiag(diag::IndexValueInvalid, right().sourceRange) << cr << valueType;
        return std::nullopt;
    }

    ConstantRange result;
    if (selectionKind == RangeSelectionKind::Simple) {
        result = {*li, *ri};
        if (checkRangeOverflow(result, context, sourceRange))
            return std::nullopt;

        // A selection that is reversed relative to the value's range is
        // treated as entirely out of bounds; reads return the default value
        // and writes are ignored. A warning was already issued at bind time.
        // Queues are handled separately by the caller.
        if (result.width() > 1 && !valueType.isQueue()) {
            bool reversed;
            if (valueType.hasFixedRange()) {
                auto valueRange = valueType.getFixedRange();
                reversed = valueRange.width() > 1 &&
                           result.isDescending() != valueRange.isDescending();
            }
            else {
                reversed = result.isDescending();
            }

            if (reversed) {
                softFail = true;
                return std::nullopt;
            }
        }
    }
    else {
        bool isDescending = false;
        if (valueType.hasFixedRange())
            isDescending = valueType.getFixedRange().isDescending();

        auto range = ConstantRange::getIndexedRange(*li, *ri, isDescending,
                                                    selectionKind == RangeSelectionKind::IndexedUp);
        if (!range) {
            context.addDiag(diag::RangeWidthOverflow, sourceRange);
            return std::nullopt;
        }

        result = *range;
    }

    if (valueType.hasFixedRange()) {
        ConstantRange valueRange = valueType.getFixedRange();
        if (!warnedAboutRange &&
            (!valueRange.containsPoint(result.left) || !valueRange.containsPoint(result.right))) {
            auto& diag = context.addDiag(diag::RangeOOB, sourceRange);
            diag << result.left << result.right;
            diag << valueType;
        }

        if (enforceBounds) {
            result.left = std::min(std::max(result.left, valueRange.lower()), valueRange.upper());
            result.right = std::min(std::max(result.right, valueRange.lower()), valueRange.upper());
        }

        if (!valueType.isPackedArray() && !valueType.isUntypedType()) {
            if (valueType.isUnpackedArray()) {
                // Unpacked arrays are stored reversed in memory, so reverse the range here.
                valueRange = valueRange.reverse();
            }
            result.left = valueRange.translateIndex(result.left);
            result.right = valueRange.translateIndex(result.right);
            return result;
        }

        // For packed arrays we're potentially selecting multi-bit elements.
        auto untypedWidth = getUntypedElementWidth(valueType);
        int32_t width = untypedWidth ? *untypedWidth
                                     : (int32_t)valueType.getArrayElementType()->getBitWidth();
        result.left = valueRange.translateIndex(result.left) * width + width - 1;
        result.right = valueRange.translateIndex(result.right) * width;

        return result;
    }

    // Out of bounds ranges are allowed, we just issue a warning.
    if (!val.bad()) {
        size_t size = val.size();
        if (result.left < 0 || result.right < 0 || size_t(result.left) >= size ||
            size_t(result.right) >= size) {

            auto& diag = context.addDiag(diag::ConstEvalDynamicArrayRange, sourceRange);
            diag << result.left << result.right;
            diag << valueType;
            diag << size;
        }

        if (enforceBounds) {
            result.left = std::min(std::max(result.left, 0), int32_t(size));
            result.right = std::min(std::max(result.right, 0), int32_t(size));
        }
    }
    else if (result.left < 0 || result.right < 0) {
        auto& diag = context.addDiag(diag::RangeOOB, sourceRange);
        diag << result.left << result.right;
        diag << valueType;

        if (enforceBounds) {
            result.left = std::max(result.left, 0);
            result.right = std::max(result.right, 0);
        }
    }

    return result;
}

bool RangeSelectExpression::requireLValueImpl(const ASTContext& context, SourceLocation location,
                                              bitmask<AssignFlags> flags) const {
    return requireLValueHelper(*this, context, location, flags);
}

bool RangeSelectExpression::isEquivalentImpl(const RangeSelectExpression& rhs) const {
    return value().isEquivalentTo(rhs.value()) && getSelectionKind() == rhs.getSelectionKind() &&
           left().isEquivalentTo(rhs.left()) && right().isEquivalentTo(rhs.right());
}

void RangeSelectExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.write("selectionKind", toString(selectionKind));
    serializer.write("value", value());
    serializer.write("left", left());
    serializer.write("right", right());
}

static Expression* tryBindSpecialMethod(Compilation& compilation, const Expression& expr,
                                        const LookupResult::MemberSelector& selector,
                                        const InvocationExpressionSyntax* invocation,
                                        const ArrayOrRandomizeMethodExpressionSyntax* withClause,
                                        const ASTContext& context) {
    auto sym = expr.getSymbolReference();
    if (!sym)
        return nullptr;

    // There is a built-in 'rand_mode' method that is present on every 'rand' and 'randc'
    // class property, and additionally on unpacked subelements of those properties.
    if (selector.name == "rand_mode"sv) {
        auto randSym = expr.getSymbolReference(/* allowPacked */ false);
        if (!randSym || randSym->getRandMode() == RandMode::None)
            return nullptr;

        return CallExpression::fromBuiltInMethod(compilation, SymbolKind::ClassProperty, expr,
                                                 selector.name, invocation, withClause, context);
    }

    // Once an iterator's index method has been renamed via index_argument, the
    // default name is no longer available [7.12].
    if (sym->kind == SymbolKind::Iterator && selector.name == "index"sv &&
        sym->as<IteratorSymbol>().indexMethodName != "index"sv) {
        return nullptr;
    }

    return CallExpression::fromBuiltInMethod(compilation, sym->kind, expr, selector.name,
                                             invocation, withClause, context);
}

Expression& MemberAccessExpression::fromSelector(
    Compilation& comp, Expression& expr, const LookupResult::MemberSelector& selector,
    const InvocationExpressionSyntax* invocation,
    const ArrayOrRandomizeMethodExpressionSyntax* withClause, const ASTContext& context,
    bool isFromLookupChain, bool isDottedAccess) {

    // If the selector name is invalid just give up early.
    if (selector.name.empty())
        return badExpr(comp, &expr);

    // The source range of the entire member access starts from the value being selected.
    SourceRange range{expr.sourceRange.start(), selector.nameRange.end()};

    // Special cases for built-in iterator methods that don't cleanly fit the general
    // mold of looking up members via the type of the expression.
    if (expr.kind == ExpressionKind::NamedValue) {
        auto& sym = expr.as<NamedValueExpression>().symbol;
        auto symKind = sym.kind;
        if (symKind == SymbolKind::Iterator) {
            auto& iter = sym.as<IteratorSymbol>();
            if (iter.indexMethodName == selector.name) {
                auto result = CallExpression::fromBuiltInMethod(comp, symKind, expr, "index"sv,
                                                                invocation, withClause, context);
                if (result)
                    return *result;
            }
        }
    }
    else if (expr.kind == ExpressionKind::Call && isFromLookupChain) {
        // It's an error to dot select from a call expression that
        // doesn't include parentheses, which it doesn't iff
        // isFromLookupChain is set.
        context.addDiag(diag::ChainedMethodParens, range);
    }

    auto warnIfNotProcedural = [&] {
        if (context.flags.has(ASTFlags::NonProcedural))
            context.addDiag(diag::DynamicNotProcedural, range);
    };
    auto errorIfAssertion = [&] {
        if (context.flags.has(ASTFlags::AssertionExpr)) {
            context.addDiag(diag::ClassMemberInAssertion, range);
            return true;
        }
        return false;
    };

    // This might look like a member access but actually be a built-in type method.
    const Type& type = expr.type->getCanonicalType();
    const Scope* scope = nullptr;
    switch (type.kind) {
        case SymbolKind::PackedStructType:
        case SymbolKind::UnpackedStructType:
        case SymbolKind::PackedUnionType:
        case SymbolKind::UnpackedUnionType:
            scope = &type.as<Scope>();
            break;
        case SymbolKind::ClassType: {
            auto& ct = type.as<ClassType>();
            if (auto base = ct.getBaseClass(); base && base->isError())
                return badExpr(comp, &expr);

            // A rand object handle is itself a random variable, so rand_mode on it applies
            // to that variable instead of to the random variables within the object.
            if (selector.name == "rand_mode"sv) {
                if (auto result = tryBindSpecialMethod(comp, expr, selector, invocation, withClause,
                                                       context)) {
                    return *result;
                }
            }

            scope = &ct;
            break;
        }
        case SymbolKind::CovergroupType:
            scope = &type.as<CovergroupType>().getBody();
            break;
        case SymbolKind::EnumType:
        case SymbolKind::StringType:
        case SymbolKind::FixedSizeUnpackedArrayType:
        case SymbolKind::DynamicArrayType:
        case SymbolKind::AssociativeArrayType:
        case SymbolKind::QueueType:
        case SymbolKind::EventType:
        case SymbolKind::SequenceType: {
            if (auto result = tryBindSpecialMethod(comp, expr, selector, invocation, withClause,
                                                   context)) {
                return *result;
            }

            return CallExpression::fromSystemMethod(comp, expr, selector, invocation, withClause,
                                                    context);
        }
        case SymbolKind::ErrorType:
            return badExpr(comp, &expr);
        case SymbolKind::VoidType:
            if (auto sym = expr.getSymbolReference()) {
                if (sym->kind == SymbolKind::Coverpoint) {
                    scope = &sym->as<CoverpointSymbol>();
                    break;
                }
                else if (sym->kind == SymbolKind::CoverCross) {
                    scope = &sym->as<CoverCrossSymbol>();
                    break;
                }
            }
            [[fallthrough]];
        default: {
            if (auto result = tryBindSpecialMethod(comp, expr, selector, invocation, withClause,
                                                   context)) {
                return *result;
            }

            auto& diag = context.addDiag(diag::InvalidMemberAccess, selector.dotLocation);
            diag << expr.sourceRange;
            diag << selector.nameRange;
            diag << *expr.type;
            return badExpr(comp, &expr);
        }
    }

    auto bindMissingMember = [&]() -> Expression& {
        if (auto result = tryBindSpecialMethod(comp, expr, selector, invocation, withClause,
                                               context)) {
            return *result;
        }

        auto& diag = context.addDiag(diag::UnknownMember, selector.nameRange);
        diag << expr.sourceRange;
        diag << selector.name;

        // Coverpoints and crosses are void typed, so name them instead.
        auto& scopeSym = scope->asSymbol();
        if (scopeSym.kind == SymbolKind::Coverpoint)
            diag << fmt::format("coverpoint '{}'", scopeSym.name);
        else if (scopeSym.kind == SymbolKind::CoverCross)
            diag << fmt::format("cross '{}'", scopeSym.name);
        else
            diag << *expr.type;
        Lookup::addTypoCorrectionNote(diag, selector.name, *scope);
        return badExpr(comp, &expr);
    };

    // The built-in methods of a covergroup, coverpoint, or cross aren't declared in
    // its scope, but they can be selected from it [19.8].
    const Symbol* member = scope->find(selector.name);
    if (!member) {
        member = CovergroupBodySymbol::findBuiltInMethod(*scope, selector.name);
        if (!member)
            return bindMissingMember();
    }

    // The member's type might still be in the process of being resolved,
    // if it's being accessed from within its own definition.
    if (auto declaredType = member->getDeclaredType();
        declaredType && declaredType->isEvaluating()) {
        auto& diag = context.addDiag(diag::RecursiveDefinition, selector.nameRange);
        diag << member->name;
        diag.addNote(diag::NoteDeclarationHere, member->location);
        return badExpr(comp, &expr);
    }

    auto bindMethodCall = [&](const SubroutineSymbol& sub) -> Expression& {
        Lookup::ensureVisible(sub, context, selector.nameRange);
        if (!sub.flags.has(MethodFlags::Static)) {
            // A match item may call a method, such as a covergroup's sample [19.8.1].
            if (!context.flags.has(ASTFlags::MatchItem) && errorIfAssertion())
                return badExpr(comp, &expr);

            warnIfNotProcedural();
        }
        return CallExpression::fromLookup(comp, &sub, &expr, invocation, withClause, range,
                                          context);
    };

    switch (member->kind) {
        case SymbolKind::Field: {
            auto& field = member->as<FieldSymbol>();
            return *comp.emplace<MemberAccessExpression>(field.getType(), expr, field, range);
        }
        case SymbolKind::ClassProperty: {
            Lookup::ensureVisible(*member, context, selector.nameRange);
            auto& prop = member->as<ClassPropertySymbol>();
            if (prop.lifetime == VariableLifetime::Automatic) {
                if (errorIfAssertion())
                    return badExpr(comp, &expr);

                warnIfNotProcedural();
            }

            // We need to note the reference to the property here.
            context.noteReference(prop, isDottedAccess);

            return *comp.emplace<MemberAccessExpression>(prop.getType(), expr, prop, range);
        }
        case SymbolKind::Subroutine:
            return bindMethodCall(member->as<SubroutineSymbol>());
        case SymbolKind::CoverageBin:
            // Bins can only be selected from their coverpoint in binsof expressions [19.6].
            // Elsewhere the name can refer to a built-in method instead.
            if (!context.flags.has(ASTFlags::AllowCoverpoint)) {
                if (auto method = CovergroupBodySymbol::findBuiltInMethod(*scope, selector.name))
                    return bindMethodCall(*method);
                return bindMissingMember();
            }
            [[fallthrough]];
        case SymbolKind::ConstraintBlock:
        case SymbolKind::Coverpoint:
        case SymbolKind::CoverCross: {
            warnIfNotProcedural();
            return *comp.emplace<MemberAccessExpression>(comp.getVoidType(), expr, *member, range);
        }
        case SymbolKind::EnumValue:
            // The thing being selected from doesn't actually matter, since the
            // enum value is a constant.
            return ValueExpressionBase::fromSymbol(context, *member, nullptr, range);
        default: {
            if (member->isValue()) {
                auto& value = member->as<ValueSymbol>();
                return *comp.emplace<MemberAccessExpression>(value.getType(), expr, value, range);
            }

            auto& diag = context.addDiag(diag::InvalidClassAccess, selector.dotLocation);
            diag << selector.nameRange;
            diag << expr.sourceRange;
            diag << selector.name;
            diag << *expr.type;
            return badExpr(comp, &expr);
        }
    }
}

Expression& MemberAccessExpression::fromSyntax(
    Compilation& compilation, const MemberAccessExpressionSyntax& syntax,
    const InvocationExpressionSyntax* invocation,
    const ArrayOrRandomizeMethodExpressionSyntax* withClause, const ASTContext& context) {

    auto name = syntax.name.valueText();
    Expression& lhs = selfDetermined(compilation, *syntax.left, context);
    if (lhs.bad() || name.empty())
        return badExpr(compilation, &lhs);

    LookupResult::MemberSelector selector;
    selector.name = name;
    selector.dotLocation = syntax.dot.location();
    selector.nameRange = syntax.name.range();

    // A member select on an expression of virtual interface type (such as a call that
    // returns one) looks up the member in the interface, the same as a select on a
    // virtual interface variable does.
    if (lhs.type->isVirtualInterface()) {
        LookupResult::Selector selectors[] = {selector};
        LookupResult result;
        Lookup::selectChild(*lhs.type, lhs.sourceRange, selectors, context, result);

        result.reportDiags(context);
        if (!result.found)
            return badExpr(compilation, &lhs);

        return bindLookupResult(compilation, result, invocation, withClause, context, &lhs);
    }

    auto& result = fromSelector(compilation, lhs, selector, invocation, withClause, context,
                                /* isFromLookupChain */ false, /* isDottedAccess */ false);

    if (result.kind != ExpressionKind::Call && !result.bad()) {
        if (invocation) {
            auto& diag = context.addDiag(diag::ExpressionNotCallable, invocation->sourceRange());
            diag << selector.nameRange;
            return badExpr(compilation, &result);
        }

        if (withClause)
            context.addDiag(diag::UnexpectedWithClause, withClause->with.range());
    }

    return result;
}

// This iterator is used when translating values between different union members.
// It walks recursively down through unpacked struct members and allows retrieving
// corresponding constant values in member order, as long as they are equivalent
// with the next expected type.
class RecursiveStructMemberIterator {
public:
    RecursiveStructMemberIterator(const ConstantValue& startVal, const Type& startType) {
        curr.val = &startVal;
        curr.type = &startType;

        if (curr.type->isUnpackedStruct()) {
            auto fields = curr.type->getCanonicalType().as<UnpackedStructType>().fields;
            curr.fieldIt = fields.begin();
            curr.fieldEnd = fields.end();
            prepNext();
        }
    }

    const ConstantValue* tryConsume(const Type& targetType) {
        if (!curr.type)
            return nullptr;

        if (!curr.type->isUnpackedStruct()) {
            if (!curr.type->isEquivalent(targetType))
                return nullptr;

            curr.type = nullptr;
            return curr.val;
        }

        if (!(*curr.fieldIt)->getType().isEquivalent(targetType))
            return nullptr;

        auto result = &curr.val->at(curr.valIndex);
        curr.next();
        prepNext();
        return result;
    }

private:
    void prepNext() {
        if (curr.fieldIt == curr.fieldEnd) {
            if (stack.empty()) {
                curr.type = nullptr;
                return;
            }

            curr = stack.back();
            stack.pop_back();

            curr.next();
            prepNext();
        }
        else {
            auto& type = (*curr.fieldIt)->getType();
            if (type.isUnpackedStruct()) {
                stack.emplace_back(curr);

                auto fields = type.getCanonicalType().as<UnpackedStructType>().fields;
                curr.type = &type;
                curr.val = &curr.val->at(curr.valIndex);
                curr.fieldIt = fields.begin();
                curr.fieldEnd = fields.end();
                curr.valIndex = 0;
                prepNext();
            }
        }
    }

    using FieldIt = std::span<const FieldSymbol* const>::iterator;

    struct State {
        const ConstantValue* val = nullptr;
        const Type* type = nullptr;
        size_t valIndex = 0;
        FieldIt fieldIt;
        FieldIt fieldEnd;

        void next() {
            fieldIt++;
            valIndex++;
        }
    };

    State curr;
    SmallVector<State, 4> stack;
};

static bool translateUnionMembers(ConstantValue& result, const Type& targetType,
                                  RecursiveStructMemberIterator& rsmi) {
    // If the target type is still an unpacked struct then recurse deeper until we
    // reach a non-struct member that can be assigned a value.
    if (targetType.isUnpackedStruct()) {
        size_t i = 0;
        for (auto field : targetType.as<UnpackedStructType>().fields) {
            if (!translateUnionMembers(result.at(i++), field->getType().getCanonicalType(), rsmi)) {
                return false;
            }
        }
        return true;
    }

    auto val = rsmi.tryConsume(targetType);
    if (val) {
        result = *val;
        return true;
    }

    return false;
}

static bool checkPackedUnionTag(const Type& valueType, const SVInt& val, uint32_t expectedTag,
                                EvalContext& context, SourceRange sourceRange,
                                std::string_view memberName) {
    uint32_t tagBits = valueType.as<PackedUnionType>().tagBits;
    if (tagBits) {
        bitwidth_t bits = val.getBitWidth();
        auto tag = val.slice(int32_t(bits - 1), int32_t(bits - tagBits)).as<uint32_t>();
        if (!tag || *tag != expectedTag) {
            context.addDiag(diag::ConstEvalTaggedUnion, sourceRange) << memberName;
            return false;
        }
    }

    return true;
}

static ConstantValue selectMember(const MemberAccessExpression& expr, EvalContext& context,
                                  const ConstantValue& cv, const ConstantValue*& part) {
    if (!cv)
        return nullptr;

    auto& member = expr.member;
    auto& type = *expr.type;
    auto& field = member.as<FieldSymbol>();
    auto& valueType = expr.value().type->getCanonicalType();
    if (valueType.isUnpackedStruct()) {
        part = &cv.elements()[field.fieldIndex];
        return nullptr;
    }

    if (valueType.isUnpackedUnion()) {
        auto& unionVal = cv.unionVal();
        if (unionVal->activeMember == field.fieldIndex) {
            part = &unionVal->value;
            return nullptr;
        }

        if (valueType.isTaggedUnion()) {
            // Tagged unions can only be accessed via their active member.
            context.addDiag(diag::ConstEvalTaggedUnion, expr.sourceRange) << member.name;
            return nullptr;
        }

        // This member isn't active, so in general it's not safe (or even
        // possible) to access it. An exception is made for the common initial
        // sequence of equivalent types, so check for that here and if found
        // translate the values across.
        ConstantValue result = type.getDefaultValue();
        if (unionVal->activeMember) {
            // Get the type of the member that is currently active.
            auto& currType = valueType.as<UnpackedUnionType>()
                                 .fields[*unionVal->activeMember]
                                 ->getType()
                                 .getCanonicalType();

            RecursiveStructMemberIterator rsmi(unionVal->value, currType);
            translateUnionMembers(result, type.getCanonicalType(), rsmi);
        }
        return result;
    }

    auto& cvi = cv.integer();
    if (valueType.isPackedUnion()) {
        if (!checkPackedUnionTag(valueType, cvi, field.fieldIndex, context, expr.sourceRange,
                                 member.name)) {
            return nullptr;
        }

        // Make sure sign and four-statedness are correct.
        ConstantValue slice = cvi.slice(int32_t(type.getBitWidth() - 1), 0);
        return slice.convertToInt(type.getBitWidth(), type.isSigned(), type.isFourState());
    }

    // Make sure sign and four-statedness are correct.
    int32_t io = (int32_t)field.bitOffset;
    int32_t width = (int32_t)type.getBitWidth();
    ConstantValue slice = cvi.slice(width + io - 1, io);
    return slice.convertToInt(type.getBitWidth(), type.isSigned(), type.isFourState());
}

ConstantValue MemberAccessExpression::evalImpl(EvalContext& context) const {
    return evalSelect<selectMember>(*this, context);
}

LValue MemberAccessExpression::evalLValueImpl(EvalContext& context) const {
    LValue lval = value().evalLValue(context);
    if (!lval)
        return nullptr;

    auto& field = member.as<FieldSymbol>();
    auto& valueType = value().type->getCanonicalType();
    if (valueType.isUnpackedStruct()) {
        lval.addIndex((int32_t)field.fieldIndex, nullptr);
    }
    else if (valueType.isUnpackedUnion()) {
        if (valueType.isTaggedUnion()) {
            auto target = lval.resolve();
            SLANG_ASSERT(target);

            if (target->unionVal()->activeMember != field.fieldIndex) {
                context.addDiag(diag::ConstEvalTaggedUnion, sourceRange) << member.name;
                return nullptr;
            }
        }
        lval.addIndex((int32_t)field.fieldIndex, type->getDefaultValue());
    }
    else if (valueType.isPackedUnion()) {
        auto cv = lval.load();
        if (!checkPackedUnionTag(valueType, cv.integer(), field.fieldIndex, context, sourceRange,
                                 member.name)) {
            return nullptr;
        }

        int32_t width = (int32_t)type->getBitWidth();
        lval.addBitSlice({width - 1, 0});
    }
    else {
        int32_t io = (int32_t)field.bitOffset;
        int32_t width = (int32_t)type->getBitWidth();
        lval.addBitSlice({width + io - 1, io});
    }

    return lval;
}

static bool isWithinCovergroup(const Symbol& field, const Scope& usageScope) {
    // Coverage options with inline enums are bound in a temporary unnamed block.
    const Scope* usage = &usageScope;
    while (usage->asSymbol().kind == SymbolKind::StatementBlock && usage->asSymbol().name.empty())
        usage = usage->asSymbol().getParentScope();

    const Scope* scope = field.getParentScope();
    while (scope) {
        switch (scope->asSymbol().kind) {
            case SymbolKind::CovergroupType:
            case SymbolKind::CovergroupBody:
            case SymbolKind::Coverpoint:
            case SymbolKind::CoverCross:
                return scope == usage;
            default:
                scope = scope->asSymbol().getParentScope();
                break;
        }
    }
    return false;
}

// Checks whether the symbol is the option or type_option struct of a
// covergroup, coverpoint, or cross.
static bool isCoverOptionStruct(const Symbol& symbol) {
    if (symbol.kind != SymbolKind::ClassProperty)
        return false;

    switch (symbol.getParentScope()->asSymbol().kind) {
        case SymbolKind::CovergroupBody:
        case SymbolKind::Coverpoint:
        case SymbolKind::CoverCross:
            return true;
        default:
            return false;
    }
}

// Checks whether the given option struct has any options that can
// only be set in the definition.
static bool hasImmutableCoverOption(const Symbol& optionStruct) {
    auto& type = optionStruct.as<ValueSymbol>().getType().getCanonicalType();
    for (auto& field : type.as<Scope>().membersOfType<FieldSymbol>()) {
        if (field.flags.has(VariableFlags::ImmutableCoverageOption))
            return true;
    }
    return false;
}

bool MemberAccessExpression::requireLValueImpl(const ASTContext& context, SourceLocation location,
                                               bitmask<AssignFlags> flags) const {
    // If this is a selection of a class or covergroup member, assignability depends only
    // on the selected member and not on the handle itself. Otherwise, the opposite is true.
    auto& valueType = value().type->getCanonicalType();
    if (valueType.isObjectHandleType() || valueType.isVoid()) {
        if (member.isValue()) {
            // The option and type_option structs of a covergroup can't be replaced as
            // a whole outside its definition, since that would change the options
            // that can only be set there [19.7].
            if (isCoverOptionStruct(member) && hasImmutableCoverOption(member) &&
                !isWithinCovergroup(member, *context.scope)) {
                context.addDiag(diag::CoverOptionStructImmutable, location) << member.name;
                return false;
            }

            return ValueExpressionBase::checkLValue(context, member.as<ValueSymbol>(), flags,
                                                    location, sourceRange, !value().isThisHandle());
        }

        if (!location)
            location = sourceRange.start();

        auto& diag = context.addDiag(diag::ExpressionNotAssignable, location);
        diag.addNote(diag::NoteDeclarationHere, member.location);
        diag << sourceRange;
        return false;
    }

    if (VariableSymbol::isKind(member.kind) &&
        member.as<VariableSymbol>().flags.has(VariableFlags::ImmutableCoverageOption) &&
        !isWithinCovergroup(member, *context.scope)) {
        context.addDiag(diag::CoverOptionImmutable, location) << member.name;
        return false;
    }

    if (auto sym = value().getSymbolReference()) {
        if (sym->kind == SymbolKind::Net) {
            auto& net = sym->as<NetSymbol>();
            if (net.netType.netKind == NetType::UserDefined)
                context.addDiag(diag::UserDefPartialDriver, sourceRange) << net.name;
        }
        else if (isCoverOptionStruct(*sym) && value().kind == ExpressionKind::MemberAccess) {
            // Only this field of the option struct is being modified, and it was
            // checked above, so skip the check for replacing the whole struct.
            auto& access = value().as<MemberAccessExpression>();
            return ValueExpressionBase::checkLValue(context, sym->as<ValueSymbol>(), flags,
                                                    location, access.sourceRange,
                                                    !access.value().isThisHandle());
        }
    }

    return value().requireLValue(context, location, flags);
}

bool MemberAccessExpression::isEquivalentImpl(const MemberAccessExpression& rhs) const {
    return value().isEquivalentTo(rhs.value()) && &member == &rhs.member;
}

void MemberAccessExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("member", member);
    serializer.write("value", value());
}

} // namespace slang::ast
