//------------------------------------------------------------------------------
// ExpressionBindings.cpp
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "PyVisitors.h"
#include "pyslang.h"

#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/SystemSubroutine.h"
#include "slang/syntax/AllSyntax.h"

void registerExpressions(nb::module_& m) {
    EXPOSE_ENUM(m, ExpressionKind);
    EXPOSE_ENUM(m, UnaryOperator);
    EXPOSE_ENUM(m, BinaryOperator);
    EXPOSE_ENUM(m, RangeSelectionKind);
    EXPOSE_ENUM(m, ConversionKind);

    nb::class_<Expression>(m, "Expression")
        .def_ro("kind", &Expression::kind)
        .def_ro("type", &Expression::type, byrefint)
        .def_ro("syntax", &Expression::syntax, byrefint)
        .def_ro("sourceRange", &Expression::sourceRange)
        .def_prop_ro("constant", &Expression::getConstant)
        .def_prop_ro("bad", &Expression::bad)
        .def_prop_ro("isImplicitString", &Expression::isImplicitString)
        .def_prop_ro("isUnsizedInteger", &Expression::isUnsizedInteger)
        .def_prop_ro("effectiveWidth", &Expression::getEffectiveWidth)
        .def_prop_ro("hasHierarchicalReference", &Expression::hasHierarchicalReference)
        .def("eval", &Expression::eval, "context"_a)
        .def("evalLValue", &Expression::evalLValue, "context"_a)
        .def("isImplicitlyAssignableTo", &Expression::isImplicitlyAssignableTo, "compilation"_a,
             "type"_a)
        .def("getSymbolReference", &Expression::getSymbolReference, byrefint,
             "allowPacked"_a = true)
        .def_prop_ro("isThisHandle", &Expression::isThisHandle)
        .def("getThisMemberReference", &Expression::getThisMemberReference, byrefint)
        .def("isEquivalentTo", &Expression::isEquivalentTo, "other"_a)
        .def("visit", &pyASTVisit<Expression>, "f"_a = nb::none(), "lookup_table"_a = nb::none(),
             PyASTVisitor::doc)
        .def("__repr__", [](const Expression& self) {
            return fmt::format("Expression(ExpressionKind.{})", toString(self.kind));
        });

    nb::class_<InvalidExpression, Expression>(m, "InvalidExpression");

    nb::class_<AssignmentExpression, Expression>(m, "AssignmentExpression")
        .def_ro("op", &AssignmentExpression::op)
        .def_ro("timingControl", &AssignmentExpression::timingControl)
        .def_prop_ro("isCompound", &AssignmentExpression::isCompound)
        .def_prop_ro("isNonBlocking", &AssignmentExpression::isNonBlocking)
        .def_prop_ro("isLValueArg", &AssignmentExpression::isLValueArg)
        .def_prop_ro("left", nb::overload_cast<>(&AssignmentExpression::left), byrefint)
        .def_prop_ro("right", nb::overload_cast<>(&AssignmentExpression::right), byrefint);

    nb::class_<ConversionExpression, Expression>(m, "ConversionExpression")
        .def_ro("conversionKind", &ConversionExpression::conversionKind)
        .def_ro("isConstCast", &ConversionExpression::isConstCast)
        .def_prop_ro("isImplicit", &ConversionExpression::isImplicit)
        .def_prop_ro("operand", nb::overload_cast<>(&ConversionExpression::operand), byrefint);

    nb::class_<NewArrayExpression, Expression>(m, "NewArrayExpression")
        .def_prop_ro("sizeExpr", &NewArrayExpression::sizeExpr, byrefint)
        .def_prop_ro("initExpr", &NewArrayExpression::initExpr, byrefint);

    nb::class_<NewClassExpression, Expression>(m, "NewClassExpression")
        .def_ro("isSuperClass", &NewClassExpression::isSuperClass)
        .def_prop_ro("constructorCall", &NewClassExpression::constructorCall, byrefint);

    nb::class_<NewCovergroupExpression, Expression>(m, "NewCovergroupExpression")
        .def_ro("arguments", &NewCovergroupExpression::arguments);

    nb::class_<AssignmentPatternExpressionBase, Expression>(m, "AssignmentPatternExpressionBase")
        .def_prop_ro("elements", &AssignmentPatternExpressionBase::elements);

    nb::class_<SimpleAssignmentPatternExpression, AssignmentPatternExpressionBase>(
        m, "SimpleAssignmentPatternExpression");

    nb::class_<StructuredAssignmentPatternExpression, AssignmentPatternExpressionBase> sape(
        m, "StructuredAssignmentPatternExpression");
    sape.def_ro("memberSetters", &StructuredAssignmentPatternExpression::memberSetters)
        .def_ro("typeSetters", &StructuredAssignmentPatternExpression::typeSetters)
        .def_ro("indexSetters", &StructuredAssignmentPatternExpression::indexSetters)
        .def_ro("defaultSetter", &StructuredAssignmentPatternExpression::defaultSetter);

    nb::class_<StructuredAssignmentPatternExpression::MemberSetter>(sape, "MemberSetter")
        .def_ro("member", &StructuredAssignmentPatternExpression::MemberSetter::member)
        .def_ro("expr", &StructuredAssignmentPatternExpression::MemberSetter::expr);

    nb::class_<StructuredAssignmentPatternExpression::TypeSetter>(sape, "TypeSetter")
        .def_ro("type", &StructuredAssignmentPatternExpression::TypeSetter::type)
        .def_ro("expr", &StructuredAssignmentPatternExpression::TypeSetter::expr);

    nb::class_<StructuredAssignmentPatternExpression::IndexSetter>(sape, "IndexSetter")
        .def_ro("index", &StructuredAssignmentPatternExpression::IndexSetter::index)
        .def_ro("expr", &StructuredAssignmentPatternExpression::IndexSetter::expr);

    nb::class_<ReplicatedAssignmentPatternExpression, AssignmentPatternExpressionBase>(
        m, "ReplicatedAssignmentPatternExpression")
        .def_prop_ro("count", &ReplicatedAssignmentPatternExpression::count);

    nb::class_<HierarchicalReference>(m, "HierarchicalReference")
        .def_ro("target", &HierarchicalReference::target, byrefint)
        .def_ro("expr", &HierarchicalReference::expr, byrefint)
        .def_ro("upwardCount", &HierarchicalReference::upwardCount)
        .def_prop_ro("isViaIfacePort", &HierarchicalReference::isViaIfacePort)
        .def_prop_ro("isUpward", &HierarchicalReference::isUpward);

    nb::class_<CallExpression, Expression> callExpr(m, "CallExpression");
    callExpr.def_ro("subroutine", &CallExpression::subroutine, byrefint)
        .def_prop_ro("thisClass", &CallExpression::thisClass, byrefint)
        .def_ro("classQualifier", &CallExpression::classQualifier, byrefint)
        .def_ro("hierRef", &CallExpression::hierRef, byrefint)
        .def_prop_ro("arguments", nb::overload_cast<>(&CallExpression::arguments), byrefint)
        .def_prop_ro("isSystemCall", &CallExpression::isSystemCall)
        .def_prop_ro("subroutineName", &CallExpression::getSubroutineName)
        .def_prop_ro("subroutineKind", &CallExpression::getSubroutineKind)
        .def_prop_ro("lookupLocation", &CallExpression::getLookupLocation);

    nb::class_<CallExpression::IteratorCallInfo>(callExpr, "IteratorCallInfo")
        .def_ro("iterExpr", &CallExpression::IteratorCallInfo::iterExpr, byrefint)
        .def_ro("iterVar", &CallExpression::IteratorCallInfo::iterVar, byrefint);

    nb::class_<CallExpression::RandomizeCallInfo>(callExpr, "RandomizeCallInfo")
        .def_ro("inlineConstraints", &CallExpression::RandomizeCallInfo::inlineConstraints)
        .def_ro("constraintRestrictions",
                &CallExpression::RandomizeCallInfo::constraintRestrictions)
        .def_ro("thisVar", &CallExpression::RandomizeCallInfo::thisVar, byrefint);

    nb::class_<CallExpression::SystemCallInfo>(callExpr, "SystemCallInfo")
        .def_ro("subroutine", &CallExpression::SystemCallInfo::subroutine, byrefint)
        .def_ro("scope", &CallExpression::SystemCallInfo::scope, byrefint)
        .def_ro("extraInfo", &CallExpression::SystemCallInfo::extraInfo);

    nb::class_<IntegerLiteral, Expression>(m, "IntegerLiteral")
        .def_ro("isDeclaredUnsized", &IntegerLiteral::isDeclaredUnsized)
        .def_prop_ro("value", &IntegerLiteral::getValue);

    nb::class_<RealLiteral, Expression>(m, "RealLiteral")
        .def_prop_ro("value", &RealLiteral::getValue);

    nb::class_<TimeLiteral, Expression>(m, "TimeLiteral")
        .def_prop_ro("value", &TimeLiteral::getValue)
        .def_prop_ro("scale", &TimeLiteral::getScale);

    nb::class_<UnbasedUnsizedIntegerLiteral, Expression>(m, "UnbasedUnsizedIntegerLiteral")
        .def_prop_ro("literalValue", &UnbasedUnsizedIntegerLiteral::getLiteralValue)
        .def_prop_ro("value", &UnbasedUnsizedIntegerLiteral::getValue);

    nb::class_<NullLiteral, Expression>(m, "NullLiteral");
    nb::class_<UnboundedLiteral, Expression>(m, "UnboundedLiteral");

    nb::class_<StringLiteral, Expression>(m, "StringLiteral")
        .def_prop_ro("rawValue", &StringLiteral::getRawValue)
        .def_prop_ro("intValue", &StringLiteral::getIntValue)
        .def_prop_ro("value", &StringLiteral::getValue);

    nb::class_<ValueExpressionBase, Expression>(m, "ValueExpressionBase")
        .def_prop_ro(
            "symbol", [](const ValueExpressionBase& self) { return &self.symbol; }, byrefint);

    nb::class_<NamedValueExpression, ValueExpressionBase>(m, "NamedValueExpression");
    nb::class_<HierarchicalValueExpression, ValueExpressionBase>(m, "HierarchicalValueExpression");
    nb::class_<DataTypeExpression, Expression>(m, "DataTypeExpression");
    nb::class_<LValueReferenceExpression, Expression>(m, "LValueReferenceExpression");
    nb::class_<EmptyArgumentExpression, Expression>(m, "EmptyArgumentExpression");

    nb::class_<TypeReferenceExpression, Expression>(m, "TypeReferenceExpression")
        .def_prop_ro(
            "targetType", [](const TypeReferenceExpression& self) { return &self.targetType; },
            byrefint);

    nb::class_<ArbitrarySymbolExpression, Expression>(m, "ArbitrarySymbolExpression")
        .def_ro("symbol", &ArbitrarySymbolExpression::symbol, byrefint);

    nb::class_<ClockingEventExpression, Expression>(m, "ClockingEventExpression")
        .def_prop_ro(
            "timingControl",
            [](const ClockingEventExpression& self) { return &self.timingControl; }, byrefint);

    nb::class_<AssertionInstanceExpression, Expression>(m, "AssertionInstanceExpression")
        .def_prop_ro(
            "symbol", [](const AssertionInstanceExpression& self) { return &self.symbol; },
            byrefint)
        .def_prop_ro(
            "body", [](const AssertionInstanceExpression& self) { return &self.body; }, byrefint)
        .def_ro("arguments", &AssertionInstanceExpression::arguments)
        .def_ro("localVars", &AssertionInstanceExpression::localVars)
        .def_ro("isRecursiveProperty", &AssertionInstanceExpression::isRecursiveProperty);

    nb::class_<MinTypMaxExpression, Expression>(m, "MinTypMaxExpression")
        .def_prop_ro("min", nb::overload_cast<>(&MinTypMaxExpression::min), byrefint)
        .def_prop_ro("typ", nb::overload_cast<>(&MinTypMaxExpression::typ), byrefint)
        .def_prop_ro("max", nb::overload_cast<>(&MinTypMaxExpression::max), byrefint)
        .def_prop_ro("selected", nb::overload_cast<>(&MinTypMaxExpression::selected), byrefint);

    nb::class_<CopyClassExpression, Expression>(m, "CopyClassExpression")
        .def_prop_ro("sourceExpr", &CopyClassExpression::sourceExpr, byrefint);

    nb::class_<DistExpression, Expression> distExpr(m, "DistExpression");
    distExpr.def_prop_ro("left", &DistExpression::left, byrefint)
        .def_prop_ro("items", &DistExpression::items)
        .def_prop_ro("defaultWeight", &DistExpression::defaultWeight, byrefint);

    nb::class_<DistExpression::DistWeight> distWeight(distExpr, "DistWeight");
    distWeight.def_ro("kind", &DistExpression::DistWeight::kind)
        .def_prop_ro(
            "expr", [](const DistExpression::DistWeight& self) { return self.expr; }, byrefint);

    nb::enum_<DistExpression::DistWeight::Kind>(distWeight, "Kind")
        .value("PerValue", DistExpression::DistWeight::PerValue)
        .value("PerRange", DistExpression::DistWeight::PerRange)
        .export_values();

    nb::class_<DistExpression::DistItem>(distExpr, "DistItem")
        .def_ro("weight", &DistExpression::DistItem::weight)
        .def_prop_ro(
            "value", [](const DistExpression::DistItem& self) { return &self.value; }, byrefint);

    nb::class_<TaggedUnionExpression, Expression>(m, "TaggedUnionExpression")
        .def_prop_ro(
            "member", [](const TaggedUnionExpression& self) { return &self.member; }, byrefint)
        .def_ro("valueExpr", &TaggedUnionExpression::valueExpr, byrefint);

    nb::class_<UnaryExpression, Expression>(m, "UnaryExpression")
        .def_prop_ro("operand", nb::overload_cast<>(&UnaryExpression::operand), byrefint)
        .def_ro("op", &UnaryExpression::op);

    nb::class_<BinaryExpression, Expression>(m, "BinaryExpression")
        .def_prop_ro("left", nb::overload_cast<>(&BinaryExpression::left), byrefint)
        .def_prop_ro("right", nb::overload_cast<>(&BinaryExpression::right), byrefint)
        .def_ro("op", &BinaryExpression::op);

    nb::class_<ConditionalExpression, Expression> condExpr(m, "ConditionalExpression");
    condExpr.def_prop_ro("left", nb::overload_cast<>(&ConditionalExpression::left), byrefint)
        .def_prop_ro("right", nb::overload_cast<>(&ConditionalExpression::right), byrefint)
        .def_ro("conditions", &ConditionalExpression::conditions);

    nb::class_<ConditionalExpression::Condition>(condExpr, "Condition")
        .def_ro("expr", &ConditionalExpression::Condition::expr, byrefint)
        .def_ro("pattern", &ConditionalExpression::Condition::pattern, byrefint);

    nb::class_<InsideExpression, Expression>(m, "InsideExpression")
        .def_prop_ro("left", &InsideExpression::left, byrefint)
        .def_prop_ro("rangeList", &InsideExpression::rangeList);

    nb::class_<ConcatenationExpression, Expression>(m, "ConcatenationExpression")
        .def_prop_ro("operands", nb::overload_cast<>(&ConcatenationExpression::operands), byrefint);

    nb::class_<ReplicationExpression, Expression>(m, "ReplicationExpression")
        .def_prop_ro("count", &ReplicationExpression::count, byrefint)
        .def_prop_ro("concat", nb::overload_cast<>(&ReplicationExpression::concat), byrefint);

    nb::class_<StreamingConcatenationExpression, Expression> streamConcatExpr(
        m, "StreamingConcatenationExpression");
    streamConcatExpr.def_prop_ro("sliceSize", &StreamingConcatenationExpression::getSliceSize)
        .def_prop_ro("isFixedSize", &StreamingConcatenationExpression::isFixedSize)
        .def_prop_ro("bitstreamWidth", &StreamingConcatenationExpression::getBitstreamWidth)
        .def_prop_ro("streams", &StreamingConcatenationExpression::streams);

    nb::class_<StreamingConcatenationExpression::StreamExpression>(streamConcatExpr,
                                                                   "StreamExpression")
        .def_ro("operand", &StreamingConcatenationExpression::StreamExpression::operand, byrefint)
        .def_ro("withExpr", &StreamingConcatenationExpression::StreamExpression::withExpr, byrefint)
        .def_ro("constantWithWidth",
                &StreamingConcatenationExpression::StreamExpression::constantWithWidth);

    nb::class_<ValueRangeExpression, Expression>(m, "ValueRangeExpression")
        .def_prop_ro("left", nb::overload_cast<>(&ValueRangeExpression::left), byrefint)
        .def_prop_ro("right", nb::overload_cast<>(&ValueRangeExpression::right), byrefint);

    nb::class_<ElementSelectExpression, Expression>(m, "ElementSelectExpression")
        .def_prop_ro("value", nb::overload_cast<>(&ElementSelectExpression::value), byrefint)
        .def_prop_ro("selector", &ElementSelectExpression::selector, byrefint);

    nb::class_<RangeSelectExpression, Expression>(m, "RangeSelectExpression")
        .def_prop_ro("selectionKind", &RangeSelectExpression::getSelectionKind)
        .def_prop_ro("value", nb::overload_cast<>(&RangeSelectExpression::value), byrefint)
        .def_prop_ro("left", &RangeSelectExpression::left, byrefint)
        .def_prop_ro("right", &RangeSelectExpression::right, byrefint);

    nb::class_<MemberAccessExpression, Expression>(m, "MemberAccessExpression")
        .def_prop_ro("value", nb::overload_cast<>(&MemberAccessExpression::value), byrefint)
        .def_prop_ro(
            "member", [](const MemberAccessExpression& self) { return &self.member; }, byrefint);
}
