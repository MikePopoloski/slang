//------------------------------------------------------------------------------
// TimingControl.cpp
// Timing control creation and analysis
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/TimingControl.h"

#include "slang/ast/ASTSerializer.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/Expression.h"
#include "slang/ast/Lookup.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/Type.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/StatementsDiags.h"
#include "slang/syntax/AllSyntax.h"

namespace {

using namespace slang::ast;

struct EquivalentToVisitor {
    template<typename T>
    bool visit(const T& lhs, const TimingControl& rhs) {
        if (lhs.kind != rhs.kind)
            return false;

        return lhs.isEquivalentImpl(rhs.as<T>());
    }
};

} // namespace

namespace slang::ast {

using namespace parsing;
using namespace syntax;

TimingControl& TimingControl::bind(const TimingControlSyntax& syntax, const ASTContext& context) {
    auto& comp = context.getCompilation();
    if ((context.flags.has(ASTFlags::Function | ASTFlags::Final) || context.inAlwaysCombLatch()) &&
        !context.flags.has(ASTFlags::NonBlockingTimingControl)) {
        context.addDiag(diag::TimingInFuncNotAllowed, syntax.sourceRange());
        return badCtrl(comp, nullptr);
    }

    ASTContext ctx(context);
    ctx.flags |= ASTFlags::AssignmentDisallowed;

    // Automatic variables are only disallowed in the event controls of
    // nonblocking assignments [13.3.2]. A delay value is evaluated when the
    // statement executes, so it can refer to them.
    if (syntax.kind == SyntaxKind::DelayControl || syntax.kind == SyntaxKind::CycleDelay)
        ctx.flags &= ~ASTFlags::NonBlockingTimingControl;

    TimingControl* result;
    switch (syntax.kind) {
        case SyntaxKind::DelayControl:
            result = &DelayControl::fromSyntax(comp, syntax.as<DelaySyntax>(), ctx);
            break;
        case SyntaxKind::Delay3:
            result = &Delay3Control::fromSyntax(comp, syntax.as<Delay3Syntax>(), ctx);
            break;
        case SyntaxKind::EventControl:
            result = &SignalEventControl::fromSyntax(comp, syntax.as<EventControlSyntax>(), ctx);
            break;
        case SyntaxKind::EventControlWithExpression:
            result = &EventListControl::fromSyntax(
                comp, *syntax.as<EventControlWithExpressionSyntax>().expr, ctx);
            break;
        case SyntaxKind::ImplicitEventControl:
            result = &ImplicitEventControl::fromSyntax(comp,
                                                       syntax.as<ImplicitEventControlSyntax>(),
                                                       ctx);
            break;
        case SyntaxKind::RepeatedEventControl:
            result = &RepeatedEventControl::fromSyntax(comp,
                                                       syntax.as<RepeatedEventControlSyntax>(),
                                                       ctx);
            break;
        case SyntaxKind::OneStepDelay:
            result = comp.emplace<OneStepDelayControl>(syntax.sourceRange());
            break;
        case SyntaxKind::CycleDelay:
            result = &CycleDelayControl::fromSyntax(comp, syntax.as<DelaySyntax>(), ctx);
            break;
        default:
            SLANG_UNREACHABLE;
    }

    result->syntax = &syntax;
    return *result;
}

// This function is called when creating event expression arguments for a sequence or
// property instantiation. We don't know enough information at parse time to parse this
// into an actual EventExpressionSyntax, so instead we end up with a PropertyExprSyntax
// that we need to try to fit into an event expression (or report an error if we cannot).
TimingControl& TimingControl::bind(const PropertyExprSyntax& syntax, const ASTContext& context) {
    auto& comp = context.getCompilation();
    if (context.flags.has(ASTFlags::Function | ASTFlags::Final) || context.inAlwaysCombLatch()) {
        context.addDiag(diag::TimingInFuncNotAllowed, syntax.sourceRange());
        return badCtrl(comp, nullptr);
    }

    ASTContext ctx(context);
    ctx.flags |= ASTFlags::AssignmentDisallowed;

    TimingControl* result;
    switch (syntax.kind) {
        case SyntaxKind::SimplePropertyExpr:
            return bind(*syntax.as<SimplePropertyExprSyntax>().expr, ctx);
        case SyntaxKind::ParenthesizedPropertyExpr:
            result = &EventListControl::fromSyntax(comp,
                                                   syntax.as<ParenthesizedPropertyExprSyntax>(),
                                                   ctx);
            break;
        case SyntaxKind::OrPropertyExpr:
            result = &EventListControl::fromSyntax(comp, syntax.as<BinaryPropertyExprSyntax>(),
                                                   ctx);
            break;
        case SyntaxKind::IffPropertyExpr:
            result = &SignalEventControl::fromSyntax(comp, syntax.as<BinaryPropertyExprSyntax>(),
                                                     ctx);
            break;
        default:
            ctx.addDiag(diag::InvalidSyntaxInEventExpr, syntax.sourceRange());
            return badCtrl(comp, nullptr);
    }

    result->syntax = &syntax;
    return *result;
}

TimingControl& TimingControl::bind(const SequenceExprSyntax& syntax, const ASTContext& context) {
    ASTContext ctx(context);
    ctx.flags |= ASTFlags::AssignmentDisallowed;

    auto& comp = ctx.getCompilation();
    TimingControl* result;
    switch (syntax.kind) {
        case SyntaxKind::SimpleSequenceExpr:
            result = &SignalEventControl::fromSyntax(comp, syntax.as<SimpleSequenceExprSyntax>(),
                                                     ctx);
            break;
        case SyntaxKind::ParenthesizedSequenceExpr:
            result = &EventListControl::fromSyntax(comp,
                                                   syntax.as<ParenthesizedSequenceExprSyntax>(),
                                                   ctx);
            break;
        case SyntaxKind::OrSequenceExpr:
            result = &EventListControl::fromSyntax(comp, syntax.as<BinarySequenceExprSyntax>(),
                                                   ctx);
            break;
        case SyntaxKind::SignalEventExpression:
            result = &SignalEventControl::fromSyntax(comp, syntax.as<SignalEventExpressionSyntax>(),
                                                     ctx);
            break;
        default:
            ctx.addDiag(diag::InvalidSyntaxInEventExpr, syntax.sourceRange());
            return badCtrl(comp, nullptr);
    }

    result->syntax = &syntax;
    return *result;
}

bool TimingControl::isEquivalentTo(const TimingControl& other) const {
    EquivalentToVisitor visitor;
    return visit(visitor, other);
}

TimingControl& TimingControl::badCtrl(Compilation& compilation, const TimingControl* ctrl) {
    return *compilation.emplace<InvalidTimingControl>(ctrl);
}

void InvalidTimingControl::serializeTo(ASTSerializer& serializer) const {
    if (child)
        serializer.write("child", *child);
}

TimingControl& DelayControl::fromSyntax(Compilation& compilation, const DelaySyntax& syntax,
                                        const ASTContext& context) {
    auto& expr = Expression::bind(*syntax.delayValue, context);
    auto result = compilation.emplace<DelayControl>(expr, syntax.sourceRange());
    if (expr.bad())
        return badCtrl(compilation, result);

    if (!expr.type->isNumeric()) {
        context.addDiag(diag::DelayNotNumeric, expr.sourceRange) << *expr.type;
        return badCtrl(compilation, result);
    }

    return *result;
}

TimingControl& DelayControl::fromParams(Compilation& compilation,
                                        const ParameterValueAssignmentSyntax& exprs,
                                        const ASTContext& context) {
    auto& items = exprs.parameters;
    if (items.size() != 1 || items[0]->kind != SyntaxKind::OrderedParamAssignment) {
        context.addDiag(diag::ExpectedNetDelay, exprs.sourceRange());
        return badCtrl(compilation, nullptr);
    }

    auto& expr = Expression::bind(*items[0]->as<OrderedParamAssignmentSyntax>().expr, context);
    auto result = compilation.emplace<DelayControl>(expr, expr.sourceRange);
    if (expr.bad())
        return badCtrl(compilation, result);

    if (!expr.type->isNumeric()) {
        context.addDiag(diag::DelayNotNumeric, expr.sourceRange) << *expr.type;
        return badCtrl(compilation, result);
    }

    return *result;
}

bool DelayControl::isEquivalentImpl(const DelayControl& rhs) const {
    return expr.isEquivalentTo(rhs.expr);
}

void DelayControl::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
}

TimingControl& Delay3Control::fromSyntax(Compilation& compilation, const Delay3Syntax& syntax,
                                         const ASTContext& context) {
    auto& expr1 = Expression::bind(*syntax.delay1, context);

    const Expression* expr2 = nullptr;
    if (syntax.delay2)
        expr2 = &Expression::bind(*syntax.delay2, context);

    const Expression* expr3 = nullptr;
    if (syntax.delay3)
        expr3 = &Expression::bind(*syntax.delay3, context);

    auto result = compilation.emplace<Delay3Control>(expr1, expr2, expr3, syntax.sourceRange());
    if (expr1.bad() || (expr2 && expr2->bad()) || (expr3 && expr3->bad()))
        return badCtrl(compilation, result);

    auto checkType = [&](const Expression& expr) {
        if (!expr.type->isNumeric()) {
            context.addDiag(diag::DelayNotNumeric, expr.sourceRange) << *expr.type;
            return false;
        }
        return true;
    };

    if (!checkType(expr1) || (expr2 && !checkType(*expr2)) || (expr3 && !checkType(*expr3)))
        return badCtrl(compilation, result);

    return *result;
}

TimingControl& Delay3Control::fromParams(Compilation& compilation,
                                         const ParameterValueAssignmentSyntax& exprs,
                                         const ASTContext& context) {
    auto& items = exprs.parameters;
    if (items.size() < 1 || items.size() > 3) {
        context.addDiag(diag::ExpectedNetDelay, exprs.sourceRange());
        return badCtrl(compilation, nullptr);
    }

    const Expression* delays[3] = {nullptr};
    for (size_t i = 0; i < items.size(); i++) {
        if (items[i]->kind != SyntaxKind::OrderedParamAssignment) {
            context.addDiag(diag::ExpectedNetDelay, items[i]->sourceRange());
            return badCtrl(compilation, nullptr);
        }

        delays[i] = &Expression::bind(*items[i]->as<OrderedParamAssignmentSyntax>().expr, context);
        if (delays[i]->bad())
            return badCtrl(compilation, nullptr);

        if (!delays[i]->type->isNumeric()) {
            context.addDiag(diag::DelayNotNumeric, delays[i]->sourceRange) << *delays[i]->type;
            return badCtrl(compilation, nullptr);
        }
    }

    SLANG_ASSERT(delays[0]);
    return *compilation.emplace<Delay3Control>(*delays[0], delays[1], delays[2],
                                               items.sourceRange());
}

bool Delay3Control::isEquivalentImpl(const Delay3Control& rhs) const {
    return expr1.isEquivalentTo(rhs.expr1) && bool(expr2) == bool(rhs.expr2) &&
           (!expr2 || expr2->isEquivalentTo(*rhs.expr2)) && bool(expr3) == bool(rhs.expr3) &&
           (!expr3 || expr3->isEquivalentTo(*rhs.expr3));
}

void Delay3Control::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr1", expr1);
    if (expr2)
        serializer.write("expr2", *expr2);
    if (expr3)
        serializer.write("expr3", *expr3);
}

TimingControl& SignalEventControl::fromSyntax(Compilation& compilation,
                                              const SignalEventExpressionSyntax& syntax,
                                              const ASTContext& context) {
    auto edge = SemanticFacts::getEdgeKind(syntax.edge.kind);
    auto& expr = Expression::bind(*syntax.expr, context,
                                  ASTFlags::EventExpression | ASTFlags::AllowClockingBlock);

    const Expression* iffCond = nullptr;
    if (syntax.iffClause)
        iffCond = &Expression::bind(*syntax.iffClause->expr, context, ASTFlags::EventExpression);

    return fromExpr(compilation, edge, expr, iffCond, context, syntax.sourceRange());
}

TimingControl& SignalEventControl::fromSyntax(Compilation& compilation,
                                              const EventControlSyntax& syntax,
                                              const ASTContext& context) {
    auto& expr = Expression::bind(*syntax.eventName, context,
                                  ASTFlags::EventExpression | ASTFlags::AllowClockingBlock);
    return fromExpr(compilation, EdgeKind::None, expr, nullptr, context, syntax.sourceRange());
}

TimingControl& SignalEventControl::fromSyntax(Compilation& compilation,
                                              const BinaryPropertyExprSyntax& syntax,
                                              const ASTContext& context) {
    // We can hit this case for 'iff' binary property expressions that are actually
    // just a signal event with an 'iff' clause.
    SLANG_ASSERT(syntax.kind == SyntaxKind::IffPropertyExpr);

    auto left = context.requireSimpleExpr(*syntax.left, diag::InvalidSyntaxInEventExpr);
    auto right = context.requireSimpleExpr(*syntax.right, diag::InvalidSyntaxInEventExpr);
    if (!left || !right)
        return badCtrl(compilation, nullptr);

    auto& expr = Expression::bind(*left, context,
                                  ASTFlags::EventExpression | ASTFlags::AllowClockingBlock);

    auto& iffCond = Expression::bind(*right, context, ASTFlags::EventExpression);

    return fromExpr(compilation, EdgeKind::None, expr, &iffCond, context, syntax.sourceRange());
}

TimingControl& SignalEventControl::fromSyntax(Compilation& compilation,
                                              const SimpleSequenceExprSyntax& syntax,
                                              const ASTContext& context) {
    if (syntax.repetition) {
        context.addDiag(diag::InvalidSyntaxInEventExpr, syntax.sourceRange());
        return badCtrl(compilation, nullptr);
    }

    auto& expr = Expression::bind(*syntax.expr, context,
                                  ASTFlags::EventExpression | ASTFlags::AllowClockingBlock);

    return fromExpr(compilation, EdgeKind::None, expr, nullptr, context, syntax.sourceRange());
}

namespace {

// Arguments to sequences used in event expressions must be static [9.4.2.4].
struct SeqEventArgVisitor : public ASTVisitor<SeqEventArgVisitor, VisitFlags::AllGood> {
    const ASTContext& context;

    explicit SeqEventArgVisitor(const ASTContext& context) : context(context) {}

    void handle(const NamedValueExpression& expr) {
        // Pattern variables and 'with' clause iterators only live for the
        // duration of the expression, and local assertion variables belong
        // to the sequence itself.
        if (auto var = expr.symbol.as_if<VariableSymbol>();
            var && var->lifetime == VariableLifetime::Automatic &&
            var->kind != SymbolKind::PatternVar && var->kind != SymbolKind::LocalAssertionVar &&
            (var->kind != SymbolKind::Iterator || var->as<IteratorSymbol>().isLoopVariable)) {
            context.addDiag(diag::SeqEventAutoVarArg, expr.sourceRange) << var->name;
        }
        visitDefault(expr);
    }
};

} // namespace

static TimingControl& cloneClockingEvent(Compilation& comp, const TimingControl& timing) {
    if (timing.kind == TimingControlKind::SignalEvent) {
        auto& sec = timing.as<SignalEventControl>();
        return *comp.emplace<SignalEventControl>(sec.edge, sec.expr, sec.iffCondition,
                                                 sec.sourceRange);
    }
    else if (timing.kind == TimingControlKind::EventList) {
        SmallVector<TimingControl*> events;
        for (auto& event : timing.as<EventListControl>().events) {
            events.push_back(&cloneClockingEvent(comp, *event));
            if (events.back()->bad())
                return *comp.emplace<InvalidTimingControl>(&timing);
        }

        return *comp.emplace<EventListControl>(events.ccopy(comp), timing.sourceRange);
    }
    else {
        return *comp.emplace<InvalidTimingControl>(&timing);
    }
}

TimingControl& SignalEventControl::fromExpr(Compilation& compilation, EdgeKind edge,
                                            const Expression& expr, const Expression* iffCondition,
                                            const ASTContext& context, SourceRange sourceRange) {
    if (edge != EdgeKind::None && expr.kind == ExpressionKind::NullLiteral) {
        // Some tools accept 'null' as an edge event expression and treat it as
        // a constant that never triggers. This is an error by default.
        context.addDiag(diag::NonstandardNullEdge, expr.sourceRange);
        auto& zero = *compilation.emplace<IntegerLiteral>(compilation, compilation.getBitType(),
                                                          SVInt(1, 0, false), false,
                                                          expr.sourceRange);
        auto result = compilation.emplace<SignalEventControl>(edge, zero, iffCondition,
                                                              sourceRange);
        if (iffCondition && !context.requireBooleanConvertible(*iffCondition))
            return badCtrl(compilation, result);
        return *result;
    }

    auto result = compilation.emplace<SignalEventControl>(edge, expr, iffCondition, sourceRange);
    if (expr.bad())
        return badCtrl(compilation, result);

    // Note: `expr` here can be a void-typed ArbitrarySymbolExpression if it's
    // referring to a clocking block.
    auto symRef = expr.getSymbolReference();
    const bool isClocking = (symRef && symRef->kind == SymbolKind::ClockingBlock) ||
                            expr.kind == ExpressionKind::ClockingEvent;

    if (edge == EdgeKind::None) {
        // A chandle can't be used in an event expression [6.14].
        if (expr.type->isAggregate() || expr.type->isPropertyType() || expr.type->isCHandle() ||
            (expr.type->isVoid() && !isClocking)) {
            context.addDiag(diag::InvalidEventExpression, expr.sourceRange) << *expr.type;
            return badCtrl(compilation, result);
        }
    }
    else if (!expr.type->isIntegral()) {
        if (isClocking)
            context.addDiag(diag::ClockingBlockEventEdge, expr.sourceRange);
        else
            context.addDiag(diag::ExprMustBeIntegral, expr.sourceRange) << *expr.type;
        return badCtrl(compilation, result);
    }
    else if (expr.type->getBitWidth() > 1) {
        context.addDiag(diag::MultiBitEdge, expr.sourceRange) << *expr.type;
    }

    if (iffCondition) {
        if (!context.requireBooleanConvertible(*iffCondition))
            return badCtrl(compilation, result);
    }

    if (expr.kind == ExpressionKind::AssertionInstance) {
        SeqEventArgVisitor visitor(context);
        for (auto& [formal, arg] : expr.as<AssertionInstanceExpression>().arguments)
            std::visit(
                [&](auto actual) {
                    if (actual)
                        actual->visit(visitor);
                },
                arg);
    }

    // If our expression is a reference to another clocking event due to
    // a sequence or property argument expansion we need to unwrap to the
    // target timing control and use that instead.
    if (expr.kind == ExpressionKind::ClockingEvent) {
        auto& cee = expr.as<ClockingEventExpression>();
        return cloneClockingEvent(compilation, cee.timingControl);
    }

    // Warn if the expression is constant, since it'll never change to trigger off.
    if (context.tryEval(expr))
        context.addDiag(diag::EventExpressionConstant, expr.sourceRange);

    return *result;
}

bool SignalEventControl::isEquivalentImpl(const SignalEventControl& rhs) const {
    return expr.isEquivalentTo(rhs.expr) && bool(iffCondition) == bool(rhs.iffCondition) &&
           (!iffCondition || iffCondition->isEquivalentTo(*rhs.iffCondition)) && edge == rhs.edge;
}

void SignalEventControl::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
    serializer.write("edge", toString(edge));

    if (iffCondition)
        serializer.write("iff", *iffCondition);
}

static void collectEvents(const ASTContext& context, const SyntaxNode& expr,
                          SmallVectorBase<TimingControl*>& results) {
    auto addResult = [&](TimingControl& ctrl) {
        if (ctrl.kind == TimingControlKind::EventList) {
            for (auto ev : ctrl.as<EventListControl>().events)
                results.push_back(const_cast<TimingControl*>(ev));
        }
        else {
            results.push_back(&ctrl);
        }
    };

    switch (expr.kind) {
        case SyntaxKind::ParenthesizedEventExpression:
            collectEvents(context, *expr.as<ParenthesizedEventExpressionSyntax>().expr, results);
            break;
        case SyntaxKind::BinaryEventExpression: {
            auto& bin = expr.as<BinaryEventExpressionSyntax>();
            collectEvents(context, *bin.left, results);
            collectEvents(context, *bin.right, results);
            break;
        }
        case SyntaxKind::OrPropertyExpr: {
            auto& bin = expr.as<BinaryPropertyExprSyntax>();
            collectEvents(context, *bin.left, results);
            collectEvents(context, *bin.right, results);
            break;
        }
        case SyntaxKind::OrSequenceExpr: {
            auto& bin = expr.as<BinarySequenceExprSyntax>();
            collectEvents(context, *bin.left, results);
            collectEvents(context, *bin.right, results);
            break;
        }
        case SyntaxKind::SimplePropertyExpr:
        case SyntaxKind::IffPropertyExpr:
            addResult(TimingControl::bind(expr.as<PropertyExprSyntax>(), context));
            break;
        case SyntaxKind::SimpleSequenceExpr:
        case SyntaxKind::SignalEventExpression:
            addResult(TimingControl::bind(expr.as<SequenceExprSyntax>(), context));
            break;
        case SyntaxKind::ParenthesizedPropertyExpr: {
            auto& ppe = expr.as<ParenthesizedPropertyExprSyntax>();
            collectEvents(context, *ppe.expr, results);
            if (ppe.matchList) {
                for (auto item : ppe.matchList->items)
                    collectEvents(context, *item, results);
            }
            break;
        }
        case SyntaxKind::ParenthesizedSequenceExpr: {
            auto& pse = expr.as<ParenthesizedSequenceExprSyntax>();
            if (pse.repetition) {
                context.addDiag(diag::InvalidSyntaxInEventExpr, expr.sourceRange());
                addResult(*context.getCompilation().emplace<InvalidTimingControl>(nullptr));
            }
            else {
                collectEvents(context, *pse.expr, results);
                if (pse.matchList) {
                    for (auto item : pse.matchList->items)
                        collectEvents(context, *item, results);
                }
            }
            break;
        }
        default:
            // Other sequence and property operators can show up inside
            // parentheses (e.g. "(a and b)") but aren't valid event expressions.
            context.addDiag(diag::InvalidSyntaxInEventExpr, expr.sourceRange());
            addResult(*context.getCompilation().emplace<InvalidTimingControl>(nullptr));
            break;
    }
}

TimingControl& EventListControl::fromSyntax(Compilation& compilation, const SyntaxNode& syntax,
                                            const ASTContext& context) {
    SmallVector<TimingControl*> events;
    collectEvents(context, syntax, events);

    if (events.size() == 1)
        return *events[0];

    auto result = compilation.emplace<EventListControl>(events.ccopy(compilation),
                                                        syntax.sourceRange());
    for (auto ev : events) {
        if (ev->bad())
            return badCtrl(compilation, result);
    }

    return *result;
}

bool EventListControl::isEquivalentImpl(const EventListControl& rhs) const {
    return std::ranges::equal(events, rhs.events,
                              [](const TimingControl* a, const TimingControl* b) {
                                  return a->isEquivalentTo(*b);
                              });
}

void EventListControl::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("events");
    for (auto const event : events) {
        serializer.serialize(*event);
    }
    serializer.endArray();
}

TimingControl& ImplicitEventControl::fromSyntax(Compilation& compilation,
                                                const ImplicitEventControlSyntax& syntax,
                                                const ASTContext&) {
    // Nothing to do here except return the object.
    return *compilation.emplace<ImplicitEventControl>(syntax.sourceRange());
}

TimingControl& RepeatedEventControl::fromSyntax(Compilation& compilation,
                                                const RepeatedEventControlSyntax& syntax,
                                                const ASTContext& context) {
    if (!syntax.eventControl) {
        context.addDiag(diag::RepeatControlNotEvent, syntax.sourceRange());
        return badCtrl(compilation, nullptr);
    }

    auto& expr = Expression::bind(*syntax.expr, context);
    auto& event = TimingControl::bind(*syntax.eventControl, context);
    auto result = compilation.emplace<RepeatedEventControl>(expr, event, syntax.sourceRange());
    if (expr.bad())
        return badCtrl(compilation, result);

    if (!expr.type->isNumeric()) {
        context.addDiag(diag::RepeatNotNumeric, expr.sourceRange) << *expr.type;
        return badCtrl(compilation, result);
    }

    if (event.kind != TimingControlKind::SignalEvent &&
        event.kind != TimingControlKind::EventList &&
        event.kind != TimingControlKind::ImplicitEvent) {
        context.addDiag(diag::RepeatControlNotEvent, syntax.eventControl->sourceRange());
        return badCtrl(compilation, result);
    }

    return *result;
}

bool RepeatedEventControl::isEquivalentImpl(const RepeatedEventControl& rhs) const {
    return expr.isEquivalentTo(rhs.expr) && event.isEquivalentTo(rhs.event);
}

void RepeatedEventControl::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
    serializer.write("event", event);
}

TimingControl& CycleDelayControl::fromSyntax(Compilation& compilation, const DelaySyntax& syntax,
                                             const ASTContext& context) {
    auto& expr = Expression::bind(*syntax.delayValue, context);
    auto result = compilation.emplace<CycleDelayControl>(expr, syntax.sourceRange());

    if (!context.requireIntegral(expr))
        return badCtrl(compilation, result);

    // The cycle delay must evaluate to a non-negative integer [14.11]. It doesn't
    // need to be constant, but if it is we can check it here. Other tools that
    // detect this only warn, so we do the same.
    if (auto cv = context.tryEval(expr); cv.isInteger()) {
        auto& value = cv.integer();
        if (value.hasUnknown() || (value.isSigned() && value.isNegative()))
            context.addDiag(diag::InvalidCycleDelay, expr.sourceRange);
    }

    if (!context.flags.has(ASTFlags::LValue) && !context.scope->isUninstantiated() &&
        !compilation.getDefaultClocking(*context.scope)) {
        context.addDiag(diag::NoDefaultClocking, syntax.sourceRange());
    }

    return *result;
}

bool CycleDelayControl::isEquivalentImpl(const CycleDelayControl& rhs) const {
    return expr.isEquivalentTo(rhs.expr);
}

void CycleDelayControl::serializeTo(ASTSerializer& serializer) const {
    serializer.write("expr", expr);
}

// Looks up a block event target of the form `handle.method`, where the handle
// is a class variable and the method is a member of that class [19.3].
static const SubroutineSymbol* findClassMethodTarget(const NameSyntax& name,
                                                     const ASTContext& context) {
    if (name.kind != SyntaxKind::ScopedName)
        return nullptr;

    LookupResult result;
    Lookup::name(name, context, LookupFlags::ForceHierarchical, result);
    if (!result.found || result.hasError() || result.selectors.size() != 1 ||
        !result.found->isValue()) {
        return nullptr;
    }

    auto selector = std::get_if<LookupResult::MemberSelector>(&result.selectors[0]);
    if (!selector)
        return nullptr;

    auto& type = result.found->as<ValueSymbol>().getType().getCanonicalType();
    if (!type.isClass())
        return nullptr;

    auto member = type.as<ClassType>().find(selector->name);
    if (!member || member->kind != SymbolKind::Subroutine)
        return nullptr;

    return &member->as<SubroutineSymbol>();
}

TimingControl& BlockEventListControl::fromSyntax(const BlockEventExpressionSyntax& syntax,
                                                 const ASTContext& context) {
    auto& comp = context.getCompilation();
    SmallVector<Event, 4> events;

    auto addEvent = [&](const PrimaryBlockEventExpressionSyntax& evSyntax) {
        if (auto method = findClassMethodTarget(*evSyntax.name, context)) {
            auto expr = comp.emplace<ArbitrarySymbolExpression>(*context.scope, *method,
                                                                comp.getVoidType(), nullptr,
                                                                evSyntax.name->sourceRange());
            events.push_back({expr, evSyntax.keyword.kind == TokenKind::BeginKeyword});
            return true;
        }

        auto& expr = ArbitrarySymbolExpression::fromSyntax(comp, *evSyntax.name, context);
        if (auto symbol = expr.getSymbolReference()) {
            if (symbol->kind != SymbolKind::StatementBlock &&
                symbol->kind != SymbolKind::Subroutine) {
                context.addDiag(diag::InvalidBlockEventTarget, evSyntax.name->sourceRange());
                return false;
            }

            events.push_back({&expr, evSyntax.keyword.kind == TokenKind::BeginKeyword});
            return true;
        }

        return false;
    };

    const BlockEventExpressionSyntax* curr = &syntax;
    while (curr->kind == SyntaxKind::BinaryBlockEventExpression) {
        auto& bin = curr->as<BinaryBlockEventExpressionSyntax>();
        if (!addEvent(bin.left->as<PrimaryBlockEventExpressionSyntax>()))
            return badCtrl(comp, nullptr);

        curr = bin.right;
    }

    if (!addEvent(curr->as<PrimaryBlockEventExpressionSyntax>()))
        return badCtrl(comp, nullptr);

    return *comp.emplace<BlockEventListControl>(events.copy(comp), syntax.sourceRange());
}

bool BlockEventListControl::isEquivalentImpl(const BlockEventListControl& rhs) const {
    return std::ranges::equal(events, rhs.events, [](const Event& a, const Event& b) {
        return a.isBegin == b.isBegin && bool(a.target) == bool(b.target) &&
               (!a.target || a.target->isEquivalentTo(*b.target));
    });
}

void BlockEventListControl::serializeTo(ASTSerializer& serializer) const {
    serializer.startArray("events");
    for (auto& event : events) {
        SLANG_ASSERT(event.target);
        serializer.startObject();
        serializer.write("target", *event.target);
        serializer.write("isBegin", event.isBegin);
        serializer.endObject();
    }
    serializer.endArray();
}

} // namespace slang::ast
