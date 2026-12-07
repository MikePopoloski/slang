//------------------------------------------------------------------------------
// AnalyzedAssertion.cpp
// Analysis support for concurrent assertions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/analysis/AnalyzedAssertion.h"

#include "slang/analysis/AnalysisManager.h"
#include "slang/analysis/ClockInference.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/EvalContext.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/util/Enum.h"
#include "slang/util/FlatMap.h"

// This works around an annoying MSVC bug where it warns
// in debug mode even though the code is reachable.
#ifdef _MSC_VER
#    pragma warning(push)
#    pragma warning(disable : 4702) // unreachable code
#endif

namespace slang::analysis {

using namespace ast;

using LocalSet = flat_hash_set<const Symbol*>;

static void computeFlowForBinaryOp(LocalSet& flow, const LocalSet& savedVars,
                                   const BinaryAssertionExpr& expr);

// Implements the sample(), block(), and flow() functions defined
// in F.5.4 for purposes of finding local assertion variables that
// are blocked from flowing out of a sequence.
// Match items can be invalid when they reference placeholder arguments of a
// default sequence or property instance; look through those so that the
// local variables they assign are still known.
static const Expression& unwrapInvalid(const Expression& expr) {
    auto result = &expr;
    while (result->kind == ExpressionKind::Invalid) {
        auto child = result->as<InvalidExpression>().child;
        if (!child)
            break;
        result = child;
    }
    return *result;
}

struct BlockedVarsVisitor {
    LocalSet blocked;
    LocalSet sampled;
    LocalSet flow;

    void visit(const AssertionInstanceExpression& expr) {
        if (expr.isRecursiveProperty)
            return;

        // Collect assigned local variables in the context of the instantiation.
        for (auto local : expr.localVars) {
            if (local->getInitializer() ||
                (local->formalPort && local->formalPort->direction != ArgumentDirection::Out)) {
                // Inputs and inouts are always initialized by the caller,
                // whereas outputs are never initialized.
                flow.emplace(local);
            }
        }

        expr.body.visit(*this);

        for (auto local : expr.localVars)
            flow.erase(local);

        // Output local variable formal args are now definitely assigned.
        for (auto& [formal, actual] : expr.arguments) {
            if (formal->isLocalVar() && formal->direction == ArgumentDirection::Out) {
                if (auto init = std::get_if<const Expression*>(&actual)) {
                    if (auto sym = (*init)->getSymbolReference())
                        flow.emplace(sym);
                }
            }
        }
    }

    void visit(const SimpleAssertionExpr& expr) {
        LocalSet savedBlocked, savedSampled, savedFlow;
        saveForRep(expr.repetition, savedBlocked, savedSampled, savedFlow);

        if (expr.expr.kind == ExpressionKind::AssertionInstance)
            visit(expr.expr.as<AssertionInstanceExpression>());

        restoreAfterRep(expr.repetition, savedBlocked, savedSampled, savedFlow);
    }

    void visit(const SequenceConcatExpr& expr) {
        for (auto& elem : expr.elements) {
            // The "block" of a concat should not include whatever flows out from later elems.
            flow.clear();
            elem.sequence->visit(*this);
            erase_if(blocked, [&](const Symbol* sym) { return flow.contains(sym); });
        }
    }

    void visit(const SequenceWithMatchExpr& expr) {
        LocalSet savedBlocked, savedSampled, savedFlow;
        saveForRep(expr.repetition, savedBlocked, savedSampled, savedFlow);

        expr.expr.visit(*this);
        handleMatchItems(expr.matchItems);

        restoreAfterRep(expr.repetition, savedBlocked, savedSampled, savedFlow);
    }

    void visit(const FirstMatchAssertionExpr& expr) {
        expr.seq.visit(*this);
        handleMatchItems(expr.matchItems);
    }

    void visit(const ClockingAssertionExpr& expr) { expr.expr.visit(*this); }

    void visit(const BinaryAssertionExpr& expr, bool isRoot = false) {
        switch (expr.op) {
            case BinaryAssertionOperator::Or:
            case BinaryAssertionOperator::Intersect:
            case BinaryAssertionOperator::Throughout:
            case BinaryAssertionOperator::Within:
            case BinaryAssertionOperator::And: {
                // Union both sides, plus add in whatever has been
                // "sampled" on both sides.
                auto savedFlow = flow;
                sampled.clear();
                expr.left.visit(*this);

                auto leftSampled = std::move(sampled);
                sampled.clear();
                std::swap(savedFlow, flow);
                expr.right.visit(*this);

                // The resulting sampled set should be the union of both sides.
                auto rightSampled = sampled;
                sampled.insert(leftSampled.begin(), leftSampled.end());

                // To avoid infinite recursion when using a BlockedVarsVisitor to
                // compute flow (which we won't use at the root anyway) skip over
                // it here if isRoot is set.
                if (!isRoot)
                    computeFlowForBinaryOp(flow, savedFlow, expr);

                if (expr.op != BinaryAssertionOperator::Or) {
                    // The resulting blocked set should union the sampled intersection.
                    erase_if(leftSampled,
                             [&](const Symbol* sym) { return !rightSampled.contains(sym); });
                    blocked.insert(leftSampled.begin(), leftSampled.end());
                }
                break;
            }
            default:
                break;
        }
    }

    // These should never be called because this visitor is only used for sequences.
    void visit(const InvalidAssertionExpr&) {}
    void visit(const StrongWeakAssertionExpr&) {}
    void visit(const UnaryAssertionExpr&) {}
    void visit(const AbortAssertionExpr&) {}
    void visit(const ConditionalAssertionExpr&) {}
    void visit(const CaseAssertionExpr&) {}
    void visit(const DisableIffAssertionExpr&) {}

private:
    void handleMatchItems(std::span<const Expression* const> matchItems) {
        for (auto itemPtr : matchItems) {
            auto item = &unwrapInvalid(*itemPtr);
            if (item->kind == ExpressionKind::Assignment) {
                auto& assign = item->as<AssignmentExpression>();
                if (auto sym = unwrapInvalid(assign.left()).getSymbolReference()) {
                    sampled.emplace(sym);
                    flow.emplace(sym);
                }
            }
        }
    }

    static bool isZeroRep(const std::optional<SequenceRepetition>& rep) {
        return rep && rep->range.min == 0 && rep->range.max == 0;
    }

    void saveForRep(const std::optional<SequenceRepetition>& rep, LocalSet& savedBlocked,
                    LocalSet& savedSampled, LocalSet& savedFlow) {
        if (rep && rep->range.min == 0) {
            savedBlocked = blocked;
            savedFlow = flow;
            savedSampled = sampled;
        }
    }

    // R[*0] leaves everything as it was. R[*0:n] is equivalent to (R[*0] or R[*1:n]),
    // whose flow is the intersection of both sides; block and sample of an 'or' are
    // the union, which is just what the repeated sequence contributes [F.5.4].
    void restoreAfterRep(const std::optional<SequenceRepetition>& rep, LocalSet& savedBlocked,
                         LocalSet& savedSampled, LocalSet& savedFlow) {
        if (isZeroRep(rep)) {
            blocked = std::move(savedBlocked);
            flow = std::move(savedFlow);
            sampled = std::move(savedSampled);
        }
        else if (rep && rep->range.min == 0) {
            erase_if(flow, [&](const Symbol* sym) { return !savedFlow.contains(sym); });
        }
    }
};

static void computeFlowForBinaryOp(LocalSet& flow, const LocalSet& savedVars,
                                   const BinaryAssertionExpr& expr) {
    if (expr.op == BinaryAssertionOperator::Or) {
        // Definitely assigned variables are the intersection of the two sides.
        erase_if(flow, [&](const Symbol* sym) { return !savedVars.contains(sym); });
    }
    else {
        // Definitely assigned variables are the union of the two sides,
        // minus those that are "blocked" according to F.5.4.
        flow.insert(savedVars.begin(), savedVars.end());

        if (!flow.empty()) {
            BlockedVarsVisitor blockedVisitor;
            blockedVisitor.visit(expr, /* isRoot */ true);
            erase_if(flow, [&](const Symbol* sym) { return blockedVisitor.blocked.contains(sym); });
        }
    }
}

enum class VisitFlags { None = 0, RequireSequence = 1, InClockingBlock = 2 };
SLANG_BITMASK(VisitFlags, InClockingBlock)

// This visitor implements clock flow and resolution for assertion expressions.
// The requirements for this are scattered around the LRM. Some important parts are:
// - 16.13 describes multiclocked sequences and properties
// - 16.13.3 describes clock flow
// - 16.16.1 describes rules for determining semantic leading clocks
// - F.5.1 describes formal rewrite rules for clocks
//
// It also keeps track of which local variables are definitely assigned, for purposes of
// implementing the rules for when local variables are allowed to be referenced. These are
// specified in F.5.4 and 16.10.
struct AssertionVisitor {
    using VF = VisitFlags;
    using Clock = const TimingControl*;
    using ClockSet = SmallVector<Clock, 2>;
    using KnownSystemName = parsing::KnownSystemName;

    struct VisitResult {
        ClockSet clocks;
        Clock endClock = nullptr;
        bool isMulticlockedSeq = false;

        VisitResult() = default;
        VisitResult(Clock clock, bool isMulticlockedSeq, Clock endClock) :
            clocks{clock}, endClock(endClock), isMulticlockedSeq(isMulticlockedSeq) {}

        static VisitResult unionWith(const VisitResult& left, const VisitResult& right) {
            VisitResult result;
            result.clocks.append_range(left.clocks);

            // Unfortunately n^2 but can't hash these given the structural equality checks.
            // In practice this will almost always just have one entry.
            for (auto rclk : right.clocks) {
                if (std::ranges::none_of(left.clocks,
                                         [&](auto l) { return l->isEquivalentTo(*rclk); })) {
                    result.clocks.emplace_back(rclk);
                }
            }

            return result;
        }
    };

    struct SeqExprVisitor {
        AssertionVisitor& parent;
        Clock outerClock;
        bitmask<VF> flags;
        Clock lastEndClock = nullptr;
        const Expression* parentExpr = nullptr;

        SeqExprVisitor(AssertionVisitor& parent, Clock outerClock, bitmask<VF> flags) :
            parent(parent), outerClock(outerClock), flags(flags) {}

        template<typename T>
        void visit(const T& expr) {
            if constexpr (std::is_same_v<T, AssertionInstanceExpression>) {
                bool isForSequenceMethod = false;
                if (parentExpr && parentExpr->kind == ExpressionKind::Call) {
                    auto ksn = parentExpr->as<CallExpression>().getKnownSystemName();
                    isForSequenceMethod = ksn == KnownSystemName::Triggered ||
                                          ksn == KnownSystemName::Matched;
                }

                auto result = parent.visit(expr, outerClock, flags, isForSequenceMethod);
                if (!result.clocks.empty()) {
                    lastEndClock = result.endClock == nullptr ? result.clocks.back()
                                                              : result.endClock;
                }
                return;
            }

            if constexpr (HasVisitExprs<T, SeqExprVisitor>) {
                if constexpr (std::is_base_of_v<Expression, T>) {
                    parentExpr = &expr;
                }

                expr.visitExprs(*this);
                parentExpr = nullptr;

                if constexpr (std::is_same_v<T, CallExpression>) {
                    if (!parent.globalFutureSampledValueCall &&
                        SemanticFacts::isGlobalFutureSampledValueFunc(expr.getKnownSystemName())) {
                        parent.globalFutureSampledValueCall = &expr;
                        parent.checkGFSVC();
                    }

                    if (lastEndClock && outerClock) {
                        parent.checkSeqMethodEndClock(expr, outerClock, lastEndClock);
                        lastEndClock = nullptr;
                    }
                }
            }
        }

        void visit(const NamedValueExpression& expr) {
            if (expr.symbol.kind == SymbolKind::LocalAssertionVar) {
                if (!parent.assignedVars.contains(&expr.symbol)) {
                    auto& diag = parent.addDiag(diag::AssertionLocalUnassigned, expr.sourceRange);
                    diag << expr.symbol.name;
                }
            }
        }
    };

    AnalysisContext& context;
    AnalyzedAssertion& parent;
    SmallVector<ClockInference::ExpansionInstance> expansionStack;
    const CallExpression* globalFutureSampledValueCall = nullptr;
    LocalSet assignedVars;
    bool hasInferredClockCall = false;
    bool hasMatchItems = false;

    // When checking a declaration on its own, only the local variable flow
    // rules are reported; everything else depends on how it is instantiated
    // and gets diagnosed at each instance instead. Checks that report through
    // other paths (clock inference, nonprocedural expressions) are skipped
    // entirely in this mode.
    bool localVarFlowOnly = false;
    Diagnostics discardedDiags;

    // Set in localVarFlowOnly mode once a match item is found whose assigned local
    // variable can't be determined (e.g. because it depends on a placeholder
    // argument). It may assign anything, so later flow errors are suppressed.
    bool unknownMatchItem = false;

    void noteUnknownMatchItem() {
        if (localVarFlowOnly)
            unknownMatchItem = true;
    }

    AssertionVisitor(AnalysisContext& context, AnalyzedAssertion& parent) :
        context(context), parent(parent) {

        // If we're in a checker with an inferred clock arg, we will just assume
        // that we might have an inferred clock call somewhere.
        auto scope = parent.containingSymbol->getParentScope();
        if (scope && scope->asSymbol().kind == SymbolKind::CheckerInstanceBody)
            hasInferredClockCall = true;
    }

    VisitResult visit(const InvalidAssertionExpr&, Clock, bitmask<VF>) {
        parent.bad = true;
        return {};
    }

    VisitResult visit(const AssertionInstanceExpression& expr, Clock outerClock, bitmask<VF> flags,
                      bool isForSequenceMethod = false, bool isMaximalExpr = false) {
        if (expr.isRecursiveProperty)
            return {};

        const bool inClockingBlock = flags.has(VF::InClockingBlock);

        if (expr.type->isSequenceType())
            flags |= VF::RequireSequence;

        auto flowClock = outerClock;
        auto scope = expr.symbol.getParentScope();
        if (scope && scope->asSymbol().kind == SymbolKind::ClockingBlock) {
            // Outer clock comes from the clocking block.
            flowClock = &scope->asSymbol().as<ClockingBlockSymbol>().getEvent();
            flags |= VF::InClockingBlock;
        }

        SmallMap<const Symbol*, const Expression*, 4> outputArgRefs;
        SmallSet<const Symbol*, 4> sequenceMethodVars;

        for (auto& [formal, actual] : expr.arguments) {
            auto initExpr = std::get_if<const Expression*>(&actual);
            if (initExpr && formal->isLocalVar()) {
                // Inputs and inout local variable formal args should check that
                // any local vars passed in are definitely assigned.
                auto init = *initExpr;
                if (formal->direction != ArgumentDirection::Out)
                    visitExpr(*init);

                // Outputs and inouts can't reference the same local.
                if (formal->direction != ArgumentDirection::In) {
                    if (auto sym = init->getSymbolReference()) {
                        auto [it, inserted] = outputArgRefs.emplace(sym, init);
                        if (!inserted) {
                            auto& diag = addDiag(diag::AssertionFormalMultiAssign,
                                                 init->sourceRange);
                            diag << sym->name;
                            diag.addNote(diag::NotePreviousUsage, it->second->sourceRange);
                        }
                    }
                }
            }
            else if (initExpr && isForSequenceMethod) {
                // Local vars passed in to a sequence with 'triggered' applied are
                // considered to be not assigned.
                if (auto sym = (*initExpr)->getSymbolReference();
                    sym && sym->kind == SymbolKind::LocalAssertionVar) {
                    assignedVars.erase(sym);
                    sequenceMethodVars.emplace(sym);
                }
            }
        }

        expansionStack.push_back({expr, outerClock});
        hasInferredClockCall |= expansionStack.back().hasInferredClockArg;

        // Collect assigned local variables in the context of the instantiation.
        for (auto local : expr.localVars) {
            if (local->formalPort) {
                // Inputs and inouts are always initialized by the caller,
                // whereas outputs are never initialized.
                if (local->formalPort->direction != ArgumentDirection::Out)
                    assignedVars.emplace(local);
            }
            else if (auto init = local->getInitializer()) {
                visitExpr(*init);
                assignedVars.emplace(local);
            }
        }

        auto result = expr.body.visit(*this, flowClock, flags);

        // Output and inout formal args must have been definitely assigned
        // by the end of the called subsequence.
        for (auto local : expr.localVars) {
            if (local->formalPort) {
                if (local->formalPort->direction != ArgumentDirection::In) {
                    if (!assignedVars.contains(local)) {
                        auto& diag = addDiag(diag::AssertionFormalUnassigned,
                                             local->formalPort->location);
                        diag << local->name;
                    }
                }
            }
        }

        expansionStack.pop_back();

        // Delete local vars that we created for the instance context.
        for (auto local : expr.localVars)
            assignedVars.erase(local);

        // Output local variable formal args are now definitely assigned.
        for (auto& [formal, actual] : expr.arguments) {
            if (formal->isLocalVar() && formal->direction == ArgumentDirection::Out) {
                if (auto init = std::get_if<const Expression*>(&actual)) {
                    if (auto sym = (*init)->getSymbolReference())
                        assignedVars.emplace(sym);
                }
            }
        }

        // If this is a sequence method and it's not a maximal expression
        // then any local vars we passed in do not flow out.
        if (isForSequenceMethod && !isMaximalExpr) {
            for (auto local : sequenceMethodVars)
                assignedVars.erase(local);
        }

        // Named sequences and properties instantiated from within a clocking block
        // must be singly clocked and share the same clock as the clocking block.
        if (!parent.bad && inClockingBlock && outerClock) {
            if (result.isMulticlockedSeq || result.clocks.size() != 1 ||
                !outerClock->isEquivalentTo(*result.clocks[0])) {

                parent.bad = true;
                if (result.isMulticlockedSeq || result.clocks.size() != 1) {
                    addDiag(diag::MulticlockedInClockingBlock, expr.sourceRange)
                        << expr.symbol.name;
                }
                else {
                    auto& diag = addDiag(diag::DifferentClockInClockingBlock, expr.sourceRange);
                    diag << expr.symbol.name;
                    diag.addNote(diag::NoteClockHere, outerClock->sourceRange);
                    diag.addNote(diag::NoteClockHere, result.clocks[0]->sourceRange);
                }
            }
        }

        return result;
    }

    void checkSeqMethodEndClock(const CallExpression& call, Clock outerClock, Clock endClock) {
        // The end clock of a sequence used with .triggered must match the clock of
        // the calling context. The .matched method is specifically for detecting
        // the end point of a sequence with a different clock [16.13.5].
        if (call.getKnownSystemName() == KnownSystemName::Triggered &&
            !outerClock->isEquivalentTo(*endClock)) {
            parent.bad = true;
            auto& diag = addDiag(diag::SeqMethodEndClock, call.sourceRange);
            diag << call.getSubroutineName();
            diag.addNote(diag::NoteClockHere, outerClock->sourceRange);
            diag.addNote(diag::NoteClockHere, endClock->sourceRange);
        }
    }

    VisitResult visit(const SimpleAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        LocalSet savedVars;
        if (isZeroOrMoreRep(expr.repetition))
            savedVars = assignedVars;

        std::optional<VisitResult> result;
        if (expr.expr.kind == ExpressionKind::AssertionInstance) {
            // If this is a direct sequence instance then we can return its result directly.
            result = visit(expr.expr.as<AssertionInstanceExpression>(), outerClock, flags);
        }
        else if (expr.expr.kind == ExpressionKind::Call) {
            // Calls to sequence methods visit their operand instance with the
            // outer clock, so check for that case explicitly.
            auto& call = expr.expr.as<CallExpression>();
            if (auto ksn = call.getKnownSystemName();
                ksn == KnownSystemName::Triggered || ksn == KnownSystemName::Matched) {
                auto args = call.arguments();
                if (!args.empty() && args[0]->kind == ExpressionKind::AssertionInstance) {
                    result = visit(args[0]->as<AssertionInstanceExpression>(), outerClock, flags,
                                   /* isForSequenceMethod */ true, /* isMaximalExpr */ true);

                    // Both methods yield a boolean sampled on the clock of the calling
                    // context [16.13.5]: matched synchronizes the source sequence's end
                    // point to that clock, and triggered requires the source to end on it.
                    // The source sequence's clock never clocks the boolean itself, so
                    // without an outer clock there is no clock at all [16.16.1].
                    if (outerClock && !result->clocks.empty()) {
                        auto endClock = result->endClock ? result->endClock : result->clocks.back();
                        checkSeqMethodEndClock(call, outerClock, endClock);
                    }
                    result = inheritedClock(expr, outerClock, flags | VF::RequireSequence);
                }
            }
        }

        if (!result) {
            // Visit the expression to find nested sequence instantiations due to
            // calls to .triggered and .matched. We will still require an outer clock
            // in the inheritedClock call below.
            SeqExprVisitor exprVisitor(*this, outerClock, flags);
            expr.expr.visit(exprVisitor);

            result = inheritedClock(expr, outerClock, flags | VF::RequireSequence);
        }

        restoreAfterZeroMinRep(expr.repetition, savedVars);

        if (expr.repetition)
            checkMulticlockedUnaryOp(expr, *result);

        return *result;
    }

    VisitResult visit(const SequenceConcatExpr& expr, Clock outerClock, bitmask<VF> flags) {
        Clock firstClock = nullptr;
        Clock endClock = nullptr;
        const AssertionExpr* lastExpr = nullptr;
        bool lastWasMulticlocked = false;
        bool isMulticlockedSeq = false;

        for (auto& elem : expr.elements) {
            auto result = elem.sequence->visit(*this, outerClock, flags | VF::RequireSequence);
            if (!result.clocks.empty()) {
                auto prevEndClock = endClock;
                endClock = result.endClock == nullptr ? result.clocks.back() : result.endClock;
                if (result.isMulticlockedSeq)
                    isMulticlockedSeq = true;

                if (!firstClock) {
                    firstClock = result.clocks[0];
                }
                else if (!prevEndClock->isEquivalentTo(*result.clocks[0])) {
                    // The clock changes between where the previous element ended and where
                    // this one starts. When concatenating differently clocked sequences,
                    // the maximal single-clocked subsequences must not admit an empty match,
                    // and only ##1 and ##0 may join them [16.13.1]. A multiclocked operand
                    // that ends (or starts) on the same clock as its neighbor doesn't change
                    // the clock there, so any delay is fine, as all tools agree.
                    if (!lastWasMulticlocked)
                        requireOnlyNonEmptyMatch(*lastExpr);
                    if (!result.isMulticlockedSeq)
                        requireOnlyNonEmptyMatch(*elem.sequence);

                    isMulticlockedSeq = true;
                    if (elem.delay.min > 1 || elem.delay.max != elem.delay.min)
                        badMulticlockedSeq(*elem.sequence, *lastExpr, elem.delayRange);
                }
            }
            lastExpr = elem.sequence;
            lastWasMulticlocked = result.isMulticlockedSeq;
        }

        if (!firstClock)
            return {};

        registerClock(expr, firstClock);
        return {firstClock, isMulticlockedSeq, endClock};
    }

    VisitResult visit(const SequenceWithMatchExpr& expr, Clock outerClock, bitmask<VF> flags) {
        LocalSet savedVars;
        if (isZeroOrMoreRep(expr.repetition))
            savedVars = assignedVars;

        auto result = expr.expr.visit(*this, outerClock, flags | VF::RequireSequence);
        handleMatchItems(expr.matchItems);

        restoreAfterZeroMinRep(expr.repetition, savedVars);

        if (expr.repetition)
            checkMulticlockedUnaryOp(expr, result);

        registerClock(expr, result);
        return result;
    }

    VisitResult visit(const FirstMatchAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        auto result = expr.seq.visit(*this, outerClock, flags | VF::RequireSequence);
        handleMatchItems(expr.matchItems);
        checkMulticlockedUnaryOp(expr, result);
        registerClock(expr, result);
        return result;
    }

    VisitResult visit(const StrongWeakAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        auto result = expr.expr.visit(*this, outerClock, flags | VF::RequireSequence);
        registerClock(expr, result);
        return result;
    }

    VisitResult visit(const ClockingAssertionExpr& expr, Clock, bitmask<VF> flags) {
        // If we're inside a sequence or property instance that has an inferred
        // clocking argument we need to try to substitute calls to it from any
        // clocking expressions we find.
        auto clocking = &expr.clocking;
        if (hasInferredClockCall && !localVarFlowOnly) {
            auto result = ClockInference::expand(context, *parent.containingSymbol, *clocking,
                                                 expansionStack, parent.procedure);
            clocking = result.clock;
            if (result.diag) {
                parent.bad = true;
                addExpansionNotes(*result.diag);
            }
        }

        if (clocking && !localVarFlowOnly) {
            // Our current clock doesn't flow into the event expression,
            // so check it separately for explicit clocking of sequence instances
            // and calls to sampled value functions.
            context.manager->analyzeNonProceduralExprs(*clocking, *parent.containingSymbol,
                                                       /* isAssertionClock */ true);
        }

        auto result = expr.expr.visit(*this, clocking, flags);
        registerClock(expr, result);
        return result;
    }

    VisitResult visit(const UnaryAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        auto result = visitProperty(expr.expr, outerClock, flags);
        if (expr.op == UnaryAssertionOperator::Not) {
            registerClock(expr, result);
            return result;
        }

        return inheritedClock(expr, outerClock, flags);
    }

    VisitResult visit(const AbortAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        // Like a disable condition, sampled value functions other than $sampled
        // in an abort condition must be explicitly clocked [16.12.14].
        if (!localVarFlowOnly) {
            context.manager->analyzeNonProceduralExprs(expr.condition, *parent.containingSymbol,
                                                       /* isDisableCondition */ true);
        }

        auto result = visitProperty(expr.expr, outerClock, flags);
        if (!expr.isSync) {
            registerClock(expr, result);
            return result;
        }

        return inheritedClock(expr, outerClock, flags);
    }

    VisitResult visit(const BinaryAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        switch (expr.op) {
            case BinaryAssertionOperator::Intersect:
            case BinaryAssertionOperator::Throughout:
            case BinaryAssertionOperator::Within: {
                VisitResult lresult, rresult;
                handleBinarySeqOp(expr, outerClock, flags, lresult, rresult);
                return lresult;
            }
            case BinaryAssertionOperator::Until:
            case BinaryAssertionOperator::SUntil:
            case BinaryAssertionOperator::UntilWith:
            case BinaryAssertionOperator::SUntilWith:
                visitProperty(expr.left, outerClock, flags);
                visitProperty(expr.right, outerClock, flags);
                return inheritedClock(expr, outerClock, flags);
            case BinaryAssertionOperator::And:
            case BinaryAssertionOperator::Or: {
                // Clocks come from both sides.
                VisitResult lresult, rresult;
                if (flags.has(VF::RequireSequence)) {
                    handleBinarySeqOp(expr, outerClock, flags, lresult, rresult);
                    return lresult;
                }

                lresult = visitProperty(expr.left, outerClock, flags);
                rresult = visitProperty(expr.right, outerClock, flags);
                auto result = VisitResult::unionWith(lresult, rresult);
                registerClock(expr, result);
                return result;
            }
            case BinaryAssertionOperator::Iff:
            case BinaryAssertionOperator::Implies: {
                // Clocks come from both sides.
                auto lresult = visitProperty(expr.left, outerClock, flags);
                auto rresult = visitProperty(expr.right, outerClock, flags);
                auto result = VisitResult::unionWith(lresult, rresult);
                registerClock(expr, result);
                return result;
            }
            case BinaryAssertionOperator::OverlappedImplication:
            case BinaryAssertionOperator::NonOverlappedImplication:
            case BinaryAssertionOperator::OverlappedFollowedBy:
            case BinaryAssertionOperator::NonOverlappedFollowedBy: {
                // Clocks come from just the left hand side.
                // Local variables *do* flow across the operator so we don't
                // use visitProperty here.
                auto lresult = expr.left.visit(*this, outerClock, flags | VF::RequireSequence);
                expr.right.visit(*this, outerClock, flags);
                registerClock(expr, lresult);
                return lresult;
            }
        }
        SLANG_UNREACHABLE;
    }

    VisitResult visit(const ConditionalAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        visitProperty(expr.ifExpr, outerClock, flags);
        if (expr.elseExpr)
            visitProperty(*expr.elseExpr, outerClock, flags);

        // Semantic leading clock is always inherited.
        return inheritedClock(expr, outerClock, flags);
    }

    VisitResult visit(const CaseAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        // Check the case items for lint issues.
        SmallVector<const Expression*> allItems;
        for (auto& item : expr.items)
            allItems.append_range(item.expressions);

        auto diagFunc = [&](DiagCode code, SourceRange range) -> Diagnostic& {
            return addDiag(code, range);
        };

        EvalContext evalCtx(*parent.containingSymbol);
        CaseStatement::ItemAnalysis itemAnalysis;
        CaseStatement::analyzeItems(evalCtx, CaseStatementCondition::Normal, expr.expr, allItems,
                                    expr.defaultCase != nullptr, /* isStatement */ false,
                                    itemAnalysis, diagFunc);

        for (auto& item : expr.items)
            visitProperty(*item.body, outerClock, flags);

        if (expr.defaultCase)
            visitProperty(*expr.defaultCase, outerClock, flags);

        // Semantic leading clock is always inherited.
        return inheritedClock(expr, outerClock, flags);
    }

    VisitResult visit(const DisableIffAssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        // Our current clock doesn't flow into the disable iff condition,
        // so check it separately for explicit clocking of sequence instances
        // and calls to sampled value functions.
        if (!localVarFlowOnly) {
            context.manager->analyzeNonProceduralExprs(expr.condition, *parent.containingSymbol,
                                                       /* isDisableCondition */ true);
        }
        visitExpr(expr.condition);

        auto result = expr.expr.visit(*this, outerClock, flags);
        registerClock(expr, result);
        return result;
    }

    void checkGFSVC() {
        if (!parent.bad && globalFutureSampledValueCall && hasMatchItems) {
            parent.bad = true;

            auto& diag = addDiag(diag::GFSVMatchItems, globalFutureSampledValueCall->sourceRange);
            diag << globalFutureSampledValueCall->getSubroutineName();
        }
    }

private:
    static std::string_view exprKindStr(bitmask<VF> flags) {
        return flags.has(VF::RequireSequence) ? "sequence"sv : "property"sv;
    }

    static bool isZeroOrMoreRep(const std::optional<SequenceRepetition>& rep) {
        return rep && rep->range.min == 0;
    }

    // A repetition with a zero minimum may match empty, in which case nothing inside
    // it happens. R[*0] flows out exactly what flowed in, and R[*0:n] is equivalent to
    // (R[*0] or R[*1:n]), so what flows out is the intersection of what flowed in and
    // what flows out of the repeated sequence [F.5.4].
    void restoreAfterZeroMinRep(const std::optional<SequenceRepetition>& rep, LocalSet& savedVars) {
        if (!isZeroOrMoreRep(rep))
            return;

        if (rep->range.max == 0u)
            assignedVars = std::move(savedVars);
        else
            erase_if(assignedVars, [&](const Symbol* sym) { return !savedVars.contains(sym); });
    }

    void registerClock(const AssertionExpr& expr, Clock clock) {
        if (clock != parent.firstClock || !parent.firstClock) {
            parent.clocksForExpr.emplace(&expr, clock);
            if (!parent.firstClock)
                parent.firstClock = clock;
        }
    }

    void registerClock(const AssertionExpr& expr, const VisitResult& result) {
        registerClock(expr, result.clocks.size() == 1 ? result.clocks[0] : nullptr);
    }

    VisitResult inheritedClock(const AssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        if (!outerClock) {
            if (!parent.bad) {
                parent.bad = true;

                SourceRange range;
                SLANG_ASSERT(expr.syntax);
                if (!expansionStack.empty())
                    range = expansionStack.front().expr->sourceRange;
                else
                    range = expr.syntax->sourceRange();

                auto& diag = addDiag(diag::AssertionNoClock, range);
                diag << exprKindStr(flags);

                if (!expansionStack.empty()) {
                    for (size_t i = 1; i < expansionStack.size(); i++)
                        diag.addNote(diag::NoteRequiredHere, expansionStack[i].expr->sourceRange);
                    diag.addNote(diag::NoteRequiredHere, expr.syntax->sourceRange());
                }
            }
            return {};
        }
        registerClock(expr, outerClock);
        return {outerClock, false, nullptr};
    }

    void badMulticlockedSeq(const AssertionExpr& left, const AssertionExpr& right,
                            SourceRange opRange) {
        if (!parent.bad) {
            parent.bad = true;

            SLANG_ASSERT(left.syntax);
            SLANG_ASSERT(right.syntax);

            auto leftRange = left.syntax->sourceRange();
            auto range = opRange;
            if (!range.start())
                range = leftRange;

            auto& diag = addDiag(diag::InvalidMulticlockedSeqOp, range);
            diag << leftRange << right.syntax->sourceRange();
            addExpansionNotes(diag);
        }
    }

    // Multiclocked sequences can't be operands of sequence operators other than
    // ##1 and ##0 [16.13.1], which includes repetition and first_match.
    void checkMulticlockedUnaryOp(const AssertionExpr& expr, const VisitResult& operandResult) {
        if (!parent.bad && operandResult.isMulticlockedSeq) {
            parent.bad = true;

            SLANG_ASSERT(expr.syntax);
            auto& diag = addDiag(diag::InvalidMulticlockedSeqOp, expr.syntax->sourceRange());
            addExpansionNotes(diag);
        }
    }

    void requireOnlyNonEmptyMatch(const AssertionExpr& expr) {
        if (!parent.bad && expr.checkNondegeneracy().status.has(NondegeneracyStatus::AdmitsEmpty)) {
            parent.bad = true;

            SLANG_ASSERT(expr.syntax);
            addDiag(diag::MulticlockedSeqEmptyMatch, expr.syntax->sourceRange());
        }
    }

    void addExpansionNotes(Diagnostic& diag) {
        for (auto it = expansionStack.rbegin(); it != expansionStack.rend(); it++) {
            auto& expr = *it->expr;
            diag.addNote(diag::NoteExpandedHere, expr.sourceRange);
        }
    }

    void handleMatchItems(std::span<const Expression* const> matchItems) {
        if (matchItems.empty())
            return;

        if (!hasMatchItems) {
            hasMatchItems = true;
            checkGFSVC();
        }

        for (auto exprPtr : matchItems) {
            auto expr = &unwrapInvalid(*exprPtr);
            if (expr->kind == ExpressionKind::Assignment) {
                auto& assign = expr->as<AssignmentExpression>();
                visitExpr(assign.right());

                // A compound assignment reads the variable, so it must already
                // be assigned [16.10].
                if (assign.isCompound())
                    visitExpr(assign.left());

                if (auto sym = unwrapInvalid(assign.left()).getSymbolReference())
                    assignedVars.emplace(sym);
                else
                    noteUnknownMatchItem();
            }
            else if (expr->kind == ExpressionKind::Invalid) {
                noteUnknownMatchItem();
            }
            else {
                visitExpr(*expr);
            }
        }
    }

    void handleBinarySeqOp(const BinaryAssertionExpr& expr, Clock outerClock, bitmask<VF> flags,
                           VisitResult& lresult, VisitResult& rresult) {
        auto savedVars = assignedVars;
        lresult = expr.left.visit(*this, outerClock, flags | VF::RequireSequence);

        std::swap(assignedVars, savedVars);
        rresult = expr.right.visit(*this, outerClock, flags | VF::RequireSequence);

        if (lresult.isMulticlockedSeq || rresult.isMulticlockedSeq ||
            (!lresult.clocks.empty() && !rresult.clocks.empty() &&
             !lresult.clocks[0]->isEquivalentTo(*rresult.clocks[0]))) {
            badMulticlockedSeq(expr.left, expr.right, expr.opRange);
        }

        // Clocks are required to be the same (checked above) so pick one to register here.
        registerClock(expr, lresult);

        computeFlowForBinaryOp(assignedVars, savedVars, expr);
    }

    VisitResult visitProperty(const AssertionExpr& expr, Clock outerClock, bitmask<VF> flags) {
        auto savedVars = assignedVars;
        auto result = expr.visit(*this, outerClock, flags);

        assignedVars = std::move(savedVars);
        return result;
    }

    void visitExpr(const Expression& expr) {
        SeqExprVisitor exprVisitor(*this, nullptr, VisitFlags::None);
        expr.visit(exprVisitor);
    }

    bool isDiscarded(DiagCode code) const {
        return localVarFlowOnly && (unknownMatchItem || (code != diag::AssertionLocalUnassigned &&
                                                         code != diag::AssertionFormalUnassigned &&
                                                         code != diag::AssertionFormalMultiAssign));
    }

    Diagnostic& addDiag(DiagCode code, SourceLocation loc) {
        if (isDiscarded(code))
            return discardedDiags.add(*parent.containingSymbol, code, loc);
        return context.addDiag(*parent.containingSymbol, code, loc);
    }

    Diagnostic& addDiag(DiagCode code, SourceRange sourceRange) {
        if (isDiscarded(code))
            return discardedDiags.add(*parent.containingSymbol, code, sourceRange);
        return context.addDiag(*parent.containingSymbol, code, sourceRange);
    }
};

AnalyzedAssertion::AnalyzedAssertion(AnalysisContext& context, const AnalyzedProcedure& procedure,
                                     const ConcurrentAssertionStatement& stmt) :
    containingSymbol(procedure.analyzedSymbol), procedure(&procedure), astNode(&stmt) {

    AssertionVisitor visitor(context, *this);

    // Clocks are only inferred from the enclosing procedure for procedural concurrent
    // assertions [16.14.6]. An expect statement isn't one of those (it blocks the
    // procedure), so it only gets the default clocking, if any.
    auto contextClock = procedure.getInferredClock();
    if (stmt.assertionKind == AssertionKind::Expect) {
        contextClock = nullptr;
        auto scope = procedure.analyzedSymbol->getParentScope();
        SLANG_ASSERT(scope);
        if (auto defaultClocking = scope->getCompilation().getDefaultClocking(*scope))
            contextClock = &defaultClocking->as<ClockingBlockSymbol>().getEvent();
    }

    auto& propSpec = stmt.propertySpec;
    auto result = propSpec.visit(visitor, contextClock, VisitFlags::None);

    if (!bad && result.clocks.size() > 1) {
        // There must be a unique semantic leading clock.
        auto first = result.clocks[0];
        for (size_t i = 1; i < result.clocks.size(); i++) {
            if (!first->isEquivalentTo(*result.clocks[i])) {
                bad = true;

                SLANG_ASSERT(propSpec.syntax);
                auto& diag = context.addDiag(*procedure.analyzedSymbol, diag::NoUniqueClock,
                                             propSpec.syntax->sourceRange());
                diag.addNote(diag::NoteClockHere, first->sourceRange);
                diag.addNote(diag::NoteClockHere, result.clocks[i]->sourceRange);
                break;
            }
        }
    }
}

AnalyzedAssertion::AnalyzedAssertion(AnalysisContext& context, const AnalyzedProcedure& procedure,
                                     const AssertionInstanceExpression& expr) :
    containingSymbol(procedure.analyzedSymbol), procedure(&procedure), astNode(&expr) {

    AssertionVisitor visitor(context, *this);
    visitor.visit(expr, procedure.getInferredClock(), VisitFlags::None);
}

AnalyzedAssertion::AnalyzedAssertion(AnalysisContext& context, const TimingControl* contextualClock,
                                     const Symbol& parentSymbol,
                                     const AssertionInstanceExpression& expr) :
    containingSymbol(&parentSymbol), astNode(&expr) {

    AssertionVisitor visitor(context, *this);
    visitor.visit(expr, contextualClock, VisitFlags::None);
}

void AnalyzedAssertion::checkDeclaration(AnalysisContext& context, const Symbol& symbol) {
    // Formal arguments are bound as placeholders in the default instance, so the
    // flow rules checked here hold for every instance.
    auto& expr = symbol.kind == SymbolKind::Sequence
                     ? symbol.as<SequenceSymbol>().getDefaultInstance()
                     : symbol.as<PropertySymbol>().getDefaultInstance();

    AnalyzedAssertion result(symbol, expr);
    AssertionVisitor visitor(context, result);
    visitor.localVarFlowOnly = true;
    visitor.visit(expr, nullptr, VisitFlags::None);
}

const AssertionExpr& AnalyzedAssertion::getRoot() const {
    if (astNode.index() == 0)
        return std::get<0>(astNode)->propertySpec;
    else
        return std::get<1>(astNode)->body;
}

const TimingControl* AnalyzedAssertion::getSemanticLeadingClock() const {
    return getClock(getRoot());
}

const TimingControl* AnalyzedAssertion::getClock(const AssertionExpr& expr) const {
    if (auto it = clocksForExpr.find(&expr); it != clocksForExpr.end())
        return it->second;
    return firstClock;
}

} // namespace slang::analysis

#ifdef _MSC_VER
#    pragma warning(pop)
#endif
