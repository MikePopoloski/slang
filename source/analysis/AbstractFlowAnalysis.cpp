//------------------------------------------------------------------------------
// AbstractFlowAnalysis.cpp
// Base class for flow analysis passes
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/analysis/AbstractFlowAnalysis.h"

#include <fmt/format.h>

#include "slang/analysis/CaseDecisionDag.h"
#include "slang/diagnostics/AnalysisDiags.h"

namespace slang::analysis {

FlowAnalysisBase::FlowAnalysisBase(const Symbol& symbol, AnalysisOptions options,
                                   Diagnostics* diagnostics) :
    rootSymbol(symbol), options(options), diagnostics(diagnostics),
    evalContext(ASTContext(*symbol.getParentScope(), LookupLocation::after(symbol))) {

    evalContext.pushEmptyFrame();
}

ConstantValue FlowAnalysisBase::tryEvalBool(const Expression& expr) const {
    return expr.eval(evalContext);
}

namespace {

struct LoopModifiesVarsVisitor : public ASTVisitor<LoopModifiesVarsVisitor, VisitFlags::AllGood> {
    SmallSet<const Symbol*, 2> vars;
    bool modified = false;

    LoopModifiesVarsVisitor(
        const SmallVector<std::pair<ConstantValue*, const VariableSymbol*>>& iterVars) {
        vars.reserve(iterVars.size());
        for (auto& [_, var] : iterVars)
            vars.insert(var);
    }

    void handle(const AssignmentExpression& expr) {
        if (modified)
            return;

        checkTarget(expr.left());
        visitDefault(expr);
    }

    void handle(const UnaryExpression& expr) {
        if (modified)
            return;

        if (OpInfo::isLValue(expr.op))
            checkTarget(expr.operand());
        visitDefault(expr);
    }

    template<typename T>
    void handle(const T& node) {
        if (modified)
            return;
        visitDefault(node);
    }

private:
    void checkTarget(const Expression& lhs) {
        if (auto sym = lhs.getSymbolReference())
            modified = vars.contains(sym);
    }
};

} // anonymous namespace

FlowAnalysisBase::WillExecute FlowAnalysisBase::tryGetLoopIterValues(
    const ForLoopStatement& stmt, SmallVector<ConstantValue>& values, ForLoopVars& iterVars) {

    if (!stmt.stopExpr || (stmt.loopVars.empty() && stmt.initializers.empty()))
        return WillExecute::Maybe;

    auto cleanupLocals = ScopeGuard([&] {
        values.clear();
        for (auto& [_, var] : iterVars)
            evalContext.deleteLocal(var);
        iterVars.clear();
    });

    for (auto var : stmt.loopVars) {
        // Variables declared in the loop header (the common case).
        // If no initializer we'll use the default value for the var's type.
        ConstantValue cv;
        if (auto init = var->getInitializer()) {
            cv = init->eval(evalContext);
            if (!cv)
                return WillExecute::Maybe;
        }

        iterVars.push_back({evalContext.createLocal(var, std::move(cv)), var});
    }

    for (auto init : stmt.initializers) {
        // Variables declared outside the loop, initialized by the for header's
        // initializer expressions. We can only unroll if all of them are automatic
        // variables with constant initial values (static vars may be modified
        // hierarchically elsewhere in the design), unless the user has opted in
        // to unrolling static variables as well.
        if (auto assign = init->as_if<AssignmentExpression>(); assign && !assign->isCompound()) {
            if (auto nve = assign->left().as_if<NamedValueExpression>()) {
                if (auto var = nve->symbol.as_if<VariableSymbol>();
                    var && (var->lifetime == VariableLifetime::Automatic ||
                            options.flags.has(AnalysisFlags::UnrollStaticLoopVars))) {
                    if (auto cv = assign->right().eval(evalContext)) {
                        iterVars.push_back({evalContext.createLocal(var, std::move(cv)), var});
                        continue;
                    }
                }
            }
        }
        return WillExecute::Maybe;
    }

    auto loopModifiesVars = [&] {
        LoopModifiesVarsVisitor modifiesVarsVisitor(iterVars);
        stmt.body.visit(modifiesVarsVisitor);
        return modifiesVarsVisitor.modified;
    };

    // We can't unroll the loop if there are no steps in the loop header, or if
    // the loop body modifies one of the iteration variables. In the latter case
    // the values we would compute by evaluating only the loop header don't match
    // the values actually seen while executing the body, which would lead to
    // incorrect data flow conclusions (such as wrongly pruning a branch that
    // tests the iteration variable). In either case we can still determine
    // whether the body executes at least once by evaluating the initial stop
    // condition with the values we just set up, since the first iteration's entry
    // test always runs before the body has a chance to modify anything.
    if (stmt.steps.empty() || loopModifiesVars()) {
        auto cv = stmt.stopExpr->eval(evalContext);
        if (!cv)
            return WillExecute::Maybe;
        return cv.isTrue() ? WillExecute::Yes : WillExecute::No;
    }

    // Each iteration of this loop will consume the given increment steps,
    // so that nested loops count more heavily against our limit.
    const uint32_t increment = std::max(forLoopSteps, 1u);

    WillExecute willExec = WillExecute::No;
    while (true) {
        // If we can't evaluate the stop expression we can't unroll, but if
        // we got through at least one iteration we know the body executes.
        auto cv = stmt.stopExpr->eval(evalContext);
        if (!cv)
            return willExec == WillExecute::Yes ? WillExecute::Yes : WillExecute::Maybe;

        if (!cv.isTrue())
            break;

        willExec = WillExecute::Yes;

        for (auto& [local, _] : iterVars)
            values.emplace_back(*local);

        for (auto step : stmt.steps) {
            if (!step->eval(evalContext))
                return WillExecute::Yes;

            forLoopSteps += increment;
            if (forLoopSteps > options.maxLoopAnalysisSteps)
                return WillExecute::Yes;
        }
    }

    // The only path through the function that doesn't clean up locals
    // is when we found a valid false stop expression in the loop above.
    cleanupLocals.release();
    return willExec;
}

// Express an inclusive range as wildcard patterns for the case decision DAG.
// At each step peel off the unpaired endpoints. The remaining values form
// adjacent even / odd pairs, so we can ignore one more low bit of each.
static bool addRangePatterns(SmallVectorBase<SVInt>& patterns, SVInt low, SVInt high,
                             uint32_t& stepsLeft) {
    for (bitwidth_t bits = 0; low <= high; bits++) {
        // Each step shifts both bounds and can create two full-width patterns.
        // Charge by word to bound the work and storage for very wide ranges.
        if (stepsLeft < low.getNumWords())
            return false;
        stepsLeft -= low.getNumWords();

        auto add = [&](const SVInt& value) {
            auto pattern = value.shl(bits);
            if (bits)
                pattern.set(int32_t(bits) - 1, 0, SVInt::createFillX(bits, false));
            patterns.push_back(std::move(pattern));
        };

        if (low == high) {
            add(low);
            break;
        }
        if (low.isOdd())
            add(low++);
        if (high.isEven())
            add(high--);

        low = low.ashr(1);
        high = high.ashr(1);
    }
    return true;
}

static bool isInsideCovered(const Expression& expr, const CaseStatement::ItemAnalysis& items,
                            std::span<const ValueRangeExpression* const> ranges,
                            EvalContext& evalContext, const AnalysisOptions& options) {
    // Unpacked arrays are compared element by element. Only handle integral items here.
    if (items.integerItems.size() != items.values.size())
        return false;

    auto& selectorType = *expr.unwrapImplicitConversions().type;
    const auto width = selectorType.getBitWidth();
    const bool isSigned = expr.type->isSigned();
    if (!selectorType.isIntegral() || width > expr.type->getBitWidth() ||
        width >= options.maxCaseAnalysisSteps) {
        return false;
    }

    SmallVector<SVInt> patterns;
    for (auto& [value, _] : items.integerItems) {
        auto pattern = value.trunc(width);
        if (value.getBitWidth() > width) {
            // Membership comparisons can widen the selector. The extra bits
            // must match zero or, for signed comparisons, copies of the sign bit.
            const auto msb = int32_t(width) - 1;
            auto upper = value.slice(int32_t(value.getBitWidth()) - 1, isSigned ? msb : msb + 1);
            if (upper.countOnes()) {
                if (!isSigned || upper.countZeros())
                    continue;
                pattern.set(msb, msb, SVInt::One);
            }
            else if (isSigned && upper.countZeros()) {
                pattern.set(msb, msb, SVInt::Zero);
            }
        }

        // Only an item with wildcards in every position can match an all-X
        // selector. Range comparisons with an unknown input never match.
        if (pattern.countLeadingUnknowns() == width)
            return true;
        patterns.push_back(std::move(pattern));
    }

    if (selectorType.isFourState() && options.flags.has(AnalysisFlags::FullCaseFourState))
        return false;

    // Intersect each range with the selector's domain before narrowing the bounds.
    auto stepsLeft = options.maxCaseAnalysisSteps;
    auto min = isSigned ? SVInt(width, 1, true).shl(width - 1) : SVInt(width, 0, false);
    auto max = ~min;
    auto evalBound = [&](const Expression& bound, const SVInt& limit) -> ConstantValue {
        if (bound.type->isUnbounded())
            return limit;
        return bound.eval(evalContext);
    };
    for (auto range : ranges) {
        if (range->rangeKind != ValueRangeKind::Simple)
            return false;

        auto low = evalBound(range->left(), min);
        auto high = evalBound(range->right(), max);
        if (!low.isInteger() || !high.isInteger() || low.integer().hasUnknown() ||
            high.integer().hasUnknown()) {
            return false;
        }
        if (low.integer() > max || high.integer() < min)
            continue;

        if (!addRangePatterns(patterns, std::max(min, low.integer()).trunc(width),
                              std::min(max, high.integer()).trunc(width), stepsLeft)) {
            return false;
        }
    }

    if (patterns.empty())
        return false;

    CaseDecisionDag dag(patterns, width, /* wildcardX */ true, stepsLeft);
    return !dag.gaveUp && dag.isExhaustive();
}

bool FlowAnalysisBase::isFullyCovered(const CaseStatement& stmt, const Statement* knownBranch,
                                      bool isKnown) const {
    // This method determines whether a case statement's items fully cover
    // the input space, so that we know whether the default statement
    // (if there is one) is reachable or not.
    //
    // Also while we're here we will issue some diagnostics for lint issues like
    // overlapping case items and duplicate case items, if this analysis has been
    // configured to report diagnostics.

    const auto& caseType = *stmt.expr.type;
    const auto bitWidth = stmt.expr.unwrapImplicitConversions().type->getBitWidth();
    const auto cond = stmt.condition;
    const bool wildcard = cond == CaseStatementCondition::WildcardXOrZ ||
                          cond == CaseStatementCondition::WildcardJustZ;

    // Collect all constant case values, issuing lint diagnostics for
    // the items if we are looking for diagnostics.
    SmallVector<const Expression*> allItems;
    SmallVector<const ValueRangeExpression*, 2> ranges;
    for (auto& g : stmt.items) {
        for (auto item : g.expressions) {
            // Ranges have no standalone constant value. Analyze their bounds separately.
            if (cond == CaseStatementCondition::Inside && item->kind == ExpressionKind::ValueRange)
                ranges.push_back(&item->as<ValueRangeExpression>());
            else
                allItems.push_back(item);
        }
    }

    auto addDiag = [&](DiagCode code, SourceRange range) -> Diagnostic& {
        return diagnostics->add(rootSymbol, code, range);
    };

    // Don't warn about duplicates if there is a statically known branch
    // and the duplicate does not match the known branch's value.
    auto dupFilter = [&](const Expression&, const ConstantValue& value) {
        return !isKnown || value == stmt.expr.eval(evalContext);
    };

    CaseStatement::ItemDiagFunc diagFunc;
    if (diagnostics)
        diagFunc = addDiag;

    CaseStatement::ItemAnalysis itemAnalysis;
    CaseStatement::analyzeItems(evalContext, cond, stmt.expr, allItems, stmt.defaultCase != nullptr,
                                /* isStatement */ true, itemAnalysis, diagFunc, dupFilter);

    // Save off the integer values for later use in building the decision
    // DAG. One weird thing here: if the value has x bits and we're not in a
    // casex statement we should ignore the item, since we won't check for
    // coverage of x bits in the decision DAG and these clauses will show up
    // as unreachable otherwise.
    auto& elems = itemAnalysis.values;
    const bool hasNonConstItems = itemAnalysis.hasNonConstItems;
    SmallVector<SVInt> intVals;
    SmallVector<const Expression*> itemExpressions;
    if (wildcard) {
        for (auto& [val, item] : itemAnalysis.integerItems) {
            if (cond != CaseStatementCondition::WildcardJustZ || val.countXs() == 0) {
                intVals.push_back(val.trunc(bitWidth));
                itemExpressions.push_back(item);
            }
        }
    }

    std::optional<CaseDecisionDag> decisionDag;
    auto makeDecisionDag = [&]() {
        decisionDag.emplace(intVals, bitWidth, cond == CaseStatementCondition::WildcardXOrZ,
                            options.maxCaseAnalysisSteps);
    };

    // If diagnostics are enabled do various lint checks now.
    if (diagnostics) {
        // If the case branch is statically known to not select anything we
        // should warn about that.
        if (isKnown && !knownBranch) {
            auto& diag = diagnostics->add(rootSymbol, diag::CaseNone, stmt.expr.sourceRange);
            diag << stmt.expr.eval(evalContext);
            diag << SemanticFacts::getCaseConditionStr(cond);
        }

        // If this is a wildcard case statement check for overlaps.
        if (wildcard) {
            makeDecisionDag();

            if (decisionDag->gaveUp) {
                auto& diag = diagnostics->add(rootSymbol, diag::CaseComplex, stmt.expr.sourceRange);
                diag << SemanticFacts::getCaseConditionStr(cond);
            }
            else {
                if (decisionDag->counterexample && !stmt.defaultCase) {
                    auto& diag = diagnostics->add(rootSymbol, diag::CaseIncomplete,
                                                  stmt.expr.sourceRange);
                    diag << SemanticFacts::getCaseConditionStr(cond);
                    diag << *decisionDag->counterexample;
                }

                for (auto index : decisionDag->unreachableClauses) {
                    auto& diag = diagnostics->add(rootSymbol, diag::CaseUnreachable,
                                                  itemExpressions[index]->sourceRange);
                    diag << SemanticFacts::getCaseConditionStr(cond);
                }

                for (auto [first, second] : decisionDag->overlappingClauses) {
                    auto& diag = diagnostics->add(rootSymbol, diag::CaseOverlap,
                                                  itemExpressions[second]->sourceRange)
                                 << SemanticFacts::getCaseConditionStr(cond);
                    diag.addNote(diag::NotePreviousUsage, itemExpressions[first]->sourceRange);
                }
            }
        }
    }

    // If the case statement asserts it has full coverage, and our flags allow it,
    // assume full coverage without checking.
    if (options.flags.has(AnalysisFlags::FullCaseUniquePriority) &&
        (stmt.check == UniquePriorityCheck::Unique ||
         stmt.check == UniquePriorityCheck::Priority)) {
        return true;
    }

    // If the case type is not integral then we can never fully satisfy the condition.
    // Non-constant items or constant condition is also not coverable.
    if (!caseType.isIntegral() || hasNonConstItems || stmt.expr.eval(evalContext))
        return false;

    if (stmt.condition == CaseStatementCondition::Inside)
        return isInsideCovered(stmt.expr, itemAnalysis, ranges, evalContext, options);

    const bool fullCaseFourState = options.flags.has(AnalysisFlags::FullCaseFourState);
    if (stmt.condition == CaseStatementCondition::Normal || !caseType.isFourState()) {
        // The number of non-duplicate elements needs to match the number
        // of possible values for the case expression. This depends on
        // whether the type is 2-state or 4-state.
        if (caseType.isFourState() && fullCaseFourState)
            return bitWidth < 16 && elems.size() >= (size_t)std::pow(4, bitWidth);
        else
            return bitWidth < 32 && elems.size() >= (1ull << bitWidth);
    }

    // If we're checking for four-state wildcard coverage we simply need to
    // find an entry that is all Z bits. This is because Z is always a wildcard,
    // so the only way to specify an entry that hits all Z's will also cover
    // all other bits too.
    if (fullCaseFourState) {
        for (auto& val : intVals) {
            if (val.countLeadingZs() >= bitWidth)
                return true;
        }
        return false;
    }

    // Otherwise do the full wildcard coverage search.
    if (!decisionDag)
        makeDecisionDag();

    return decisionDag->isExhaustive();
}

void FlowAnalysisBase::checkCaseItems(const Expression& caseExpr,
                                      std::span<const Expression* const> items,
                                      bool hasDefault) const {
    if (!diagnostics)
        return;

    auto addDiag = [&](DiagCode code, SourceRange range) -> Diagnostic& {
        return diagnostics->add(rootSymbol, code, range);
    };

    CaseStatement::ItemAnalysis itemAnalysis;
    CaseStatement::analyzeItems(evalContext, CaseStatementCondition::Normal, caseExpr, items,
                                hasDefault, /* isStatement */ false, itemAnalysis, addDiag);
}

namespace {

// A visitor over a for/foreach loop statement that checks for:
//   1. Multiple modifications of loop variables.
//   2. Unmodified condition variables.
//   3. Loop variable capture inside fork-join_any/none blocks.
struct LoopVarsVisitor : public ASTVisitor<LoopVarsVisitor, VisitFlags::AllGood> {
    const Symbol& rootSymbol;
    Diagnostics& diagnostics;

    // Symbols that are advanced by all currently-active loops.
    using StepSymbolMap = flat_hash_map<const ValueSymbol*, SourceRange>;
    StepSymbolMap stepSymbols;

    // Variables used in for loop condition expressions. They get removed when
    // we notice writes to them, so at the end of the loop anything in here
    // represents an unmodified variable.
    SmallSet<const ValueSymbol*, 4> conditionVars;

    // Stack of fork block kinds and the loop-variable snapshots taken at each
    // fork boundary. A variable in the snapshot was active (from an enclosing
    // loop) when the fork was entered; variables added by loops *inside* the
    // fork are not in the snapshot and must not trigger warnings.
    SmallVector<std::pair<StepSymbolMap, StatementBlockKind>> forkStack;

    LoopVarsVisitor(const Symbol& rootSymbol, Diagnostics& diagnostics) :
        rootSymbol(rootSymbol), diagnostics(diagnostics) {}

    void onWriteExpr(const Expression& expr) {
        if (auto sym = getWriteTarget(expr)) {
            conditionVars.erase(sym);
            if (auto it = stepSymbols.find(sym); it != stepSymbols.end()) {
                auto& diag = diagnostics.add(rootSymbol, diag::LoopVarModify, expr.sourceRange);
                diag << sym->name;
                diag.addNote(diag::NoteLoopVarStep, it->second);
            }
        }
    }

    void handle(const NamedValueExpression& expr) {
        if (!forkStack.empty()) {
            auto& [vars, kind] = forkStack.back();
            if (auto it = vars.find(&expr.symbol); it != vars.end()) {
                auto forkStr = kind == StatementBlockKind::JoinNone ? "fork-join_none"sv
                                                                    : "fork-join_any"sv;
                auto& diag = diagnostics.add(rootSymbol, diag::ForkLoopVar, expr.sourceRange);
                diag << expr.symbol.name << forkStr;
                diag.addNote(diag::NoteLoopVarStep, it->second);
            }
        }
        visitDefault(expr);
    }

    void handle(const UnaryExpression& expr) {
        onWriteExpr(expr);
        visitDefault(expr);
    }

    void handle(const AssignmentExpression& expr) {
        onWriteExpr(expr);
        visitDefault(expr);
    }

    void handle(const BlockStatement& block) {
        const bool isForkAnyNone = block.blockKind == StatementBlockKind::JoinAny ||
                                   block.blockKind == StatementBlockKind::JoinNone;
        if (isForkAnyNone)
            forkStack.push_back({stepSymbols, block.blockKind});

        visitDefault(block);

        if (isForkAnyNone)
            forkStack.pop_back();
    }

    void handle(const ForLoopStatement& loop) {
        SmallVector<const ValueSymbol*> condSymbols;
        if (loop.stopExpr) {
            auto condVisitor = makeVisitor([&](auto& vis, const NamedValueExpression& expr) {
                auto& sym = expr.symbol;
                if (VariableSymbol::isKind(sym.kind)) {
                    if (conditionVars.insert(&sym).second)
                        condSymbols.push_back(&sym);
                }
                vis.visitDefault(expr);
            });
            loop.stopExpr->visit(condVisitor);
        }

        // Count the step expressions as writes.
        for (auto step : loop.steps) {
            if (auto target = getWriteTarget(*step)) {
                stepSymbols.emplace(target, step->sourceRange);
                conditionVars.erase(target);
            }
        }

        loop.body.visit(*this);

        // Emit cond-not-modified diagnostics if none of the condition variables
        // were modified inside this loop's body.
        if (!condSymbols.empty()) {
            size_t count = 0;
            for (auto sym : condSymbols)
                count += conditionVars.erase(sym);

            if (count == condSymbols.size())
                diagnostics.add(rootSymbol, diag::LoopCondNotModified, loop.stopExpr->sourceRange);
        }
    }

    void handle(const ForeachLoopStatement& loop) {
        for (auto& dim : loop.loopDims) {
            if (auto var = dim.loopVar)
                stepSymbols.emplace(var, SourceRange{var->location, var->location});
        }

        loop.body.visit(*this);
    }

private:
    static const ValueSymbol* getWriteTarget(const Expression& expr) {
        if (expr.kind == ExpressionKind::UnaryOp) {
            auto& unary = expr.as<UnaryExpression>();
            if (OpInfo::isLValue(unary.op) && unary.operand().kind == ExpressionKind::NamedValue)
                return &unary.operand().as<NamedValueExpression>().symbol;
        }
        else if (expr.kind == ExpressionKind::Assignment) {
            auto& assign = expr.as<AssignmentExpression>();
            if (assign.left().kind == ExpressionKind::NamedValue)
                return &assign.left().as<NamedValueExpression>().symbol;
        }
        return nullptr;
    }
};

} // anonymous namespace

void FlowAnalysisBase::checkLoopVars(const Statement& loopStmt) {
    if (!diagnostics)
        return;

    LoopVarsVisitor visitor(rootSymbol, *diagnostics);
    loopStmt.visit(visitor);
}

} // namespace slang::analysis
