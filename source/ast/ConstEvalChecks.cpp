//------------------------------------------------------------------------------
// ConstEvalChecks.cpp
// Static checks for constant expressions and constant functions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "ConstEvalChecks.h"

#include <algorithm>
#include <ranges>

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/SystemSubroutine.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/diagnostics/ConstEvalDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/diagnostics/SysFuncsDiags.h"
#include "slang/util/FlatMap.h"
#include "slang/util/SmallVector.h"

namespace slang::ast {

namespace {

bool isConstantSymbolKind(SymbolKind kind) {
    switch (kind) {
        case SymbolKind::Parameter:
        case SymbolKind::EnumValue:
        case SymbolKind::Specparam:
            return true;
        default:
            return false;
    }
}

// Mirrors the type check in ValueExpressionBase::checkConstantBase.
DiagCode getValueTypeError(const Type& type) {
    switch (type.getCanonicalType().kind) {
        case SymbolKind::ClassType:
            return diag::ConstEvalClassType;
        case SymbolKind::CovergroupType:
            return diag::ConstEvalCovergroupType;
        case SymbolKind::VirtualInterfaceType:
            return diag::ConstEvalVifType;
        default:
            return {};
    }
}

// Mirrors the check in NamedValueExpression::checkConstant that parameters and
// enum values used by a constant function are declared before the call site.
bool isDeclaredBeforeCall(const ValueSymbol& symbol, LookupLocation callLocation) {
    if (symbol.isDeclaredBefore(callLocation).value_or(true))
        return true;

    auto scope = symbol.getParentScope();
    return scope && scope->asSymbol().kind == SymbolKind::Package &&
           scope != callLocation.getScope();
}

bool isWithin(const Symbol& symbol, const SubroutineSymbol& function) {
    for (auto scope = symbol.getParentScope(); scope; scope = scope->asSymbol().getParentScope()) {
        if (scope == &function)
            return true;
    }
    return false;
}

// Visits the system call arguments that get evaluated, including the
// 'with' clause of an iterator method.
template<typename TVisitor>
void visitEvaluatedArgs(const CallExpression& call, TVisitor& visitor) {
    auto& info = std::get<1>(call.subroutine);
    auto args = call.arguments();
    for (size_t i = 0; i < args.size(); i++) {
        if (!info.subroutine->isArgUnevaluated(i))
            args[i]->visit(visitor);
    }

    if (auto iterExpr = info.getIteratorInfo().first)
        iterExpr->visit(visitor);
}

// Constant evaluation skips static variable initializers.
const Expression* getEvaluatedInitializer(const VariableDeclStatement& stmt) {
    if (stmt.symbol.lifetime != VariableLifetime::Automatic)
        return nullptr;
    return stmt.symbol.getInitializer();
}

// Default argument values are evaluated in the callee's frame.
bool isDefaultArg(const CallExpression& call, size_t index) {
    auto formals = std::get<0>(call.subroutine)->getArguments();
    return index < formals.size() && call.arguments()[index] == formals[index]->getDefaultValue();
}

// Collects the parameter and enum value references in a function body, along with
// the calls it makes; see ConstFunctionInfo::reachableRefs. This visits the same
// code as NonConstantFinder but doesn't descend into callees.
struct OrderedRefCollector
    : public ASTVisitor<OrderedRefCollector, VisitFlags::Statements | VisitFlags::Expressions> {
    SmallVector<const NamedValueExpression*> refs;
    SmallVector<const CallExpression*> calls;

    void handle(const NamedValueExpression& expr) {
        if (expr.symbol.kind == SymbolKind::Parameter || expr.symbol.kind == SymbolKind::EnumValue)
            refs.push_back(&expr);
    }

    void handle(const CallExpression& expr) {
        if (expr.isSystemCall()) {
            visitEvaluatedArgs(expr, *this);
            return;
        }

        if (auto thisClass = expr.thisClass())
            thisClass->visit(*this);

        // Default values count as uses at the outermost call too.
        for (auto arg : expr.arguments())
            arg->visit(*this);

        calls.push_back(&expr);
    }

    void handle(const ExpressionStatement& stmt) {
        if (!ConstEvalChecks::isIgnoredStatement(stmt))
            visitDefault(stmt);
    }

    void handle(const VariableDeclStatement& stmt) {
        if (auto init = getEvaluatedInitializer(stmt))
            init->visit(*this);
    }
};

// Gets the function body, or null if it's still being bound. That happens for
// recursive references, e.g. from a type's dimensions inside the function.
const Statement* tryGetBody(const SubroutineSymbol& sub) {
    auto& body = sub.getBody();
    return &body == &InvalidStatement::Instance ? nullptr : &body;
}

// Breadth first search over the call graph starting at one function,
// collecting the references in each function.
struct ReachableSearch {
    struct Item {
        const SubroutineSymbol* sub;

        // The call that first reached this function (null for the root)
        // and the index of its caller.
        const CallExpression* via;
        size_t parent;
    };
    SmallVector<Item> items;

    // Calls @a onRefs for each function, stopping early if it returns true.
    // Returns whether it stopped early, or nullopt if a body isn't available.
    template<typename F>
    std::optional<bool> run(const SubroutineSymbol& sub, F&& onRefs) {
        flat_hash_set<const SubroutineSymbol*> visited;
        items.push_back({&sub, nullptr, 0});
        visited.insert(&sub);

        for (size_t i = 0; i < items.size(); i++) {
            auto body = tryGetBody(*items[i].sub);
            if (!body)
                return std::nullopt;

            OrderedRefCollector collector;
            body->visit(collector);
            if (onRefs(i, std::span<const NamedValueExpression* const>(collector.refs)))
                return true;

            for (auto call : collector.calls) {
                auto callee = std::get<0>(call->subroutine);
                if (visited.insert(callee).second)
                    items.push_back({callee, call, i});
            }
        }
        return false;
    }
};

// Gets the reachable references for @a sub, or null if some body isn't available.
const std::span<const NamedValueExpression* const>* getReachableRefs(Compilation& comp,
                                                                     const SubroutineSymbol& sub) {
    auto& info = comp.getConstantFunctionInfo(sub);
    if (!info.reachableRefs) {
        flat_hash_set<const Symbol*> symbols;
        SmallVector<const NamedValueExpression*> result;
        ReachableSearch search;
        auto found = search.run(sub, [&](size_t, auto refs) {
            for (auto ref : refs) {
                if (symbols.insert(&ref->symbol).second)
                    result.push_back(ref);
            }
            return false;
        });
        if (!found)
            return nullptr;

        info.reachableRefs = result.copy(comp);
    }
    return &*info.reachableRefs;
}

// State for one check walk. Recursive calls assume the function on the stack is
// clean, so a clean result that relied on that is provisional until the function
// is done. If it turns out clean the result is kept, otherwise it's discarded.
struct CheckState {
    // EvalFlags::SpecparamsAllowed was set.
    bool specparamsAllowed;

    SmallVector<const SubroutineSymbol*> stack;

    // Provisionally clean functions and the lowest stack depth they depend on.
    SmallVector<std::pair<const SubroutineSymbol*, size_t>> provisional;

    // The lowest stack depth that the function being checked depends on so far,
    // or SIZE_MAX if none.
    size_t lowlink = SIZE_MAX;

    // Max call depth to check; evaluation can't go deeper than this anyway.
    size_t maxDepth;

    // Set if some function couldn't be checked, in which case
    // its callers' results aren't cached.
    bool incomplete = false;

    explicit CheckState(const EvalContext& context) :
        specparamsAllowed(context.flags.has(EvalFlags::SpecparamsAllowed)),
        maxDepth(context.getCompilation().getOptions().maxConstexprDepth) {}

    // Gets the body of @a sub, marking the walk incomplete if unavailable.
    const Statement* getBody(const SubroutineSymbol& sub) {
        auto body = tryGetBody(sub);
        if (!body)
            incomplete = true;
        return body;
    }

    // Results when specparams are allowed, which are only kept for
    // this walk; see ConstFunctionInfo::bodyCheck.
    flat_hash_map<const SubroutineSymbol*, std::optional<const ConstFunctionViolation*>>
        specparamBodyChecks;

    std::optional<const ConstFunctionViolation*>& bodyCheck(Compilation& comp,
                                                            const SubroutineSymbol& sub) {
        if (specparamsAllowed)
            return specparamBodyChecks[&sub];
        return comp.getConstantFunctionInfo(sub).bodyCheck;
    }
};

// Finds a reference in @a sub or its callees to something declared after
// @a callLocation, the outermost call site [13.4.3].
const ConstFunctionViolation* checkOrderedRefs(Compilation& comp, const SubroutineSymbol& sub,
                                               LookupLocation callLocation, CheckState& state) {
    auto refs = getReachableRefs(comp, sub);
    if (!refs) {
        state.incomplete = true;
        return nullptr;
    }

    for (auto ref : *refs) {
        if (isDeclaredBeforeCall(ref->symbol, callLocation))
            continue;

        // Redo the search to find the call path for the diagnostic.
        ReachableSearch search;
        size_t index = 0;
        search.run(sub, [&](size_t i, auto itemRefs) {
            index = i;
            return std::ranges::find(itemRefs, ref) != itemRefs.end();
        });

        auto result = comp.emplace<ConstFunctionViolation>(
            ConstFunctionViolation{.expr = ref, .code = diag::ConstEvalIdUsedInCEBeforeDecl});
        for (; index; index = search.items[index].parent) {
            auto call = search.items[index].via;
            result = comp.emplace<ConstFunctionViolation>(
                ConstFunctionViolation{.expr = call, .call = call, .inner = result});
        }
        return result;
    }
    return nullptr;
}

const ConstFunctionViolation* checkFunctionBody(Compilation& comp, const SubroutineSymbol& sub,
                                                CheckState& state);

const ConstFunctionViolation* checkDefaultArgs(Compilation& comp, const CallExpression& call,
                                               std::optional<LookupLocation> callLocation,
                                               CheckState& state);

// Finds code that constant evaluation would reject. Only rules that don't depend on
// values are checked: non-local identifiers, class-like types, hierarchical
// references, parameters declared after the call site, calls that aren't allowed,
// statements that always fail, and calls to functions that violate any of these.
// Unevaluated system call arguments, like the one to $bits, are skipped.
struct NonConstantFinder
    : public ASTVisitor<NonConstantFinder, VisitFlags::Statements | VisitFlags::Expressions> {
    Compilation& comp;

    // The function being checked, or null for an operand outside any function.
    const SubroutineSymbol* function;

    // The current evaluation, when checking outside any function.
    EvalContext* evalContext;

    CheckState& state;

    // For default arguments, the outermost call site, which referenced parameters
    // must be declared before. Not known inside function bodies; checkOrderedRefs
    // handles those.
    std::optional<LookupLocation> callLocation;

    ConstFunctionViolation result;

    NonConstantFinder(Compilation& comp, const SubroutineSymbol* function, EvalContext* evalContext,
                      CheckState& state) :
        comp(comp), function(function), evalContext(evalContext), state(state) {}

    bool found() const { return result.expr || result.stmt; }

    void fail(const Expression& expr, DiagCode code) {
        result.expr = &expr;
        result.code = code;
    }

    void fail(const Statement& stmt, DiagCode code) {
        result.stmt = &stmt;
        result.code = code;
    }

    void failInCall(const CallExpression& expr, const ConstFunctionViolation& inner) {
        result.expr = &expr;
        result.call = &expr;
        result.inner = &inner;
    }

    template<typename T>
    void handle(const T& node) {
        if (!found())
            visitDefault(node);
    }

    bool isConfigParam() const {
        return evalContext && evalContext->astCtx.flags.has(ASTFlags::ConfigParam);
    }

    bool allowsHierarchicalRef(const HierarchicalReference& ref) const {
        return ref.isViaIfacePort() || comp.hasFlag(CompilationFlags::AllowHierarchicalConst) ||
               isConfigParam();
    }

    // Mirrors ValueExpressionBase::checkConstantBase.
    DiagCode checkValueBase(const ValueExpressionBase& expr) const {
        if (auto code = getValueTypeError(*expr.type))
            return code;

        if (expr.symbol.kind == SymbolKind::Specparam && !state.specparamsAllowed)
            return diag::SpecparamInConstant;

        return {};
    }

    // Mirrors NamedValueExpression::evalRef.
    void handle(const NamedValueExpression& expr) {
        auto& symbol = expr.symbol;

        // Unnamed symbols come from parse errors that were already reported.
        if (found() || symbol.name.empty())
            return;

        if (auto code = checkValueBase(expr)) {
            fail(expr, code);
            return;
        }

        if (function) {
            // Identifiers must be declared within the function itself [13.4.3].
            if (symbol.kind == SymbolKind::Parameter || symbol.kind == SymbolKind::EnumValue) {
                if (callLocation && !isDeclaredBeforeCall(symbol, *callLocation))
                    fail(expr, diag::ConstEvalIdUsedInCEBeforeDecl);
            }
            else if (!isWithin(symbol, *function)) {
                fail(expr, diag::ConstEvalFunctionIdentifiersMustBeLocal);
            }
            return;
        }

        // Outside a function the only values are ones the evaluation creates,
        // like genvars and array method iterators.
        if (!isConstantSymbolKind(symbol.kind) && symbol.kind != SymbolKind::Iterator &&
            symbol.kind != SymbolKind::PatternVar && !evalContext->findLocal(&symbol)) {
            fail(expr, diag::ConstEvalNonConstVariable);
        }
    }

    // Mirrors HierarchicalValueExpression::evalImpl.
    void handle(const HierarchicalValueExpression& expr) {
        if (found())
            return;

        if (!allowsHierarchicalRef(expr.ref))
            fail(expr, diag::ConstEvalHierarchicalName);
        else if (auto code = checkValueBase(expr))
            fail(expr, code);
        else if (!isConstantSymbolKind(expr.symbol.kind))
            fail(expr, diag::ConstEvalHierarchicalName);
    }

    // Mirrors CallExpression::evalImpl.
    void handle(const CallExpression& expr) {
        if (found())
            return;

        if (expr.isSystemCall()) {
            if (std::get<1>(expr.subroutine).subroutine->neverConstant && !isLocalMethodCall(expr))
                fail(expr, diag::SysFuncNotConst);
            else
                visitEvaluatedArgs(expr, *this);
            return;
        }

        // Calls through a class handle always fail; evaluating
        // the handle reports the error.
        if (auto thisClass = expr.thisClass()) {
            thisClass->visit(*this);
            if (!found())
                fail(*thisClass, diag::ConstEvalClassType);
            return;
        }

        auto& sub = *std::get<0>(expr.subroutine);
        if (auto code = ConstEvalChecks::getCallRestriction(sub)) {
            fail(expr, code);
            return;
        }

        if (isConfigParam()) {
            fail(expr, diag::ConstEvalConfigParamFunction);
            return;
        }

        if (expr.hierRef && !allowsHierarchicalRef(*expr.hierRef)) {
            fail(expr, diag::ConstEvalHierarchicalName);
            return;
        }

        auto args = expr.arguments();
        for (size_t i = 0; i < args.size(); i++) {
            if (!isDefaultArg(expr, i)) {
                args[i]->visit(*this);
                if (found())
                    return;
            }
        }

        // Outside a function this is an outermost call.
        auto location = function ? callLocation : expr.getLookupLocation();
        const ConstFunctionViolation* inner = checkDefaultArgs(comp, expr, location, state);
        if (!inner)
            inner = checkFunctionBody(comp, sub, state);
        if (!inner && location)
            inner = checkOrderedRefs(comp, sub, *location, state);

        if (inner)
            failInCall(expr, *inner);
    }

    // Constant functions can call any built-in method on a local variable [13.4.3],
    // even ones not otherwise allowed in constant expressions. Evaluation can't
    // run all of them, but they're fine in code that isn't run.
    bool isLocalMethodCall(const CallExpression& expr) const {
        auto& sub = *std::get<1>(expr.subroutine).subroutine;
        if (!function || sub.name.starts_with('$') ||
            sub.withClauseMode == SystemSubroutine::WithClauseMode::Randomize) {
            return false;
        }

        auto args = expr.arguments();
        if (args.empty())
            return false;

        // The method may be called on a member or element of a local, so find the
        // variable. Class handles aren't allowed in constant functions at all.
        auto arg = args[0];
        while (true) {
            if (arg->kind == ExpressionKind::MemberAccess) {
                auto& value = arg->as<MemberAccessExpression>().value();
                if (value.type->isClass())
                    break;
                arg = &value;
            }
            else if (arg->kind == ExpressionKind::ElementSelect) {
                arg = &arg->as<ElementSelectExpression>().value();
            }
            else if (arg->kind == ExpressionKind::RangeSelect) {
                arg = &arg->as<RangeSelectExpression>().value();
            }
            else {
                break;
            }
        }

        auto symbol = arg->getSymbolReference();
        return symbol && isWithin(*symbol, *function);
    }

    // Mirrors AssignmentExpression::evalImpl.
    void handle(const AssignmentExpression& expr) {
        if (!found()) {
            if (expr.timingControl || expr.isNonBlocking())
                fail(expr, diag::ConstEvalTimedStmtNotConst);
            else
                visitDefault(expr);
        }
    }

    // Mirrors BlockStatement::evalImpl.
    void handle(const BlockStatement& stmt) {
        if (!found()) {
            if (stmt.blockKind != StatementBlockKind::Sequential)
                fail(stmt, diag::ConstEvalParallelBlockNotConst);
            else
                visitDefault(stmt);
        }
    }

    // Statements whose evaluation always fails.
    void handle(const EventTriggerStatement& stmt) {
        failStmt(stmt, diag::ConstEvalTimedStmtNotConst);
    }
    void handle(const TimedStatement& stmt) { failStmt(stmt, diag::ConstEvalTimedStmtNotConst); }
    void handle(const WaitStatement& stmt) { failStmt(stmt, diag::ConstEvalTimedStmtNotConst); }
    void handle(const WaitForkStatement& stmt) { failStmt(stmt, diag::ConstEvalTimedStmtNotConst); }
    void handle(const WaitOrderStatement& stmt) {
        failStmt(stmt, diag::ConstEvalTimedStmtNotConst);
    }
    void handle(const DisableForkStatement& stmt) {
        failStmt(stmt, diag::ConstEvalTimedStmtNotConst);
    }
    void handle(const ConcurrentAssertionStatement& stmt) {
        failStmt(stmt, diag::ConstEvalTimedStmtNotConst);
    }
    void handle(const ProceduralAssignStatement& stmt) {
        failStmt(stmt, diag::ConstEvalProceduralAssign);
    }
    void handle(const ProceduralDeassignStatement& stmt) {
        failStmt(stmt, diag::ConstEvalProceduralAssign);
    }
    void handle(const RandCaseStatement& stmt) { failStmt(stmt, diag::ConstEvalRandValue); }
    void handle(const RandSequenceStatement& stmt) { failStmt(stmt, diag::ConstEvalRandValue); }
    void handle(const ProceduralCheckerStatement& stmt) { failStmt(stmt, diag::ConstEvalCheckers); }

    void failStmt(const Statement& stmt, DiagCode code) {
        if (!found())
            fail(stmt, code);
    }

    void handle(const ExpressionStatement& stmt) {
        if (!ConstEvalChecks::isIgnoredStatement(stmt))
            handle<ExpressionStatement>(stmt);
    }

    void handle(const VariableDeclStatement& stmt) {
        if (!found()) {
            if (auto init = getEvaluatedInitializer(stmt))
                init->visit(*this);
        }
    }
};

// Checks the default argument values used by @a call. They're evaluated in the
// callee's frame, relative to the outermost call site if known.
const ConstFunctionViolation* checkDefaultArgs(Compilation& comp, const CallExpression& call,
                                               std::optional<LookupLocation> callLocation,
                                               CheckState& state) {
    auto& sub = *std::get<0>(call.subroutine);
    auto args = call.arguments();
    for (size_t i = 0; i < args.size(); i++) {
        if (!isDefaultArg(call, i))
            continue;

        NonConstantFinder finder(comp, &sub, nullptr, state);
        finder.callLocation = callLocation;
        args[i]->visit(finder);
        if (finder.found())
            return comp.emplace<ConstFunctionViolation>(finder.result);
    }
    return nullptr;
}

const ConstFunctionViolation* checkFunctionBody(Compilation& comp, const SubroutineSymbol& sub,
                                                CheckState& state) {
    if (auto& cached = state.bodyCheck(comp, sub))
        return *cached;

    // Assume recursive calls are fine; the function's own check covers them.
    if (auto it = std::ranges::find(state.stack, &sub); it != state.stack.end()) {
        state.lowlink = std::min(state.lowlink, size_t(it - state.stack.begin()));
        return nullptr;
    }

    if (auto it = std::ranges::find(state.provisional, &sub, [](auto& p) { return p.first; });
        it != state.provisional.end()) {
        state.lowlink = std::min(state.lowlink, it->second);
        return nullptr;
    }

    const size_t depth = state.stack.size();
    if (depth >= state.maxDepth) {
        state.incomplete = true;
        return nullptr;
    }

    auto body = state.getBody(sub);
    if (!body)
        return nullptr;

    state.stack.push_back(&sub);
    const size_t outerLowlink = std::exchange(state.lowlink, SIZE_MAX);

    NonConstantFinder finder(comp, &sub, nullptr, state);
    body->visit(finder);

    state.stack.pop_back();
    const size_t lowlink = std::exchange(state.lowlink, outerLowlink);

    // Settle provisional results that depend on this function: keep them if it's
    // clean, otherwise drop them. If this function depends on one further up the
    // stack, they now depend on that one instead.
    auto settle = [&](bool clean) {
        auto removed = std::ranges::remove_if(state.provisional, [&](auto& p) {
            if (p.second < depth)
                return false;
            if (clean && !state.incomplete)
                state.bodyCheck(comp, *p.first) = nullptr;
            return true;
        });
        state.provisional.erase(removed.begin(), removed.end());
    };

    if (finder.found()) {
        // A violation stands even if the walk is incomplete.
        auto result = comp.emplace<ConstFunctionViolation>(finder.result);
        state.bodyCheck(comp, sub) = result;
        settle(false);
        return result;
    }

    if (lowlink >= depth) {
        if (!state.incomplete)
            state.bodyCheck(comp, sub) = nullptr;
        settle(true);
    }
    else {
        for (auto& p : state.provisional) {
            if (p.second >= depth)
                p.second = lowlink;
        }
        state.provisional.emplace_back(&sub, lowlink);
        state.lowlink = std::min(state.lowlink, lowlink);
    }
    return nullptr;
}

// Reports the violation with a note for each call leading to it.
void report(EvalContext& context, const ConstFunctionViolation& violation) {
    SmallVector<const CallExpression*> calls;
    auto curr = &violation;
    while (curr->inner) {
        calls.push_back(curr->call);
        curr = curr->inner;
    }

    // addDiag appends the evaluation stack notes, so put our call notes before
    // them, innermost first, to match the rest of the backtrace.
    const auto code = curr->code;
    auto& diag = context.addDiag(code,
                                 curr->stmt ? curr->stmt->sourceRange : curr->expr->sourceRange);
    const auto stackNotes = ptrdiff_t(diag.notes.size());
    for (auto call : std::views::reverse(calls))
        diag.addNote(diag::NoteInCallTo, call->sourceRange) << call->getSubroutineName();

    std::ranges::rotate(diag.notes, diag.notes.begin() + stackNotes);

    // Add the same arguments and notes that evaluation would.
    if (curr->stmt)
        return;

    auto& expr = *curr->expr;
    if (code == diag::ConstEvalFunctionIdentifiersMustBeLocal) {
        diag.addNote(diag::NoteDeclarationHere, expr.as<NamedValueExpression>().symbol.location);
    }
    else if (code == diag::ConstEvalNonConstVariable ||
             code == diag::ConstEvalIdUsedInCEBeforeDecl) {
        auto& symbol = expr.as<NamedValueExpression>().symbol;
        diag << symbol.name;
        diag.addNote(diag::NoteDeclarationHere, symbol.location);
    }
    else if (code == diag::ConstEvalConfigParamFunction) {
        auto& call = expr.as<CallExpression>();
        diag << call.getSubroutineName();
        diag.addNote(diag::NoteDeclarationHere, std::get<0>(call.subroutine)->location);
    }
    else if (code == diag::ConstEvalHierarchicalName) {
        if (expr.kind == ExpressionKind::Call)
            diag << expr.as<CallExpression>().getSubroutineName();
        else
            diag << expr.as<HierarchicalValueExpression>().symbol.name;
    }
    else if (code == diag::SysFuncNotConst || code == diag::ConstEvalSubroutineNotConstant) {
        diag << expr.as<CallExpression>().getSubroutineName();
    }
}

} // namespace

bool ConstEvalChecks::isIgnoredStatement(const ExpressionStatement& stmt) {
    if (stmt.expr.kind != ExpressionKind::Call)
        return false;

    auto& call = stmt.expr.as<CallExpression>();
    if (!call.isSystemCall())
        return false;

    // Some system tasks, like $fclose and $fflush, are implemented as void
    // functions that are never constant. Built-in methods like shuffle have no
    // leading '$', and severity tasks like $info are meant to be evaluated.
    auto& sub = *std::get<1>(call.subroutine).subroutine;
    return sub.kind == SubroutineKind::Task ||
           (sub.neverConstant && sub.name.starts_with('$') && call.type->isVoid());
}

DiagCode ConstEvalChecks::getCallRestriction(const SubroutineSymbol& subroutine) {
    if (subroutine.subroutineKind == SubroutineKind::Task)
        return diag::ConstEvalTaskNotConstant;

    if (subroutine.flags.has(MethodFlags::DPIImport))
        return diag::ConstEvalDPINotConstant;

    if (subroutine.flags.has(MethodFlags::Virtual | MethodFlags::Pure | MethodFlags::Constructor))
        return diag::ConstEvalMethodNotConstant;

    if (subroutine.flags.has(MethodFlags::BuiltIn | MethodFlags::InterfaceExtern |
                             MethodFlags::ModportExport | MethodFlags::ModportImport) ||
        !subroutine.hasBody()) {
        return diag::ConstEvalSubroutineNotConstant;
    }

    for (auto arg : subroutine.getArguments()) {
        if (arg->direction != ArgumentDirection::In)
            return diag::ConstEvalFunctionArgDirection;
    }

    auto scope = subroutine.getParentScope();
    SLANG_ASSERT(scope);
    if (scope->asSymbol().kind == SymbolKind::GenerateBlock)
        return diag::ConstEvalFunctionInsideGenerate;

    return {};
}

ConstEvalChecks::Mode ConstEvalChecks::getMode(const EvalContext& context) {
    // Scripts don't apply the constant expression rules at all.
    if (context.flags.has(EvalFlags::IsScript) || context.getCompilation().isFrozen())
        return Mode::None;

    if (context.flags.has(EvalFlags::RequireConstant))
        return Mode::Report;

    // A speculative evaluation can use its value, but it can't be cached or a
    // later required evaluation would use it without checking. This applies even
    // when caching is suspended (e.g. in an array method 'with' clause) because
    // the outer result may still be cached.
    return Mode::PreventCaching;
}

void ConstEvalChecks::checkFunction(EvalContext& context, const SubroutineSymbol& subroutine,
                                    std::span<const ConstantValue> args, const CallExpression& call,
                                    LookupLocation lookupLocation) {
    // Only outermost calls are checked; that covers all callees.
    SLANG_ASSERT(!context.inFunction());
    auto mode = getMode(context);
    if (mode == Mode::None)
        return;

    // Evaluation already checked the explicit arguments in the caller's frame.
    auto& comp = context.getCompilation();
    CheckState state(context);
    auto violation = checkDefaultArgs(comp, call, lookupLocation, state);
    if (!violation)
        violation = checkFunctionBody(comp, subroutine, state);
    if (!violation)
        violation = checkOrderedRefs(comp, subroutine, lookupLocation, state);
    if (!violation)
        return;

    if (mode == Mode::PreventCaching) {
        context.preventCaching();
        return;
    }

    // The violating code didn't run, so the result is still valid. Add the
    // violation to the context to be reported with its other diagnostics,
    // in a frame for the call so the stack note shows the argument values.
    if (!context.pushFrame(subroutine, call.sourceRange.start(), lookupLocation))
        return;

    auto formals = subroutine.getArguments();
    for (size_t i = 0; i < formals.size() && i < args.size(); i++)
        context.createLocal(formals[i], args[i]);

    report(context, *violation);
    context.popFrame();
}

template<typename T>
void ConstEvalChecks::checkSkipped(EvalContext& context, const T& node) {
    // Inside a call, the whole function has already been checked.
    if (context.inFunction())
        return;

    auto mode = getMode(context);
    if (mode == Mode::None)
        return;

    CheckState state(context);
    NonConstantFinder finder(context.getCompilation(), nullptr, &context, state);
    node.visit(finder);
    if (!finder.found())
        return;

    // As in checkFunction, the result is still valid.
    if (mode == Mode::PreventCaching)
        context.preventCaching();
    else
        report(context, finder.result);
}

void ConstEvalChecks::checkSkippedOperand(EvalContext& context, const Expression& expr) {
    checkSkipped(context, expr);
}

void ConstEvalChecks::checkSkippedOperand(EvalContext& context, const Pattern& pattern) {
    checkSkipped(context, pattern);
}

} // namespace slang::ast
