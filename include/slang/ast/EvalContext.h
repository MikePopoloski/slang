//------------------------------------------------------------------------------
//! @file EvalContext.h
//! @brief Expression evaluation context
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <map>

#include "slang/ast/ASTContext.h"
#include "slang/numeric/ConstantValue.h"
#include "slang/text/SourceLocation.h"
#include "slang/util/ScopeGuard.h"

namespace slang::ast {

class Compilation;
class LValue;
class SubroutineSymbol;
class ValueSymbol;

/// @brief A container for all context required to evaluate a statement or expression.
///
/// Mostly this involves tracking the callstack and maintaining
/// storage for local variables.
class SLANG_EXPORT EvalContext {
public:
    /// The AST context in which the evaluation is occurring.
    ASTContext astCtx;

    /// Flags that control evaluation.
    bitmask<EvalFlags> flags;

    /// Represents a single frame in the call stack.
    struct Frame {
        /// A set of temporary values materialized within the stack frame.
        /// Uses a map so that the values don't move around in memory.
        std::map<const ValueSymbol*, ConstantValue> temporaries;

        /// The function that is being executed in this frame, if any.
        const SubroutineSymbol* subroutine = nullptr;

        /// The source location of the function call site.
        SourceLocation callLocation;

        /// The lookup location of the function call site.
        LookupLocation lookupLocation;
    };

    /// Constructs a new EvalContext instance.
    explicit EvalContext(const ASTContext& astCtx, bitmask<EvalFlags> flags = {}) :
        astCtx(astCtx), flags(flags) {}

    /// Constructs a new EvalContext instance.
    explicit EvalContext(const Symbol& symbol, bitmask<EvalFlags> flags = {}) :
        astCtx(ASTContext(*symbol.getParentScope(), LookupLocation::after(symbol))), flags(flags) {}

    /// Gets the compilation associated with the context.
    Compilation& getCompilation() const { return astCtx.getCompilation(); }

    /// Resets the evaluation context back to an initial constructed state.
    void reset();

    /// Creates storage for a local variable in the current frame.
    ConstantValue* createLocal(const ValueSymbol* symbol, ConstantValue value = nullptr);

    /// Gets the current value for the given local variable symbol.
    /// Returns nullptr if the symbol cannot be found.
    ConstantValue* findLocal(const ValueSymbol* symbol);

    /// Removes a previously created local. Pointers to the local's
    /// storage will be invalidated.
    void deleteLocal(const ValueSymbol* symbol);

    /// The current position of an array method iterator that is active during
    /// evaluation, which is needed if the iterator's index method is called.
    /// These are owned by the array method being evaluated and are linked
    /// together to avoid any allocations, since the index method is rarely used.
    struct ActiveIterator {
        /// The iterator variable.
        const ValueSymbol& symbol;

        /// The offset of the current element within the array or queue.
        uint64_t offset = 0;

        /// The key of the current element, if iterating an associative array.
        const ConstantValue* key = nullptr;

        /// The previously active iterator, if any.
        const ActiveIterator* prev = nullptr;

        explicit ActiveIterator(const ValueSymbol& symbol) : symbol(symbol) {}
    };

    /// Marks the given iterator as active. It must remain alive until
    /// a corresponding call to @a popIterator.
    void pushIterator(ActiveIterator& iterator) {
        iterator.prev = activeIterators;
        activeIterators = &iterator;
    }

    /// Removes the most recently pushed active iterator.
    void popIterator() {
        SLANG_ASSERT(activeIterators);
        activeIterators = activeIterators->prev;
    }

    /// Finds the active iterator for the given iterator variable,
    /// or returns nullptr if it is not active.
    const ActiveIterator* findIterator(const ValueSymbol& symbol) const;

    /// Push a new frame onto the call stack.
    [[nodiscard]] bool pushFrame(const SubroutineSymbol& subroutine, SourceLocation callLocation,
                                 LookupLocation lookupLocation);

    /// Pushes an empty frame onto the call stack. Intended for use with
    /// on-the-fly evaluation in a scripting context.
    void pushEmptyFrame();

    /// Pop the active frame from the call stack.
    void popFrame();

    /// Pushes an lvalue onto the stack for later reference during evaluation.
    /// NOTE: the lvalue storage must remain alive for as long as it remains
    /// on the eval context's lvalue stack.
    void pushLValue(LValue& lval);

    /// Pops the top of the lvalue stack (requires that the stack be non-empty).
    void popLValue();

    /// Gets the top of the lvalue stack, or nullptr if the stack is empty.
    LValue* getTopLValue() const;

    /// Records the fact that we are executing another statement. This is used to count
    /// the number of statements executed so far to detect if we've been evaluating
    /// a single constant function for too long.
    [[nodiscard]] bool step(SourceLocation loc);

    /// Gets the number of steps (statements) executed so far.
    uint32_t getSteps() const { return steps; }

    /// Records @a count steps that were executed on behalf of this context
    /// elsewhere, such as by a memoized function call. If doing so would reach
    /// the step limit, nothing is recorded and false is returned.
    [[nodiscard]] bool tryAddSteps(uint32_t count);

    /// Checks whether a computed bit count exceeds the configured constant value size limit.
    /// If the limit is exceeded, a diagnostic is issued and false is returned.
    /// Use this before allocating a large value to prevent out-of-memory crashes.
    [[nodiscard]] bool checkBitCount(uint64_t bits, SourceRange range);

    /// Checks whether the given constant value exceeds the configured maximum size limit.
    /// If the limit is exceeded, a diagnostic is issued and false is returned.
    [[nodiscard]] bool checkMaxValue(const ConstantValue& val, SourceRange range);

    /// Returns true if currently evaluating a subroutine body. A top-level
    /// expression can still have an empty frame for its own locals, such as
    /// a generate loop genvar.
    bool inFunction() const { return !stack.empty() && stack.back().subroutine; }

    /// Indicates whether the results of evaluating expressions using this context
    /// can be cached in each expression's `constant` pointer.
    bool cacheResults() const {
        return stack.empty() && !cachingPrevented && flags.has(EvalFlags::CacheResults);
    }

    /// Prevents the result of the current top-level evaluation from being cached.
    /// Used when a speculative evaluation gets a value that a required evaluation
    /// would reject.
    void preventCaching() { cachingPrevented = true; }

    /// If result caching is enabled, this method disables it and returns an
    /// object that when destructed will restore the previous caching mode.
    /// Otherwise does nothing.
    [[nodiscard]] auto disableCaching() {
        auto guard = ScopeGuard(
            [this, saved = flags.has(EvalFlags::CacheResults), pushed = stack.empty()] {
                if (pushed)
                    popFrame();

                if (saved)
                    flags |= EvalFlags::CacheResults;
                else
                    flags &= ~EvalFlags::CacheResults;
            });

        flags &= ~EvalFlags::CacheResults;
        if (stack.empty())
            pushEmptyFrame();

        return guard;
    }

    /// Gets the top of the call stack.
    const Frame& topFrame() const { return stack.back(); }

    /// Gets the frame of the outermost subroutine call, or nullptr if there isn't one.
    const Frame* outermostCallFrame() const {
        for (auto& frame : stack) {
            if (frame.subroutine)
                return &frame;
        }
        return nullptr;
    }

    /// If a disable statement has been evaluated, this returns a pointer to the
    /// block that should be disabled (presumed to be higher up in the stack).
    /// Otherwise returns nullptr.
    const Symbol* getDisableTarget() const { return disableTarget; }

    /// If a disable statement has been evaluated, this returns the source
    /// range denoting where that statement occurred. Otherwise returns an empty range.
    SourceRange getDisableRange() const { return disableRange; }

    /// Sets the target block that should be disabled, based on evaluating a
    /// disable statement. This can be set to nullptr to clear out the target
    /// once it has been found the disable is completed.
    void setDisableTarget(const Symbol* symbol, SourceRange range) {
        disableTarget = symbol;
        disableRange = range;
    }

    /// Sets the target queue value for use with unbounded '$' expressions.
    /// If set to nullptr, the target is cleared.
    void setQueueTarget(const ConstantValue* cv) { queueTarget = cv; }

    /// Gets the target queue value for use with unbounded '$' expressions.
    /// Returns nullptr if there is no queue target active.
    const ConstantValue* getQueueTarget() const { return queueTarget; }

    /// Gets the number of frames on the call stack.
    size_t getCallDepth() const { return stack.size(); }

    /// Records that the evaluation depends on something other than the functions
    /// being called and the values of their arguments, such as the evaluation flags
    /// or the location of a call site, so the result of the outermost function call
    /// can't be memoized.
    void preventMemoization() { memoizationPrevented = true; }

    /// Returns whether @a preventMemoization has been called and clears the flag.
    bool takeMemoizationPrevented() { return std::exchange(memoizationPrevented, false); }

    /// Gets the number of diagnostics currently recorded by this context.
    size_t getDiagCount() const { return diags.size() + warnings.size(); }

    /// Dumps the contents of the call stack to a string for debugging.
    std::string dumpStack() const;

    /// Gets the set of diagnostics that have been produced during constant evaluation.
    Diagnostics getAllDiagnostics() const;

    /// Records a diagnostic under the current evaluation context.
    Diagnostic& addDiag(DiagCode code, SourceLocation location);

    /// Records a diagnostic under the current evaluation context.
    Diagnostic& addDiag(DiagCode code, SourceRange range);

    /// Issues all recorded diagnostics to the associated AST context.
    void reportAllDiags();

    /// Issues only warnings to the associated AST context.
    void reportWarnings();

    /// Reports the current function call stack as notes to the given diagnostic.
    void reportStack(Diagnostic& diag) const;

private:
    void noteDiagIssued();
    void reportDiags(Diagnostics& diagSet);

    uint32_t steps = 0;
    const Symbol* disableTarget = nullptr;
    const ConstantValue* queueTarget = nullptr;
    const ActiveIterator* activeIterators = nullptr;
    SmallVector<Frame> stack;
    SmallVector<LValue*> lvalStack;
    Diagnostics diags;
    Diagnostics warnings;
    SourceRange disableRange;
    bool backtraceReported = false;
    bool memoizationPrevented = false;

    // Set when the current results must not be cached, either because a
    // speculative evaluation issued a diagnostic inside a function call
    // (see noteDiagIssued) or because preventCaching was called.
    bool cachingPrevented = false;
};

} // namespace slang::ast
