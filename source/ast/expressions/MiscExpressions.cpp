//------------------------------------------------------------------------------
// MiscExpressions.cpp
// Definitions for miscellaneous expressions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/expressions/MiscExpressions.h"

#include "slang/ast/ASTSerializer.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Bitstream.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/diagnostics/ConstEvalDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/diagnostics/StatementsDiags.h"
#include "slang/syntax/AllSyntax.h"

namespace slang::ast {

using namespace parsing;
using namespace syntax;

static constexpr bitmask<ASTFlags> DisallowedAutoVarContexts = ASTFlags::NonProcedural |
                                                               ASTFlags::StaticInitializer |
                                                               ASTFlags::NonBlockingTimingControl;

static std::string_view getNonValueName(const Symbol& symbol) {
    if (symbol.name.empty()) {
        if (symbol.kind == SymbolKind::Instance || symbol.kind == SymbolKind::CheckerInstance) {
            auto& inst = symbol.as<InstanceSymbolBase>();
            return inst.getArrayName();
        }

        auto sym = &symbol;
        while (sym->kind == SymbolKind::GenerateBlock) {
            auto& block = sym->as<GenerateBlockSymbol>();
            if (!block.getArrayIndex())
                return sym->name;

            auto scope = block.getParentScope();
            SLANG_ASSERT(scope);
            sym = &scope->asSymbol();
        }

        return sym->name;
    }
    return symbol.name;
}

// Gets an unpacked array type with the same dimensions as the given array of
// instances or interface port array, so that those dimensions can be queried.
// Returns nullptr if the symbol is not such an array.
static const Type* getInstanceArrayType(const ASTContext& context, const Symbol& symbol,
                                        SourceRange sourceRange) {
    auto& comp = context.getCompilation();
    if (symbol.kind == SymbolKind::InterfacePort) {
        auto dims = symbol.as<InterfacePortSymbol>().getDeclaredRange();
        if (!dims)
            return &comp.getErrorType();
        if (dims->empty())
            return nullptr;

        return &FixedSizeUnpackedArrayType::fromDims(comp, context, comp.getVoidType(), *dims,
                                                     sourceRange);
    }

    if (symbol.kind != SymbolKind::InstanceArray)
        return nullptr;

    // Multi-dimensional arrays are represented as nested instance arrays.
    SmallVector<ConstantRange, 4> dims;
    auto curr = &symbol;
    do {
        auto& array = curr->as<InstanceArraySymbol>();
        if (array.elements.empty()) {
            // An error has already been reported for this array.
            return &comp.getErrorType();
        }

        dims.push_back(array.range);
        curr = array.elements[0];
    } while (curr->kind == SymbolKind::InstanceArray);

    return &FixedSizeUnpackedArrayType::fromDims(comp, context, comp.getVoidType(), dims,
                                                 sourceRange);
}

Expression& ValueExpressionBase::fromSymbol(const ASTContext& context, const Symbol& symbol,
                                            const HierarchicalReference* hierRef,
                                            SourceRange sourceRange, bool constraintAllowed) {
    // Automatic variables have additional restrictions.
    bool isUnbounded = false;
    auto& comp = context.getCompilation();
    auto flags = context.flags;

    if (VariableSymbol::isKind(symbol.kind) &&
        symbol.as<VariableSymbol>().lifetime == VariableLifetime::Automatic) {

        // If this is actually a class property, check that no static methods,
        // initializers, or nested classes are accessing it.
        auto& var = symbol.as<VariableSymbol>();

        // Pattern variables and iterators that only live for the duration of a single
        // expression (e.g. array method 'with' clauses) can't outlive the evaluation
        // of the enclosing expression, so they are fine to reference in contexts
        // that otherwise disallow automatic variables.
        const bool isExprScopedTemp = var.kind == SymbolKind::PatternVar ||
                                      (var.kind == SymbolKind::Iterator &&
                                       !var.as<IteratorSymbol>().isLoopVariable);

        if (symbol.kind == SymbolKind::ClassProperty) {
            if (!Lookup::ensureAccessible(symbol, context, sourceRange))
                return badExpr(comp, nullptr);
        }
        else if (flags.has(ASTFlags::EventExpression) &&
                 symbol.kind == SymbolKind::LocalAssertionVar) {
            context.addDiag(diag::LocalVarEventExpr, sourceRange) << symbol.name;
            return badExpr(comp, nullptr);
        }
        else if (!var.flags.has(VariableFlags::RefStatic) && flags.has(DisallowedAutoVarContexts) &&
                 !isExprScopedTemp) {
            if (flags.has(ASTFlags::NonProcedural)) {
                // An automatic variable can only be in scope here in a
                // procedure, where a non-procedural event expression is the
                // clocking event of an assertion or sampled value function.
                auto code = flags.has(ASTFlags::EventExpression) ? diag::AutoInAssertionClock
                                                                 : diag::AutoFromNonProcedural;
                context.addDiag(code, sourceRange) << symbol.name;
                return badExpr(comp, nullptr);
            }
            else if (flags.has(ASTFlags::StaticInitializer)) {
                context.addDiag(diag::AutoFromStaticInit, sourceRange) << symbol.name;
                return badExpr(comp, nullptr);
            }
            else if (flags.has(ASTFlags::NonBlockingTimingControl)) {
                context.addDiag(diag::AutoFromNonBlockingTiming, sourceRange) << symbol.name;
                return badExpr(comp, nullptr);
            }
            else {
                SLANG_UNREACHABLE;
            }
        }
        else if (!flags.has(ASTFlags::AllowCoverageSampleFormal) &&
                 var.flags.has(VariableFlags::CoverageSampleFormal)) {
            context.addDiag(diag::CoverageSampleFormal, sourceRange) << symbol.name;
            return badExpr(comp, nullptr);
        }
        else if (flags.has(ASTFlags::ForkJoinAnyNone) && !var.flags.has(VariableFlags::RefStatic) &&
                 symbol.kind == SymbolKind::FormalArgument &&
                 symbol.as<FormalArgumentSymbol>().direction == ArgumentDirection::Ref) {
            // Can't refer to ref args in fork-join_any/none per LRM.
            // Some tools allow this, so the diagnostic can be downgraded.
            context.addDiag(diag::RefArgForkJoin, sourceRange) << symbol.name;
        }
    }
    else if (symbol.kind == SymbolKind::ConstraintBlock) {
        if (!symbol.as<ConstraintBlockSymbol>().flags.has(ConstraintBlockFlags::Static))
            Lookup::ensureAccessible(symbol, context, sourceRange);
    }
    else if (symbol.kind == SymbolKind::Parameter) {
        // A note on the flags check: parameters with an unbounded value are allowed
        // anywhere that an unbounded literal is allowed, *except* for queue expressions,
        // which is indicated here by the AllowUnboundedLiteralArithmetic flag.
        isUnbounded = symbol.as<ParameterSymbol>().getValue(sourceRange).isUnbounded();
        if ((!flags.has(ASTFlags::AllowUnboundedLiteral) ||
             flags.has(ASTFlags::AllowUnboundedLiteralArithmetic)) &&
            isUnbounded && !context.inUnevaluatedBranch()) {
            context.addDiag(diag::UnboundedNotAllowed, sourceRange);
            return badExpr(comp, nullptr);
        }

        if (flags.has(ASTFlags::SpecifyBlock))
            context.addDiag(diag::SpecifyBlockParam, sourceRange);
    }
    else if (symbol.kind == SymbolKind::Net) {
        auto& netType = symbol.as<NetSymbol>().netType;
        if (netType.netKind == NetType::Interconnect && !flags.has(ASTFlags::AllowInterconnect)) {
            context.addDiag(diag::InterconnectReference, sourceRange) << symbol.name;
            return badExpr(comp, nullptr);
        }

        if (netType.netKind == NetType::UserDefined && flags.has(ASTFlags::DisallowUDNT)) {
            context.addDiag(diag::GateUDNTConn, sourceRange) << symbol.name;
            return badExpr(comp, nullptr);
        }
    }
    else if (symbol.kind == SymbolKind::ClockVar && !flags.has(ASTFlags::LValue) &&
             symbol.as<ClockVarSymbol>().direction == ArgumentDirection::Out) {
        context.addDiag(diag::ClockVarOutputRead, sourceRange) << symbol.name;
        return badExpr(comp, nullptr);
    }
    else if (symbol.kind == SymbolKind::Specparam && symbol.as<SpecparamSymbol>().isPathPulse) {
        context.addDiag(diag::PathPulseInExpr, sourceRange);
        return badExpr(comp, nullptr);
    }
    else if (symbol.kind == SymbolKind::ModportPort &&
             symbol.as<ModportPortSymbol>().getType().isVoid()) {
        // A modport port declared with an empty expression doesn't connect to
        // anything [25.5.4], so there's nothing to reference.
        auto& diag = context.addDiag(diag::EmptyModportPortRef, sourceRange);
        diag << symbol.name;
        diag.addNote(diag::NoteDeclarationHere, symbol.location);
        return badExpr(comp, nullptr);
    }

    if (!symbol.isValue()) {
        if ((symbol.kind == SymbolKind::ClockingBlock && flags.has(ASTFlags::AllowClockingBlock)) ||
            (symbol.kind == SymbolKind::ConstraintBlock && constraintAllowed) ||
            ((symbol.kind == SymbolKind::Coverpoint || symbol.kind == SymbolKind::CoverCross) &&
             flags.has(ASTFlags::AllowCoverpoint))) {
            // Special case for event expressions and constraint block built-in methods.
            return *comp.emplace<ArbitrarySymbolExpression>(*context.scope, symbol,
                                                            comp.getVoidType(), hierRef,
                                                            sourceRange);
        }

        if (flags.has(ASTFlags::AllowInstanceArray)) {
            if (auto type = getInstanceArrayType(context, symbol, sourceRange)) {
                return *comp.emplace<ArbitrarySymbolExpression>(*context.scope, symbol, *type,
                                                                hierRef, sourceRange);
            }
        }

        // An UninstantiatedDef is a placeholder for an instance (module, interface, etc.)
        // that could not be elaborated, e.g. because we are in an uninstantiated module
        // context where parameter values are not known. The type is unknown in this case,
        // so return an error-typed expression without emitting an error, consistent with
        // how tryBindInterfaceRef handles the same situation.
        if (symbol.kind == SymbolKind::UninstantiatedDef) {
            return *comp.emplace<ArbitrarySymbolExpression>(*context.scope, symbol,
                                                            comp.getErrorType(), hierRef,
                                                            sourceRange);
        }

        // It's possible for the name to be empty here in cases
        // where we looked up something like a generic class type
        // and there was some error in resolving it to a real type,
        // in which case `symbol` will be the ErrorType with an empty name.
        auto name = getNonValueName(symbol);
        if (!name.empty()) {
            auto& diag = context.addDiag(diag::NotAValue, sourceRange) << name;
            diag.addNote(diag::NoteDeclarationHere, symbol.location);
        }
        return badExpr(comp, nullptr);
    }

    // chandles can't be referenced in sequence expressions
    auto& value = symbol.as<ValueSymbol>();
    if (flags.has(ASTFlags::AssertionExpr) && value.getType().isCHandle()) {
        context.addDiag(diag::CHandleInAssertion, sourceRange);
        return badExpr(comp, nullptr);
    }

    // The sampled value of a clocking block input, as used by concurrent assertions and
    // sampled value functions, requires that it be sampled with #1step [16.5.1].
    if (flags.has(ASTFlags::AssertionExpr) && symbol.kind == SymbolKind::ClockVar) {
        auto& block = symbol.getParentScope()->asSymbol().as<ClockingBlockSymbol>();
        auto skew = symbol.as<ClockVarSymbol>().inputSkew;
        if (!skew.hasValue())
            skew = block.getDefaultInputSkew();

        if (skew.hasValue() && (skew.edge != EdgeKind::None || !skew.delay ||
                                skew.delay->kind != TimingControlKind::OneStepDelay)) {
            auto& diag = context.addDiag(diag::ClockVarSkewInAssertion, sourceRange);
            diag << symbol.name;
            diag.addNote(diag::NoteDeclarationHere, symbol.location);
        }
    }

    context.noteReference(value, /* isDottedAccess */ false);

    Expression* result;
    if (hierRef && hierRef->target) {
        result = comp.emplace<HierarchicalValueExpression>(*context.scope, value, *hierRef,
                                                           sourceRange);
    }
    else {
        result = comp.emplace<NamedValueExpression>(value, sourceRange);
    }

    if (isUnbounded)
        result->type = &comp.getUnboundedType();
    return *result;
}

bool ValueExpressionBase::requireLValueImpl(const ASTContext& context, SourceLocation location,
                                            bitmask<AssignFlags> flags) const {
    if (!checkLValue(context, symbol, flags, location, sourceRange))
        return false;

    if (kind == ExpressionKind::HierarchicalValue && !context.scope->isUninstantiated()) {
        auto& ref = as<HierarchicalValueExpression>().ref;
        if (!ref.isViaIfacePort())
            context.getCompilation().noteHierarchicalAssignment(ref);
    }

    return true;
}

static bool isDeclaredInActionBlock(const Symbol& symbol) {
    auto syntax = symbol.getSyntax();
    if (!syntax)
        return true;

    for (auto node = syntax; node; node = node->parent) {
        if (node->kind == SyntaxKind::ActionBlock)
            return true;
    }
    return false;
}

bool ValueExpressionBase::checkLValue(const ASTContext& context, const ValueSymbol& symbol,
                                      bitmask<AssignFlags> flags, SourceLocation assignLoc,
                                      SourceRange varRange, bool viaOtherObject) {
    auto reportErr = [&](DiagCode code) {
        if (!assignLoc)
            assignLoc = varRange.start();

        auto& diag = context.addDiag(code, assignLoc);
        diag.addNote(diag::NoteDeclarationHere, symbol.location);
        diag << symbol.name << varRange;
        return false;
    };

    if (symbol.kind == SymbolKind::Parameter || symbol.kind == SymbolKind::EnumValue ||
        symbol.kind == SymbolKind::Specparam) {
        return reportErr(diag::CantModifyConst);
    }

    if (context.flags.has(ASTFlags::NonProcedural)) {
        // chandles can only be assigned in procedural contexts.
        if (symbol.getType().isCHandle()) {
            context.addDiag(diag::AssignToCHandle, varRange);
            return false;
        }

        if (symbol.kind == SymbolKind::Net &&
            symbol.as<NetSymbol>().netType.netKind == NetType::UWire &&
            flags.has(AssignFlags::InOutPort)) {
            context.addDiag(diag::InOutUWireConn, varRange) << symbol.name;
            return false;
        }
    }
    else {
        // Nets can't be assigned in procedural contexts.
        if (symbol.kind == SymbolKind::Net) {
            context.addDiag(diag::AssignToNet, varRange);
            return false;
        }
    }

    if (VariableSymbol::isKind(symbol.kind)) {
        auto& var = symbol.as<VariableSymbol>();
        if (var.flags.has(VariableFlags::Const)) {
            // If we are in a class constructor and this variable does not have an initializer,
            // it's ok to assign to it. For an instance constant that has to be the constructor
            // of the class that declares it, assigning the object being constructed [8.19].
            auto parent = &context.scope->asSymbol();
            while (parent->kind == SymbolKind::StatementBlock) {
                auto parentScope = parent->getParentScope();
                SLANG_ASSERT(parentScope);
                parent = &parentScope->asSymbol();
            }

            if (var.getInitializer() || parent->kind != SymbolKind::Subroutine ||
                (parent->as<SubroutineSymbol>().flags & MethodFlags::Constructor) == 0 ||
                (var.kind == SymbolKind::ClassProperty &&
                 (viaOtherObject || var.getParentScope() != parent->getParentScope()))) {
                return reportErr(diag::AssignmentToConstVar);
            }
        }

        if (var.flags.has(VariableFlags::CheckerFreeVariable) &&
            !flags.has(AssignFlags::NonBlocking)) {
            return reportErr(diag::BlockingAssignToFreeVar);
        }

        if (flags.has(AssignFlags::NonBlocking) && var.lifetime == VariableLifetime::Automatic &&
            var.kind != SymbolKind::ClassProperty && !var.flags.has(VariableFlags::RefStatic)) {
            return reportErr(diag::NonblockingAssignmentToAuto);
        }

        // Automatic values used in the action block of a procedural concurrent
        // assertion behave as inputs that shall not be modified [16.14.6.1].
        // Variables declared within the action block itself are fine.
        if (context.flags.has(ASTFlags::AssertActionBlockInputs) &&
            var.lifetime == VariableLifetime::Automatic && var.kind != SymbolKind::ClassProperty &&
            !isDeclaredInActionBlock(var)) {
            return reportErr(diag::AutoVarModifiedInActionBlock);
        }

        if (var.kind == SymbolKind::ClockVar) {
            if (flags.has(AssignFlags::InConcat))
                reportErr(diag::ClockVarAssignConcat);

            auto& cv = var.as<ClockVarSymbol>();
            if (cv.direction == ArgumentDirection::In)
                return reportErr(diag::WriteToInputClockVar);

            if (!flags.has(AssignFlags::NonBlocking))
                return reportErr(diag::ClockVarSyncDrive);
        }

        if (flags.has(AssignFlags::InOutPort))
            return reportErr(diag::InOutVarPortConn);
    }
    else if (symbol.kind == SymbolKind::ModportPort) {
        auto& modportPort = symbol.as<ModportPortSymbol>();
        if (modportPort.direction == ArgumentDirection::In)
            return reportErr(diag::InputPortAssign);

        if (auto expr = modportPort.getConnectionExpr()) {
            // The assignment is actually to the underlying connection expression,
            // so redirect it there.
            return expr->requireLValue(context, assignLoc, flags);
        }
    }

    return true;
}

std::optional<bitwidth_t> ValueExpressionBase::getEffectiveWidthImpl() const {
    switch (symbol.kind) {
        case SymbolKind::Parameter:
            return symbol.as<ParameterSymbol>().getValue(sourceRange).getEffectiveWidth();
        case SymbolKind::EnumValue:
            return symbol.as<EnumValueSymbol>().getValue(sourceRange).getEffectiveWidth();
        case SymbolKind::Specparam:
            return symbol.as<SpecparamSymbol>().getValue(sourceRange).getEffectiveWidth();
        default:
            return type->getBitWidth();
    }
}

bool ValueExpressionBase::checkConstantBase(EvalContext& context) const {
    // Class types (and covergroups and virtual interfaces) are disallowed in
    // constant expressions. Note that I don't see anything in the spec that
    // would explicitly disallow them, but literally every tool issues an error
    // so for now we will follow suit.
    switch (type->getCanonicalType().kind) {
        case SymbolKind::ClassType:
            context.addDiag(diag::ConstEvalClassType, sourceRange);
            return false;
        case SymbolKind::CovergroupType:
            context.addDiag(diag::ConstEvalCovergroupType, sourceRange);
            return false;
        case SymbolKind::VirtualInterfaceType:
            context.addDiag(diag::ConstEvalVifType, sourceRange);
            return false;
        default:
            break;
    }

    if (symbol.kind == SymbolKind::Specparam) {
        if (!context.flags.has(EvalFlags::SpecparamsAllowed)) {
            context.addDiag(diag::SpecparamInConstant, sourceRange);
            return false;
        }

        // Without the flag this would have failed; see CallExpression::canMemoize.
        context.preventMemoization();
    }

    return true;
}

void ValueExpressionBase::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("symbol", symbol);
}

ConstantValue NamedValueExpression::evalImpl(EvalContext& context) const {
    ConstantValue storage;
    auto& result = evalRef(context, storage);
    if (&result == &storage)
        return storage;
    return result;
}

const ConstantValue& NamedValueExpression::evalRef(EvalContext& context,
                                                   ConstantValue& storage) const {
    if (!checkConstant(context))
        return ConstantValue::Invalid;

    switch (symbol.kind) {
        case SymbolKind::Parameter: {
            auto& v = symbol.as<ParameterSymbol>().getValue(sourceRange);
            if (v.isUnbounded()) {
                if (auto target = context.getQueueTarget()) {
                    int32_t size = (int32_t)target->queue()->size();
                    storage = SVInt(32, uint64_t(size - 1), true);
                    return storage;
                }
            }
            return v;
        }
        case SymbolKind::EnumValue:
            return symbol.as<EnumValueSymbol>().getValue(sourceRange);
        case SymbolKind::Specparam:
            return symbol.as<SpecparamSymbol>().getValue(sourceRange);
        default:
            if (auto v = context.findLocal(&symbol))
                return *v;
            break;
    }

    // If we reach this point, the variable was not found, which should mean that
    // it's not actually constant.
    reportNonConstVariable(context);
    return ConstantValue::Invalid;
}

LValue NamedValueExpression::evalLValueImpl(EvalContext& context) const {
    if (!checkConstant(context))
        return nullptr;

    auto cv = context.findLocal(&symbol);
    if (!cv) {
        reportNonConstVariable(context);
        return nullptr;
    }

    return LValue(*cv);
}

void NamedValueExpression::reportNonConstVariable(EvalContext& context) const {
    // Symbols without a name are the result of a parse error,
    // which has already been reported.
    if (symbol.name.empty())
        return;

    auto& diag = context.addDiag(diag::ConstEvalNonConstVariable, sourceRange) << symbol.name;
    diag.addNote(diag::NoteDeclarationHere, symbol.location);
}

bool NamedValueExpression::isEquivalentImpl(const NamedValueExpression& rhs) const {
    return &symbol == &rhs.symbol;
}

bool NamedValueExpression::checkConstant(EvalContext& context) const {
    if (context.flags.has(EvalFlags::IsScript))
        return true;

    if (!checkConstantBase(context))
        return false;

    if (!context.inFunction())
        return true;

    const EvalContext::Frame& frame = context.topFrame();
    const SubroutineSymbol* subroutine = frame.subroutine;
    if (!subroutine)
        return true;

    // Constant functions have a bunch of additional restrictions. See [13.4.4]:
    // - All parameter values used within the function shall be defined before the use of
    //   the invoking constant function call.
    // - All identifiers that are not parameters or functions shall be declared locally to
    //   the current function.
    if (symbol.kind != SymbolKind::Parameter && symbol.kind != SymbolKind::EnumValue) {
        const Scope* scope = symbol.getParentScope();
        while (scope && scope != subroutine)
            scope = scope->asSymbol().getParentScope();

        if (scope != subroutine) {
            auto& diag = context.addDiag(diag::ConstEvalFunctionIdentifiersMustBeLocal,
                                         sourceRange);
            diag.addNote(diag::NoteDeclarationHere, symbol.location);
            return false;
        }
    }
    else {
        // Check whether the referenced parameter is declared prior to the invocation
        // of the constant function. If the two locations are not in the same compilation
        // unit, assume that it's ok. Also if the reference is via a package import
        // that's fine too.
        //
        // For the outermost call this makes the evaluation depend on where the function
        // was called from, which affects memoization (see CallExpression::canMemoize).
        if (context.getCallDepth() == 1 && !symbol.getDeclaringPackage())
            context.preventMemoization();

        auto compare = symbol.isDeclaredBefore(frame.lookupLocation);
        if (!compare.value_or(true)) {
            auto scope = symbol.getParentScope();
            if (!scope || scope->asSymbol().kind != SymbolKind::Package ||
                scope == frame.lookupLocation.getScope()) {

                auto& diag = context.addDiag(diag::ConstEvalIdUsedInCEBeforeDecl, sourceRange)
                             << symbol.name;
                diag.addNote(diag::NoteDeclarationHere, symbol.location);
                return false;
            }
        }
    }

    return true;
}

HierarchicalValueExpression::HierarchicalValueExpression(const ValueSymbol& symbol,
                                                         const HierarchicalReference& ref,
                                                         SourceRange sourceRange) :
    ValueExpressionBase(ExpressionKind::HierarchicalValue, symbol, sourceRange), ref(ref) {
    SLANG_ASSERT(ref.target == &symbol);
    this->ref.expr = this;
}

HierarchicalValueExpression::HierarchicalValueExpression(const Scope& scope,
                                                         const ValueSymbol& symbol,
                                                         const HierarchicalReference& ref,
                                                         SourceRange sourceRange) :
    HierarchicalValueExpression(symbol, ref, sourceRange) {
    if (this->ref.isUpward())
        scope.getCompilation().noteUpwardReference(scope, this->ref);
}

ConstantValue HierarchicalValueExpression::evalImpl(EvalContext& context) const {
    if (!ref.isViaIfacePort() &&
        !context.getCompilation().hasFlag(CompilationFlags::AllowHierarchicalConst) &&
        !context.astCtx.flags.has(ASTFlags::ConfigParam)) {
        context.addDiag(diag::ConstEvalHierarchicalName, sourceRange) << symbol.name;
        return nullptr;
    }

    if (!checkConstantBase(context))
        return nullptr;

    switch (symbol.kind) {
        case SymbolKind::Parameter: {
            auto v = symbol.as<ParameterSymbol>().getValue(sourceRange);
            if (v.isUnbounded()) {
                if (auto target = context.getQueueTarget()) {
                    int32_t size = (int32_t)target->queue()->size();
                    return SVInt(32, uint64_t(size - 1), true);
                }
            }
            return v;
        }
        case SymbolKind::EnumValue:
            return symbol.as<EnumValueSymbol>().getValue(sourceRange);
        case SymbolKind::Specparam:
            return symbol.as<SpecparamSymbol>().getValue(sourceRange);
        default:
            context.addDiag(diag::ConstEvalHierarchicalName, sourceRange) << symbol.name;
            return nullptr;
    }
}

bool HierarchicalValueExpression::isEquivalentImpl(const HierarchicalValueExpression& rhs) const {
    // We say two hierarchical value expressions are equivalent if they refer to the same symbol,
    // even if their hierarchical paths differ.
    return &symbol == &rhs.symbol;
}

Expression& DataTypeExpression::fromSyntax(Compilation& compilation, const DataTypeSyntax& syntax,
                                           const ASTContext& context) {
    const Type& type = compilation.getType(syntax, context);
    if (syntax.kind == SyntaxKind::TypeReference &&
        context.flags.has(ASTFlags::AllowTypeReferences)) {
        return *compilation.emplace<TypeReferenceExpression>(compilation.getTypeRefType(), type,
                                                             syntax.sourceRange());
    }

    if (!context.flags.has(ASTFlags::AllowDataType)) {
        context.addDiag(diag::ExpectedExpression, syntax.sourceRange());
        return badExpr(compilation, nullptr);
    }

    return *compilation.emplace<DataTypeExpression>(type, syntax.sourceRange());
}

bool TypeReferenceExpression::isEquivalentImpl(const TypeReferenceExpression& rhs) const {
    return targetType.isMatching(rhs.targetType);
}

void TypeReferenceExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.write("targetType", targetType);
}

ArbitrarySymbolExpression::ArbitrarySymbolExpression(const Scope& scope, const Symbol& symbol,
                                                     const Type& type,
                                                     const HierarchicalReference* hierRef,
                                                     SourceRange sourceRange) :
    Expression(ExpressionKind::ArbitrarySymbol, type, sourceRange), symbol(&symbol) {

    if (hierRef && hierRef->target) {
        this->hierRef = *hierRef;
        this->hierRef.expr = this;

        if (this->hierRef.isUpward())
            scope.getCompilation().noteUpwardReference(scope, this->hierRef);
    }
}

Expression& ArbitrarySymbolExpression::fromSyntax(Compilation& comp, const NameSyntax& syntax,
                                                  const ASTContext& context,
                                                  bitmask<LookupFlags> extraLookupFlags) {
    LookupResult result;
    Lookup::name(syntax, context,
                 LookupFlags::ForceHierarchical | LookupFlags::NoSelectors | extraLookupFlags,
                 result);
    result.reportDiags(context);

    const Symbol* symbol = result.found;
    if (!symbol)
        return badExpr(comp, nullptr);

    comp.noteReference(*symbol, context.flags.has(ASTFlags::LValue));

    auto hierRef = HierarchicalReference::fromLookup(comp, result);
    return *comp.emplace<ArbitrarySymbolExpression>(*context.scope, *symbol, comp.getVoidType(),
                                                    &hierRef, syntax.sourceRange());
}

bool ArbitrarySymbolExpression::isEquivalentImpl(const ArbitrarySymbolExpression& rhs) const {
    return symbol == rhs.symbol;
}

void ArbitrarySymbolExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("symbol", *symbol);
}

ConstantValue LValueReferenceExpression::evalImpl(EvalContext& context) const {
    auto lvalue = context.getTopLValue();
    if (!lvalue)
        return nullptr;

    return lvalue->load();
}

// Binds an event expression that is used only to tell a system function or an
// assertion which clock to use. It doesn't actually pass any time, so usage inside
// of an always_comb shouldn't report an error about that; clear out the context's
// procedure to avoid it.
static TimingControl& bindClockingEvent(const PropertyExprSyntax& syntax,
                                        const ASTContext& argContext) {
    ASTContext context(argContext);
    context.clearSymbolCtx();
    context.flags |= ASTFlags::NonProcedural;
    return TimingControl::bind(syntax, context);
}

Expression& ClockingEventExpression::fromSyntax(const ClockingPropertyExprSyntax& syntax,
                                                const ASTContext& argContext) {
    // Clocking event expressions are only used in special system function calls,
    // where they don't actually pass any time but instead tell the function which
    // clock to use. We don't want usage inside of an always_comb to report an error
    // about passing time, so clear out the context's procedure to avoid that.
    ASTContext context(argContext);
    context.clearSymbolCtx();
    context.flags |= ASTFlags::NonProcedural;

    auto& comp = context.getCompilation();
    auto& timing = TimingControl::bind(*syntax.event, context);

    if (syntax.expr)
        context.addDiag(diag::UnexpectedClockingExpr, syntax.expr->sourceRange());

    return *comp.emplace<ClockingEventExpression>(comp.getVoidType(), timing, syntax.sourceRange());
}

bool ClockingEventExpression::isEquivalentImpl(const ClockingEventExpression& rhs) const {
    return timingControl.isEquivalentTo(rhs.timingControl);
}

void ClockingEventExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.write("timingControl", timingControl);
}

static std::tuple<const SequenceExprSyntax*, const ExpressionSyntax*> decomposePropExpr(
    const PropertyExprSyntax& propExpr) {

    const SequenceExprSyntax* seqExpr = nullptr;
    const ExpressionSyntax* regExpr = nullptr;
    if (propExpr.kind == SyntaxKind::SimplePropertyExpr) {
        seqExpr = propExpr.as<SimplePropertyExprSyntax>().expr;
        if (seqExpr->kind == SyntaxKind::SimpleSequenceExpr) {
            auto& simpSeq = seqExpr->as<SimpleSequenceExprSyntax>();
            if (!simpSeq.repetition)
                regExpr = simpSeq.expr;
        }
    }

    return {seqExpr, regExpr};
}

bool AssertionInstanceExpression::checkAssertionArg(const PropertyExprSyntax& propExpr,
                                                    const AssertionPortSymbol& formal,
                                                    const ASTContext& context, ActualArg& result,
                                                    bool isRecursiveProp) {
    auto [seqExpr, regExpr] = decomposePropExpr(propExpr);

    ASTContext ctx = context;
    if (isRecursiveProp && !formal.isLocalVar()) {
        // For every recursive instance of property q in the declaration of property p,
        // each actual argument expression e of the instance must satisfy at least one
        // of the following conditions:
        // 1. e is itself a formal argument of p.
        // 2. No formal argument of p appears in e.
        // 3. e is bound to a local variable formal argument of q.
        if (!regExpr)
            ctx.flags |= ASTFlags::RecursivePropertyArg;
        else {
            auto expr = regExpr;
            while (expr->kind == SyntaxKind::ParenthesizedExpression)
                expr = expr->as<ParenthesizedExpressionSyntax>().expression;

            // This check filters out cases where the entire argument is a formal argument.
            if (expr->kind != SyntaxKind::IdentifierName)
                ctx.flags |= ASTFlags::RecursivePropertyArg;
        }
    }

    auto& type = formal.declaredType.getType();
    switch (type.getCanonicalType().kind) {
        case SymbolKind::UntypedType:
            // Untyped formals allow everything. Bind here just so we notice things like
            // name resolution errors even if the argument ends up being unused in the
            // body of the sequence / property.
            if (regExpr) {
                auto& bound = Expression::bind(*regExpr, ctx, ASTFlags::AllowUnboundedLiteral);
                result = &bound;
                return !bound.bad();
            }
            else {
                ctx.flags |= ASTFlags::AssertionInstanceArgCheck;
                auto& bound = AssertionExpr::bind(propExpr, ctx, /* allowDisable */ false,
                                                  AssertionExpr::NondegeneracyRequirement::None);
                result = &bound;
                return !bound.bad();
            }
        case SymbolKind::SequenceType: {
            if (!seqExpr) {
                ctx.addDiag(diag::AssertionArgTypeSequence, propExpr.sourceRange());
                return false;
            }

            auto& bound = AssertionExpr::bind(*seqExpr, ctx);
            if (bound.bad())
                return false;

            bound.requireSequence(ctx);
            result = &bound;
            return true;
        }
        case SymbolKind::PropertyType: {
            auto& bound = AssertionExpr::bind(propExpr, ctx);
            result = &bound;
            return !bound.bad();
        }
        case SymbolKind::EventType: {
            auto& bound = bindClockingEvent(propExpr, ctx);
            result = &bound;
            return !bound.bad();
        }
        case SymbolKind::ErrorType:
            return false;
        default:
            break;
    }

    // For all other types, we need a normal expression that is cast compatible
    // with the target type, which includes types that can be bit-stream cast [6.22.4].
    if (!regExpr) {
        ctx.addDiag(diag::AssertionArgNeedsRegExpr, propExpr.sourceRange()) << type;
        return false;
    }

    auto& bound = Expression::bind(*regExpr, ctx);
    if (bound.bad())
        return false;

    if (!type.isCastCompatible(*bound.type)) {
        if (!type.isBitstreamCastable(*bound.type)) {
            ctx.addDiag(diag::AssertionArgTypeMismatch, propExpr.sourceRange())
                << *bound.type << type;
            return false;
        }

        if (!Bitstream::checkClassAccess(type, ctx, propExpr.sourceRange()) ||
            !Bitstream::checkClassAccess(bound, ctx)) {
            return false;
        }
    }

    auto formalParent = formal.getParentScope();
    SLANG_ASSERT(formalParent);

    // Local var formals that are output or inout must bind only to another local var.
    if ((formal.direction == ArgumentDirection::InOut ||
         formal.direction == ArgumentDirection::Out) &&
        formalParent->asSymbol().kind != SymbolKind::Checker) {
        auto sym = bound.getSymbolReference();
        if (!sym || sym->kind != SymbolKind::LocalAssertionVar) {
            ctx.addDiag(diag::AssertionOutputLocalVar, bound.sourceRange);
            return false;
        }
    }

    result = &bound;
    return true;
}

static const AssertionExpr& bindAssertionBody(
    const Symbol& symbol, const SyntaxNode& syntax, const ASTContext& parentContext,
    SourceLocation outputLocalVarArgLoc, AssertionInstanceDetails& instance,
    SmallVectorBase<const LocalAssertionVarSymbol*>& localVars) {

    // Enums declared in the body can depend on the arguments and local variables
    // of this instance, so they get declared just for this instance.
    ASTContext context = parentContext;
    auto addEnums = [&](const SyntaxNode& node) { context.addTemporaryEnums(node); };

    auto createLocals = [&](auto& syntaxType, std::span<const AssertionPortSymbol* const> ports) {
        auto& scope = symbol.as<Scope>();
        for (auto varSyntax : syntaxType.variables) {
            addEnums(*varSyntax->type);

            SmallVector<const LocalAssertionVarSymbol*> vars;
            LocalAssertionVarSymbol::fromSyntax(*parentContext.scope, *varSyntax, vars);
            for (auto var : vars) {
                addEnums(*var->getSyntax());
                var->getDeclaredType()->forceResolveAt(context);
                if (!var->name.empty()) {
                    auto [it, inserted] = instance.localVars.emplace(var->name, var);
                    if (inserted) {
                        localVars.push_back(var);

                        // If value successfully inserted then check LRM 16.10 section restriction:
                        // "It's illegal to declare a local variable if it is a formal argument of
                        // a sequence declaration."
                        if (auto other = scope.find(var->name))
                            context.scope->reportNameConflict(*var, *other);
                    }
                    else {
                        context.scope->reportNameConflict(*var, *it->second);
                    }
                }
            }
        }

        // Local variable formal args act as if they were local variable declarations,
        // rather than going through the usual argument substitution process.
        for (auto formal : ports) {
            if (formal->isLocalVar()) {
                auto& var = LocalAssertionVarSymbol::fromPort(*context.scope, *formal);
                instance.localVars.emplace(var.name, &var);
                localVars.push_back(&var);
            }
        }
    };

    if (symbol.kind == SymbolKind::Sequence) {
        auto& sds = syntax.as<SequenceDeclarationSyntax>();
        createLocals(sds, symbol.as<SequenceSymbol>().ports);
        addEnums(*sds.seqExpr);

        auto& result = AssertionExpr::bind(*sds.seqExpr, context);
        result.requireSequence(context);

        if (outputLocalVarArgLoc &&
            result.checkNondegeneracy().status.has(NondegeneracyStatus::AdmitsEmpty)) {
            auto& diag = context.addDiag(diag::LocalVarOutputEmptyMatch,
                                         sds.seqExpr->sourceRange());
            diag << symbol.name;
            diag.addNote(diag::NoteDeclarationHere, outputLocalVarArgLoc);
        }

        return result;
    }
    else {
        auto& pds = syntax.as<PropertyDeclarationSyntax>();
        createLocals(pds, symbol.as<PropertySymbol>().ports);
        addEnums(*pds.propertySpec);
        return AssertionExpr::bind(*pds.propertySpec, context);
    }
}

static bool isEquivalentArg(const AssertionInstanceExpression::ActualArg& lhs,
                            const AssertionInstanceExpression::ActualArg& rhs) {
    return std::visit(
        [](auto&& la, auto&& ra) {
            if constexpr (std::is_same_v<decltype(la), decltype(ra)>) {
                return la->isEquivalentTo(*ra);
            }
            else {
                return false;
            }
        },
        lhs, rhs);
}

// Two instances of a property invoke it the same way when they pass equivalent
// actuals to every formal that is not a local variable. A local variable formal
// takes a value instead, which can change from one step of a recursion to the next.
static bool isSameInvocation(const AssertionInstanceDetails& lhs,
                             const AssertionInstanceDetails& rhs) {
    auto nonlocal = std::views::filter([](auto& arg) { return !std::get<0>(arg)->isLocalVar(); });
    return std::ranges::equal(lhs.arguments | nonlocal, rhs.arguments | nonlocal,
                              [](auto& a, auto& b) {
                                  return std::get<0>(a) == std::get<0>(b) &&
                                         isEquivalentArg(std::get<1>(a), std::get<1>(b));
                              });
}

Expression& AssertionInstanceExpression::fromLookup(const Symbol& symbol,
                                                    const InvocationExpressionSyntax* syntax,
                                                    SourceRange range,
                                                    const ASTContext& parentContext) {
    auto& comp = parentContext.getCompilation();
    const Type* type;
    const Scope* symbolScope;
    std::span<const AssertionPortSymbol* const> formalPorts;

    comp.noteReference(symbol);
    switch (symbol.kind) {
        case SymbolKind::Sequence: {
            auto& seq = symbol.as<SequenceSymbol>();
            type = &comp.getType(SyntaxKind::SequenceType);
            formalPorts = seq.ports;
            symbolScope = &seq;
            break;
        }
        case SymbolKind::Property: {
            auto& prop = symbol.as<PropertySymbol>();
            type = &comp.getType(SyntaxKind::PropertyType);
            formalPorts = prop.ports;
            symbolScope = &prop;
            break;
        }
        case SymbolKind::LetDecl: {
            auto& let = symbol.as<LetDeclSymbol>();
            type = &comp.getVoidType();
            formalPorts = let.ports;
            symbolScope = &let;
            break;
        }
        default:
            SLANG_UNREACHABLE;
    }

    SmallVector<const SyntaxNode*> orderedArgs;
    NamedArgMap namedArgs;
    if (syntax && syntax->arguments) {
        if (!collectArgs(parentContext, *syntax->arguments, orderedArgs, namedArgs))
            return badExpr(comp, nullptr);
    }

    ASTContext context = parentContext;
    context.tryFillAssertionDetails();

    AssertionInstanceDetails instance;
    instance.symbol = &symbol;
    instance.prevContext = &context;
    instance.instanceLoc = range.start();

    // Check for recursive instantiation. This is illegal for sequences, and allowed in
    // some forms for properties.
    SmallVector<const AssertionInstanceDetails*> recursiveExpansions;
    auto currInst = context.assertionInstance;
    while (currInst) {
        if (currInst->symbol == &symbol) {
            if (symbol.kind == SymbolKind::Sequence) {
                context.addDiag(diag::RecursiveSequence, range) << symbol.name;
                return badExpr(comp, nullptr);
            }
            else if (symbol.kind == SymbolKind::LetDecl) {
                context.addDiag(diag::RecursiveLet, range) << symbol.name;
                return badExpr(comp, nullptr);
            }

            // A default argument that instantiates its own property would bind
            // that same default again, and so on forever. Its arguments aren't
            // known yet, so stop with a placeholder that has no arguments.
            if (currInst->isBindingArgs) {
                auto& body = *comp.emplace<InvalidAssertionExpr>(nullptr);
                return *comp.emplace<AssertionInstanceExpression>(*type, symbol, body,
                                                                  /* isRecursiveProperty */ true,
                                                                  range);
            }

            // Properties are allowed to be recursive, but we should avoid trying
            // to expand them because that will continue forever. Instead, we want
            // to expand one time for each unique invocation of the property and when
            // we encounter it again we should mark a placeholder and stop the recursion
            // once its arguments are bound, since they are what the next step of the
            // recursion is evaluated with.
            if (currInst->isRecursive)
                recursiveExpansions.push_back(currInst);
            instance.isRecursive = true;
        }

        // For argument expansions, continue the walk from the context where the actual
        // argument was written. If it was written outside of any instance then there
        // is nothing further to check.
        if (currInst->argExpansionLoc)
            currInst = currInst->argDetails;
        else {
            SLANG_ASSERT(currInst->prevContext);
            currInst = currInst->prevContext->assertionInstance;
        }
    }

    // Now map all arguments to their formal ports.
    bool bad = false;
    uint32_t orderedIndex = 0;
    SourceLocation outputLocalVarArgLoc;
    SmallVector<std::tuple<const AssertionPortSymbol*, ActualArg>, 4> actualArgs;

    instance.isBindingArgs = true;
    for (auto formal : formalPorts) {
        const ASTContext* argCtx = &context;
        const PropertyExprSyntax* expr = nullptr;
        std::optional<ASTContext> defValCtx;

        auto setDefault = [&] {
            expr = formal->defaultValueSyntax;
            defValCtx.emplace(*symbolScope, LookupLocation::after(*formal));
            defValCtx->assertionInstance = &instance;
            defValCtx->flags |= ASTFlags::AssertionDefaultArg;
            argCtx = &defValCtx.value();
        };

        if (orderedIndex < orderedArgs.size()) {
            auto arg = orderedArgs[orderedIndex++];
            if (arg->kind == SyntaxKind::EmptyArgument) {
                // Empty arguments are allowed as long as a default is provided.
                setDefault();
                if (!expr && !formal->name.empty())
                    context.addDiag(diag::ArgCannotBeEmpty, arg->sourceRange()) << formal->name;
            }
            else {
                expr = &arg->as<PropertyExprSyntax>();
            }

            // Make sure there isn't also a named value for this argument.
            if (auto it = namedArgs.find(formal->name); it != namedArgs.end()) {
                auto& diag = context.addDiag(diag::DuplicateArgAssignment,
                                             it->second.first->name.location());
                diag << formal->name;
                diag.addNote(diag::NotePreviousUsage, arg->getFirstToken().location());
                it->second.second = true;
                bad = true;
            }
        }
        else if (auto it = namedArgs.find(formal->name); it != namedArgs.end()) {
            // Mark this argument as used so that we can later detect if
            // any were unused.
            it->second.second = true;

            expr = it->second.first->expr;
            if (!expr) {
                // Empty arguments are allowed as long as a default is provided.
                setDefault();
                if (!expr && !formal->name.empty()) {
                    context.addDiag(diag::ArgCannotBeEmpty, it->second.first->sourceRange())
                        << formal->name;
                }
            }
        }
        else {
            setDefault();
            if (!expr) {
                if (namedArgs.empty()) {
                    auto& diag = context.addDiag(diag::TooFewArguments, range);
                    diag << symbol.name;
                    diag << formalPorts.size() << orderedArgs.size();
                    bad = true;
                    break;
                }
                else if (!formal->name.empty()) {
                    context.addDiag(diag::UnconnectedArg, range) << formal->name;
                }
            }
        }

        if (!expr) {
            bad = true;
            continue;
        }

        // Map the expression to the port symbol; this will be looked up later
        // when we encounter uses in the sequence / property body.
        instance.argumentMap.emplace(formal, std::make_tuple(expr, *argCtx));

        // Do type checking for all arguments now, even though the actuals will remain as
        // syntax nodes and be rebound when we actually encounter uses of them in the body.
        // This is because the arguments might not actually be used anywhere in the body,
        // so the only place to detect mismatches is here, but we can't save the bound
        // form because assertion item arguments are replaced as-is for each usage.
        ActualArg arg;
        if (!checkAssertionArg(*expr, *formal, *argCtx, arg, instance.isRecursive))
            bad = true;
        else
            actualArgs.push_back({formal, arg});

        if (!outputLocalVarArgLoc && (formal->direction == ArgumentDirection::InOut ||
                                      formal->direction == ArgumentDirection::Out)) {
            outputLocalVarArgLoc = formal->location;
        }
    }
    instance.isBindingArgs = false;

    // Make sure there weren't too many ordered arguments provided.
    if (orderedIndex < orderedArgs.size()) {
        auto& diag = context.addDiag(diag::TooManyArguments, range);
        diag << symbol.name;
        diag << formalPorts.size();
        diag << orderedArgs.size();
        bad = true;
    }

    for (auto& pair : namedArgs) {
        // We marked all the args that we used, so anything left over is an arg assignment
        // for a non-existent arg.
        if (!pair.second.second) {
            auto& diag = context.addDiag(diag::ArgDoesNotExist, pair.second.first->name.location());
            diag << pair.second.first->name.valueText();
            diag << symbol.name;
            bad = true;
        }
    }

    // A recursive instance that passes its formals on in a new order, as in
    // p(a, b, c) calling p(b, c, a), is expanded until it repeats a recursive
    // expansion enclosing it. An instance may never repeat one, since an actual
    // can read a local variable and each expansion declares its own, so the depth
    // is limited as well.
    instance.arguments = actualArgs.copy(comp);
    bool isPlaceholder = std::ranges::any_of(recursiveExpansions, [&](auto expansion) {
        return bad || isSameInvocation(*expansion, instance);
    });
    if (recursiveExpansions.size() >= comp.getOptions().maxRecursivePropertyExpansion)
        isPlaceholder = true;

    if (isPlaceholder) {
        auto& body = *comp.emplace<InvalidAssertionExpr>(nullptr);
        auto result = comp.emplace<AssertionInstanceExpression>(*type, symbol, body,
                                                                /* isRecursiveProperty */ true,
                                                                range);
        result->arguments = instance.arguments;
        if (bad)
            return badExpr(comp, result);
        return *result;
    }

    ASTContext bodyContext(*symbolScope, LookupLocation::max);
    bodyContext.assertionInstance = &instance;

    // Propagate previously determined time advance specs and negation operators
    if (context.flags.has(ASTFlags::PropertyTimeAdvance))
        bodyContext.flags |= ASTFlags::PropertyTimeAdvance;
    if (context.flags.has(ASTFlags::PropertyNegation))
        bodyContext.flags |= ASTFlags::PropertyNegation;

    // Let declarations expand directly to an expression.
    if (symbol.kind == SymbolKind::LetDecl) {
        // Don't expand the body if any arguments were invalid, since
        // their uses would be rebound with an invalid conversion.
        if (bad)
            return badExpr(comp, nullptr);
        return create(comp, *symbol.as<LetDeclSymbol>().exprSyntax, bodyContext);
    }

    // Now instantiate by creating the assertion expression of the sequence / property body.
    auto bodySyntax = symbol.getSyntax();
    SLANG_ASSERT(bodySyntax);

    SmallVector<const LocalAssertionVarSymbol*> localVars;
    auto& body = bindAssertionBody(symbol, *bodySyntax, bodyContext, outputLocalVarArgLoc, instance,
                                   localVars);

    auto result = comp.emplace<AssertionInstanceExpression>(*type, symbol, body,
                                                            /* isRecursiveProperty */ false, range);
    result->arguments = instance.arguments;
    result->localVars = localVars.copy(comp);

    if (instance.isRecursive) {
        if (!context.flags.has(ASTFlags::PropertyTimeAdvance))
            context.addDiag(diag::RecursivePropTimeAdvance, range);
        else if (context.flags.has(ASTFlags::PropertyNegation))
            context.addDiag(diag::RecursivePropNegation, range);
    }

    if (bad || body.bad())
        return badExpr(comp, result);

    return *result;
}

Expression& AssertionInstanceExpression::makeDefault(const Symbol& symbol) {
    auto parentScope = symbol.getParentScope();
    SLANG_ASSERT(parentScope);

    ASTContext context(*parentScope, LookupLocation::before(symbol));
    auto& comp = context.getCompilation();
    const Type* type;
    const Scope* symbolScope;
    std::span<const AssertionPortSymbol* const> formalPorts;

    switch (symbol.kind) {
        case SymbolKind::Sequence: {
            auto& seq = symbol.as<SequenceSymbol>();
            type = &comp.getType(SyntaxKind::SequenceType);
            formalPorts = seq.ports;
            symbolScope = &seq;
            break;
        }
        case SymbolKind::Property: {
            auto& prop = symbol.as<PropertySymbol>();
            type = &comp.getType(SyntaxKind::PropertyType);
            formalPorts = prop.ports;
            symbolScope = &prop;
            break;
        }
        case SymbolKind::LetDecl: {
            auto& let = symbol.as<LetDeclSymbol>();
            type = &comp.getVoidType();
            formalPorts = let.ports;
            symbolScope = &let;
            break;
        }
        default:
            SLANG_UNREACHABLE;
    }

    AssertionInstanceDetails instance;
    instance.symbol = &symbol;
    instance.prevContext = &context;
    instance.instanceLoc = symbol.location;
    instance.isDefault = true;

    // Every formal gets a placeholder entry, even if it has a default value, since
    // an instance can override the default. Placeholders bind as invalid expressions,
    // which suppresses errors in anything that depends on them, so the body only
    // reports problems that hold for every instance. Default values are still
    // checked on their own here; while that happens the formal maps to its
    // own default so that self references are detected as recursive.
    SourceLocation outputLocalVarArgLoc;
    for (auto formal : formalPorts) {
        if (auto expr = formal->defaultValueSyntax) {
            ASTContext ctx(*symbolScope, LookupLocation::after(*formal));
            ctx.assertionInstance = &instance;
            ctx.flags |= ASTFlags::AssertionDefaultArg;

            auto [it, _] = instance.argumentMap.emplace(formal, std::make_tuple(expr, ctx));

            ActualArg arg;
            checkAssertionArg(*expr, *formal, ctx, arg, false);

            it->second = std::make_tuple((PropertyExprSyntax*)nullptr, context);
        }
        else {
            instance.argumentMap.emplace(formal,
                                         std::make_tuple((PropertyExprSyntax*)nullptr, context));
        }

        if (!outputLocalVarArgLoc && (formal->direction == ArgumentDirection::InOut ||
                                      formal->direction == ArgumentDirection::Out)) {
            outputLocalVarArgLoc = formal->location;
        }
    }

    ASTContext bodyContext(*symbolScope, LookupLocation::max);
    bodyContext.assertionInstance = &instance;

    // Let declarations expand directly to an expression.
    if (symbol.kind == SymbolKind::LetDecl)
        return create(comp, *symbol.as<LetDeclSymbol>().exprSyntax, bodyContext);

    auto bodySyntax = symbol.getSyntax();
    SLANG_ASSERT(bodySyntax);

    SmallVector<const LocalAssertionVarSymbol*> localVars;
    auto& body = bindAssertionBody(symbol, *bodySyntax, bodyContext, outputLocalVarArgLoc, instance,
                                   localVars);

    SourceRange range{symbol.location, symbol.location + 1};
    auto result = comp.emplace<AssertionInstanceExpression>(*type, symbol, body,
                                                            /* isRecursiveProperty */ false, range);
    result->localVars = localVars.copy(comp);
    return *result;
}

struct CheckerArgVisitor : public ASTVisitor<CheckerArgVisitor, VisitFlags::AllGood> {
    const ASTContext& context;
    SourceRange argRange;

    CheckerArgVisitor(const ASTContext& context, const AssertionPortSymbol& formal,
                      const Expression& actual, SourceRange argRange) :
        context(context), argRange(argRange) {

        // Checker arguments that contain references to automatic variables or
        // const cast expressions can only be used in assertion expressions.
        // Immediate and deferred assertions in checker procedures count too,
        // matching concurrent assertions there, as other tools allow.
        if (context.flags.has(ASTFlags::AssertionExpr) ||
            context.flags.has(ASTFlags::ImmediateAssertionCond) ||
            formal.getParentScope()->asSymbol().kind != SymbolKind::CheckerInstanceBody) {
            return;
        }

        actual.visit(*this);
    }

    void handle(const NamedValueExpression& expr) {
        if (auto var = expr.symbol.as_if<VariableSymbol>();
            var && var->lifetime == VariableLifetime::Automatic) {
            auto& diag = context.addDiag(diag::CheckerAutoVarRef, expr.sourceRange) << var->name;
            diag.addNote(diag::NoteExpandedHere, argRange);
        }
        visitDefault(expr);
    }

    void handle(const ConversionExpression& expr) {
        if (expr.isConstCast) {
            auto& diag = context.addDiag(diag::CheckerConstCast, expr.sourceRange);
            diag.addNote(diag::NoteExpandedHere, argRange);
        }
        visitDefault(expr);
    }
};

static const PropertyExprSyntax* EvaluatingPlaceholder =
    reinterpret_cast<const PropertyExprSyntax*>(UINTPTR_MAX);

static bool isVariableLValue(const Expression& expr) {
    switch (expr.kind) {
        case ExpressionKind::NamedValue:
        case ExpressionKind::HierarchicalValue:
        case ExpressionKind::UnboundedLiteral:
            return true;
        case ExpressionKind::ElementSelect:
            return isVariableLValue(expr.as<ElementSelectExpression>().value());
        case ExpressionKind::RangeSelect:
            return isVariableLValue(expr.as<RangeSelectExpression>().value());
        case ExpressionKind::MemberAccess:
            return isVariableLValue(expr.as<MemberAccessExpression>().value());
        case ExpressionKind::Concatenation:
            for (auto op : expr.as<ConcatenationExpression>().operands()) {
                if (!isVariableLValue(*op))
                    return false;
            }
            return true;
        default:
            return false;
    }
}

Expression& AssertionInstanceExpression::bindPort(const Symbol& symbol, SourceRange range,
                                                  const ASTContext& instanceCtx) {
    Compilation& comp = instanceCtx.getCompilation();

    auto inst = instanceCtx.assertionInstance;
    if (!inst) {
        // This is only possible if we're in a checker instance,
        // so look upward until we find it.
        auto sym = &instanceCtx.scope->asSymbol();
        while (sym->kind != SymbolKind::CheckerInstanceBody) {
            auto scope = sym->getParentScope();
            if (!scope)
                return badExpr(comp, nullptr);

            sym = &scope->asSymbol();
        }

        inst = &sym->as<CheckerInstanceBodySymbol>().assertionDetails;
    }

    // When looking up an argument reference from within another expanded
    // argument, use that original location's context. The argument may itself
    // have been written inside an expanded argument, so keep following.
    while (inst->argDetails)
        inst = inst->argDetails;

    // The only way to reference an assertion port should be from within
    // an assertion or checker instance.
    auto it = inst->argumentMap.find(&symbol);
    if (it == inst->argumentMap.end()) {
        // Walk through our previous assertion contexts to see if one of
        // them is a checker instance, in which case this argument might
        // be a reference to a checker port.
        auto ctx = inst->prevContext;
        while (ctx) {
            inst = ctx->assertionInstance;
            if (!inst || (inst->symbol && inst->symbol->kind == SymbolKind::Checker))
                return bindPort(symbol, range, ctx->resetFlags(instanceCtx.flags));

            ctx = inst->prevContext;
        }

        SLANG_ASSERT(false);
        return badExpr(comp, nullptr);
    }

    auto& formal = symbol.as<AssertionPortSymbol>();
    auto& type = formal.declaredType.getType();
    auto typeKind = type.getCanonicalType().kind;

    // An input checker formal argument shall not be modified by a checker [17.2].
    if (instanceCtx.flags.has(ASTFlags::LValue) && formal.direction == ArgumentDirection::In &&
        formal.getParentScope()->asSymbol().kind == SymbolKind::CheckerInstanceBody) {
        auto& diag = instanceCtx.addDiag(diag::CheckerInputModified, range) << formal.name;
        diag.addNote(diag::NoteDeclarationHere, formal.location);
        return badExpr(comp, nullptr);
    }

    if (typeKind != SymbolKind::ErrorType && typeKind != SymbolKind::UntypedType) {
        if (instanceCtx.flags.has(ASTFlags::AssertionDelayOrRepetition)) {
            auto isAllowedIntType = [&] {
                if (typeKind != SymbolKind::PredefinedIntegerType)
                    return false;

                auto ik = type.getCanonicalType().as<PredefinedIntegerType>().integerKind;
                return ik == PredefinedIntegerType::Int || ik == PredefinedIntegerType::ShortInt ||
                       ik == PredefinedIntegerType::LongInt;
            };

            if (!isAllowedIntType()) {
                auto& diag = instanceCtx.addDiag(diag::AssertionDelayFormalType, range);
                diag << type;
                diag.addNote(diag::NoteDeclarationHere, formal.location);
                return badExpr(comp, nullptr);
            }
        }

        if (instanceCtx.flags.has(ASTFlags::LValue) && !formal.direction) {
            instanceCtx.addDiag(diag::AssertionPortTypedLValue, range) << formal.name;
            return badExpr(comp, nullptr);
        }
    }

    if (instanceCtx.flags.has(ASTFlags::RecursivePropertyArg)) {
        instanceCtx.addDiag(diag::RecursivePropArgExpr, range) << formal.name;
        return badExpr(comp, nullptr);
    }

    auto& argTuple = const_cast<std::tuple<const syntax::PropertyExprSyntax*, ASTContext>&>(
        it->second);

    auto propExpr = std::get<0>(argTuple);
    auto argCtx = std::get<1>(argTuple);
    if (!propExpr) {
        // The expression can be null when making default instances of
        // sequences and properties. For sequence and property typed formals
        // keep the type so that rules about where the formal can be referenced
        // are still checked [16.12.18]; otherwise just return an invalid expression.
        if (typeKind == SymbolKind::SequenceType || typeKind == SymbolKind::PropertyType) {
            auto& resultType = typeKind == SymbolKind::SequenceType
                                   ? comp.getType(SyntaxKind::SequenceType)
                                   : comp.getType(SyntaxKind::PropertyType);
            return *comp.emplace<AssertionInstanceExpression>(
                resultType, formal, *comp.emplace<InvalidAssertionExpr>(nullptr),
                /* isRecursiveProperty */ false, range);
        }
        return badExpr(comp, nullptr);
    }

    // We need to detect recursive usage of this argument in its own binding.
    // The modification via const_cast here is a bit gross but we restore the
    // value at the end of the function so it should be safe.
    if (propExpr == EvaluatingPlaceholder) {
        instanceCtx.addDiag(diag::RecursiveDefinition, range) << formal.name;
        return badExpr(comp, nullptr);
    }

    std::get<0>(argTuple) = EvaluatingPlaceholder;
    auto guard = ScopeGuard([&] { std::get<0>(argTuple) = propExpr; });

    auto [seqExpr, regExpr] = decomposePropExpr(*propExpr);

    // Inherit any AST flags that are specific to this argument's instantiation.
    argCtx.flags |= instanceCtx.flags;

    AssertionInstanceDetails details;
    details.argExpansionLoc = range.start();
    details.prevContext = &instanceCtx;
    details.argDetails = argCtx.assertionInstance;
    argCtx.assertionInstance = &details;

    switch (typeKind) {
        case SymbolKind::UntypedType:
            // Untyped formals allow everything. Bind as a regular expression
            // if possible and fall back to an assertion expression if not.
            if (regExpr) {
                auto& result = selfDetermined(comp, *regExpr, argCtx, argCtx.flags);
                CheckerArgVisitor(instanceCtx, formal, result, range);
                result.sourceRange = range;

                // For sequences and properties, the actual argument is cast to its
                // self-determined type before being substituted, unless it is $ or
                // a variable_lvalue [16.8]. This prevents the surrounding context
                // from changing the width of operations within the argument.
                auto parentKind = symbol.getParentScope()->asSymbol().kind;
                if ((parentKind == SymbolKind::Sequence || parentKind == SymbolKind::Property) &&
                    !instanceCtx.flags.has(ASTFlags::LValue) && result.type->isNumeric() &&
                    !isVariableLValue(result)) {
                    return *comp.emplace<ConversionExpression>(*result.type,
                                                               ConversionKind::Explicit, result,
                                                               range);
                }
                return result;
            }
            else if (instanceCtx.flags.has(ASTFlags::EventExpression) &&
                     instanceCtx.flags.has(ASTFlags::AllowClockingBlock)) {
                // In an event expression, a referenced argument gets interpreted
                // as an event expression itself and not as an assertion expression.
                auto& timing = bindClockingEvent(*propExpr, argCtx);
                return *comp.emplace<ClockingEventExpression>(comp.getVoidType(), timing, range);
            }
            else {
                // Nondegeneracy depends on where the argument is used, which
                // is checked by the expression that contains the reference.
                auto& result = AssertionExpr::bind(*propExpr, argCtx, /* allowDisable */ false,
                                                   AssertionExpr::NondegeneracyRequirement::None);
                auto& resultType = seqExpr ? comp.getType(SyntaxKind::SequenceType)
                                           : comp.getType(SyntaxKind::PropertyType);
                return *comp.emplace<AssertionInstanceExpression>(resultType, formal, result,
                                                                  /* isRecursiveProperty */ false,
                                                                  range);
            }
        case SymbolKind::SequenceType:
        case SymbolKind::PropertyType: {
            auto& result = AssertionExpr::bind(*propExpr, argCtx, /* allowDisable */ false,
                                               AssertionExpr::NondegeneracyRequirement::None);
            auto& resultType = typeKind == SymbolKind::SequenceType
                                   ? comp.getType(SyntaxKind::SequenceType)
                                   : comp.getType(SyntaxKind::PropertyType);

            return *comp.emplace<AssertionInstanceExpression>(resultType, formal, result,
                                                              /* isRecursiveProperty */ false,
                                                              range);
        }
        case SymbolKind::EventType:
            // If an event expression is allowed here, bind and return. Otherwise issue
            // an error, since an 'event' argument can only be used where event expressions
            // are allowed, regardless of what the actual argument expression looks like.
            if (instanceCtx.flags.has(ASTFlags::EventExpression) &&
                instanceCtx.flags.has(ASTFlags::AllowClockingBlock)) {
                auto& timing = bindClockingEvent(*propExpr, argCtx);
                return *comp.emplace<ClockingEventExpression>(comp.getVoidType(), timing, range);
            }

            instanceCtx.addDiag(diag::EventExprAssertionArg, range);
            return badExpr(comp, nullptr);
        default: {
            // Arguments should have already been checked for type correctness.
            if (!regExpr)
                return badExpr(comp, nullptr);

            auto& expr = selfDetermined(comp, *regExpr, argCtx, argCtx.flags);
            CheckerArgVisitor(instanceCtx, formal, expr, range);
            expr.sourceRange = range;

            if (!instanceCtx.flags.has(ASTFlags::LValue) && !expr.type->isMatching(type)) {
                auto kind = type.isCastCompatible(*expr.type) ? ConversionKind::Explicit
                                                              : ConversionKind::BitstreamCast;
                return *comp.emplace<ConversionExpression>(type, kind, expr, range);
            }

            return expr;
        }
    }
}

bool AssertionInstanceExpression::isEquivalentImpl(const AssertionInstanceExpression& rhs) const {
    return &symbol == &rhs.symbol && isRecursiveProperty == rhs.isRecursiveProperty &&
           std::ranges::equal(arguments, rhs.arguments, [](auto& a, auto& b) {
               return isEquivalentArg(std::get<1>(a), std::get<1>(b));
           });
}

void AssertionInstanceExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("symbol", symbol);
    serializer.write("body", body);
    serializer.write("isRecursiveProperty", isRecursiveProperty);

    serializer.startArray("localVars");
    for (auto var : localVars)
        serializer.serialize(*var);
    serializer.endArray();
}

Expression& MinTypMaxExpression::fromSyntax(Compilation& compilation,
                                            const MinTypMaxExpressionSyntax& syntax,
                                            const ASTContext& context,
                                            const Type* assignmentTarget) {
    // Only one of the expressions will be considered evaluated.
    auto minFlags = ASTFlags::UnevaluatedBranch;
    auto typFlags = ASTFlags::UnevaluatedBranch;
    auto maxFlags = ASTFlags::UnevaluatedBranch;
    switch (compilation.getOptions().minTypMax) {
        case MinTypMax::Min:
            minFlags = ASTFlags::None;
            break;
        case MinTypMax::Typ:
            typFlags = ASTFlags::None;
            break;
        case MinTypMax::Max:
            maxFlags = ASTFlags::None;
            break;
    }

    auto& min = create(compilation, *syntax.min, context, minFlags, assignmentTarget);
    auto& typ = create(compilation, *syntax.typ, context, typFlags, assignmentTarget);
    auto& max = create(compilation, *syntax.max, context, maxFlags, assignmentTarget);

    Expression* selected = nullptr;
    switch (compilation.getOptions().minTypMax) {
        case MinTypMax::Min:
            selected = &min;
            break;
        case MinTypMax::Typ:
            selected = &typ;
            break;
        case MinTypMax::Max:
            selected = &max;
            break;
    }

    auto result = compilation.emplace<MinTypMaxExpression>(*selected->type, min, typ, max, selected,
                                                           syntax.sourceRange());
    if (min.bad() || typ.bad() || max.bad())
        return badExpr(compilation, result);

    return *result;
}

bool MinTypMaxExpression::propagateType(const ASTContext& context, const Type& newType,
                                        SourceRange opRange, ConversionKind) {
    // Only the selected expression gets a propagated type.
    type = &newType;
    contextDetermined(context, selected_, this, newType, opRange);
    return true;
}

ConstantValue MinTypMaxExpression::evalImpl(EvalContext& context) const {
    return selected().eval(context);
}

std::optional<bitwidth_t> MinTypMaxExpression::getEffectiveWidthImpl() const {
    return selected().getEffectiveWidth();
}

Expression::EffectiveSign MinTypMaxExpression::getEffectiveSignImpl(bool isForConversion) const {
    return selected().getEffectiveSign(isForConversion);
}

bool MinTypMaxExpression::isEquivalentImpl(const MinTypMaxExpression& rhs) const {
    return selected().isEquivalentTo(rhs.selected());
}

void MinTypMaxExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.write("selected", selected());
}

Expression& CopyClassExpression::fromSyntax(Compilation& compilation,
                                            const CopyClassExpressionSyntax& syntax,
                                            const ASTContext& context) {
    auto& source = selfDetermined(compilation, *syntax.expr, context);
    auto result = compilation.emplace<CopyClassExpression>(*source.type, source,
                                                           syntax.sourceRange());
    if (source.bad())
        return badExpr(compilation, result);

    if (!source.type->isClass()) {
        context.addDiag(diag::CopyClassTarget, source.sourceRange) << *source.type;
        return badExpr(compilation, result);
    }

    return *result;
}

ConstantValue CopyClassExpression::evalImpl(EvalContext& context) const {
    context.addDiag(diag::ConstEvalClassType, sourceRange);
    return nullptr;
}

bool CopyClassExpression::isEquivalentImpl(const CopyClassExpression& rhs) const {
    return sourceExpr().isEquivalentTo(rhs.sourceExpr());
}

void CopyClassExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.write("sourceExpr", sourceExpr());
}

Expression& DistExpression::fromSyntax(Compilation& comp, const ExpressionOrDistSyntax& syntax,
                                       const ASTContext& context) {
    SmallVector<const ExpressionSyntax*> expressions;
    for (auto item : syntax.distribution->items) {
        if (item->kind == SyntaxKind::DistItem)
            expressions.push_back(item->as<DistItemSyntax>().range);
    }

    const bool allowReal = comp.languageVersion() >= LanguageVersion::v1800_2023;

    SmallVector<const Expression*> bound;
    bool bad = !bindMembershipExpressions(
        context, TokenKind::DistKeyword, /* requireIntegral */ !allowReal,
        /* unwrapUnpacked */ false, /* allowTypeReferences */ false,
        /* allowValueRange */ true, *syntax.expr, expressions, bound);

    auto& pred = *bound[0];
    if (allowReal && !bad) {
        if (!pred.type->isNumeric()) {
            context.addDiag(diag::BadSetMembershipType, pred.sourceRange) << *pred.type << "dist"sv;
            bad = true;
        }
    }

    auto createWeight = [&](const DistWeightSyntax& weight) {
        auto weightKind = DistWeight::PerValue;
        if (weight.op.kind == TokenKind::ColonSlash ||
            (weight.op.kind == TokenKind::Colon && weight.extraOp.kind == TokenKind::Slash)) {
            weightKind = DistWeight::PerRange;
        }

        auto& weightExpr = Expression::bind(*weight.expr, context);
        if (!context.requireIntegral(weightExpr))
            bad = true;

        return DistWeight{weightKind, &weightExpr};
    };

    std::optional<DistWeight> defaultWeight;
    SmallVector<DistItem, 4> items;
    size_t index = 1;
    for (auto item : syntax.distribution->items) {
        if (item->kind != SyntaxKind::DistItem) {
            if (auto weight = item->as<DefaultDistItemSyntax>().weight) {
                if (defaultWeight) {
                    auto& diag = context.addDiag(diag::MultipleDefaultDistWeight,
                                                 item->sourceRange());
                    diag.addNote(diag::NotePreviousUsage, defaultWeight->expr->sourceRange);
                }
                else {
                    defaultWeight = createWeight(*weight);
                }
            }
            continue;
        }

        DistItem di{*bound[index++], {}};
        if (auto weight = item->as<DistItemSyntax>().weight)
            di.weight = createWeight(*weight);

        if (di.value.kind == ExpressionKind::ValueRange &&
            di.value.as<ValueRangeExpression>().left().type->isFloating() &&
            (!di.weight || di.weight->kind != DistWeight::PerRange)) {
            auto& diag = context.addDiag(diag::DistRealRangeWeight, di.value.sourceRange);
            if (di.weight && di.weight->expr)
                diag << di.weight->expr->sourceRange;
        }

        items.emplace_back(di);
    }

    auto result = comp.emplace<DistExpression>(comp.getLogicType(), pred, items.copy(comp),
                                               defaultWeight, syntax.sourceRange());
    if (bad)
        return badExpr(comp, result);

    return *result;
}

bool DistExpression::isEquivalentImpl(const DistExpression& rhs) const {
    return left().isEquivalentTo(rhs.left()) &&
           std::ranges::equal(items_, rhs.items_,
                              [](auto& a, auto& b) { return a.isEquivalentTo(b); }) &&
           bool(defaultWeight_) == bool(rhs.defaultWeight_) &&
           (!defaultWeight_ || defaultWeight_->isEquivalentTo(*rhs.defaultWeight_));
}

void DistExpression::serializeTo(ASTSerializer& serializer) const {
    auto writeWeight = [&](const DistWeight& weight) {
        serializer.write("kind", weight.kind == DistWeight::PerRange ? "PerRange"sv : "PerValue"sv);
        serializer.write("weight", *weight.expr);
    };

    serializer.write("left", left());
    serializer.startArray("items");
    for (auto& item : items_) {
        serializer.startObject();
        serializer.write("value", item.value);
        if (item.weight)
            writeWeight(*item.weight);
        serializer.endObject();
    }
    serializer.endArray();

    if (defaultWeight_) {
        serializer.writeProperty("defaultWeight");
        serializer.startObject();
        writeWeight(*defaultWeight_);
        serializer.endObject();
    }
}

Expression& TaggedUnionExpression::fromSyntax(Compilation& compilation,
                                              const TaggedUnionExpressionSyntax& syntax,
                                              const ASTContext& context,
                                              const Type* assignmentTarget) {
    if (!assignmentTarget || !assignmentTarget->isTaggedUnion()) {
        if ((!assignmentTarget || !assignmentTarget->isError()) &&
            !context.flags.has(ASTFlags::UnknownPortConn)) {
            context.addDiag(diag::TaggedUnionTarget, syntax.sourceRange());
        }
        return badExpr(compilation, nullptr);
    }

    auto memberName = syntax.member.valueText();
    auto member = assignmentTarget->getCanonicalType().as<Scope>().find(memberName);
    if (!member) {
        if (!memberName.empty()) {
            auto& diag = context.addDiag(diag::UnknownMember, syntax.member.range());
            diag << memberName << *assignmentTarget;
        }
        return badExpr(compilation, nullptr);
    }

    auto& field = member->as<FieldSymbol>();

    const Expression* valueExpr = nullptr;
    if (syntax.expr) {
        valueExpr = &bindRValue(field.getType(), *syntax.expr, {}, context);
    }
    else if (!field.getType().isVoid()) {
        context.addDiag(diag::TaggedUnionMissingInit, syntax.sourceRange()) << field.name;
        return badExpr(compilation, nullptr);
    }

    auto result = compilation.emplace<TaggedUnionExpression>(*assignmentTarget, *member, valueExpr,
                                                             syntax.sourceRange());
    if (valueExpr && valueExpr->bad())
        return badExpr(compilation, result);

    return *result;
}

ConstantValue TaggedUnionExpression::evalImpl(EvalContext& context) const {
    ConstantValue initVal;
    if (valueExpr) {
        initVal = valueExpr->eval(context);
        if (!initVal)
            return nullptr;
    }

    auto& field = member.as<FieldSymbol>();

    auto& ct = type->getCanonicalType();
    if (ct.isUnpackedUnion()) {
        SVUnion u;
        u.activeMember = field.fieldIndex;
        u.value = std::move(initVal);
        return u;
    }
    else {
        uint32_t tagBits = ct.as<PackedUnionType>().tagBits;
        if (tagBits == 0)
            return nullptr;

        ConstantValue result = type->getDefaultValue();
        auto& resultInt = result.integer();

        // The tag lives in the upper bits and the value is in the lower bits.
        // Any bits in between are undefined.
        bitwidth_t bits = resultInt.getBitWidth();
        resultInt.set(int32_t(bits - 1), int32_t(bits - tagBits),
                      SVInt(tagBits, field.fieldIndex, false));

        if (initVal) {
            auto& valInt = initVal.integer();
            resultInt.set(int32_t(valInt.getBitWidth() - 1), 0, valInt);
        }

        return result;
    }
}

bool TaggedUnionExpression::isEquivalentImpl(const TaggedUnionExpression& rhs) const {
    return &member == &rhs.member && bool(valueExpr) == bool(rhs.valueExpr) &&
           (!valueExpr || valueExpr->isEquivalentTo(*rhs.valueExpr));
}

void TaggedUnionExpression::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("member", member);
    if (valueExpr)
        serializer.write("valueExpr", *valueExpr);
}

} // namespace slang::ast
