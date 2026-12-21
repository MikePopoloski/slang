//------------------------------------------------------------------------------
//! @file ParameterSymbols.h
//! @brief Contains parameter-related symbol definitions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "slang/ast/SemanticFacts.h"
#include "slang/ast/symbols/ValueSymbol.h"
#include "slang/syntax/SyntaxFwd.h"

namespace slang::ast {

class Compilation;

/// A base class for parameter symbols, both type and value.
class SLANG_EXPORT ParameterSymbolBase {
public:
    const Symbol& symbol;
    const syntax::SyntaxNode* defaultValSyntax = nullptr;

    bool isLocalParam() const { return isLocal; }
    bool isPortParam() const { return isPort; }
    bool isBodyParam() const { return !isPortParam(); }

    void checkDefaultExpression() const;

    static void fromLocalSyntax(const Scope& scope,
                                const syntax::ParameterDeclarationStatementSyntax& syntax,
                                SmallVectorBase<Symbol*>& results);

    /// Applies defparam overrides to the parameters declared directly within
    /// the given named block or subroutine [23.10.2]. This is done when the
    /// scope is elaborated, by which point it's part of the instance hierarchy.
    static void applyDefParams(const Scope& scope);

    static bool allMatching(std::ranges::range auto&& leftParams,
                            std::ranges::range auto&& rightParams);

protected:
    ParameterSymbolBase(const Symbol& symbol, bool isLocal, bool isPort) :
        symbol(symbol), isLocal(isLocal), isPort(isPort) {}

private:
    bool isLocal = false;
    bool isPort = false;
};

/// Represents a parameter value.
class SLANG_EXPORT ParameterSymbol final : public ValueSymbol, public ParameterSymbolBase {
public:
    ParameterSymbol(std::string_view name, SourceLocation loc, bool isLocal, bool isPort);

    static void fromSyntax(const Scope& scope, const syntax::ParameterDeclarationSyntax& syntax,
                           bool isLocal, bool isPort, SmallVectorBase<ParameterSymbol*>& results);

    static bool isKind(SymbolKind kind) { return kind == SymbolKind::Parameter; }

    const ConstantValue& getValue(SourceRange referencingRange = {}) const;
    void setValue(Compilation& compilation, ConstantValue value, bool needsCoercion);

    /// Sets the value of this parameter from a pre-evaluated defparam override.
    /// If the parameter is declared without a type, its type is inferred from the
    /// value, as it would have been from an initializer expression [6.20.2].
    void setDefParamValue(Compilation& compilation, ConstantValue value, bool isImplicitString);

    bool isImplicitString(SourceRange referencingRange) const;
    bool isOverridden() const;

    bool isFromConfig() const { return isFromConf; }
    void setIsFromConfig(bool newIsFromConf) { isFromConf = newIsFromConf; }

    bool isFromCommandLine() const { return isFromCmdLine; }
    void setIsFromCommandLine(bool newIsFromCmdLine) { isFromCmdLine = newIsFromCmdLine; }

    bool isFromGenvar() const { return isFromGv; }
    void setIsFromGenvar(bool newIsFromGenvar) { isFromGv = newIsFromGenvar; }

    bool isEvaluating() const { return evaluating; }

    void serializeTo(ASTSerializer& serializer) const;

private:
    mutable const ConstantValue* value = nullptr;
    mutable bool fromStringLit = false;
    mutable bool needsCoercion = false;
    mutable bool evaluating = false;
    bool isFromConf = false;
    bool isFromCmdLine = false;
    bool isFromGv = false;
};

/// Represents a type parameter.
class SLANG_EXPORT TypeParameterSymbol final : public Symbol, public ParameterSymbolBase {
public:
    DeclaredType targetType;
    ForwardTypeRestriction typeRestriction;

    TypeParameterSymbol(const Scope& scope, std::string_view name, SourceLocation loc, bool isLocal,
                        bool isPort, ForwardTypeRestriction typeRestriction);

    static void fromSyntax(const Scope& scope, const syntax::TypeParameterDeclarationSyntax& syntax,
                           bool isLocal, bool isPort,
                           SmallVectorBase<TypeParameterSymbol*>& results);

    static bool isKind(SymbolKind kind) { return kind == SymbolKind::TypeParameter; }

    const Type& getTypeAlias() const { return *typeAlias; }
    void setTypeSyntax(const syntax::SyntaxNode& syntax);
    bool isOverridden() const;
    void checkTypeRestriction() const;

    void serializeTo(ASTSerializer& serializer) const;

private:
    Type* typeAlias;
};

/// Represents a defparam directive.
class SLANG_EXPORT DefParamSymbol final : public Symbol {
public:
    explicit DefParamSymbol(SourceLocation loc) : Symbol(SymbolKind::DefParam, "", loc) {}

    const Symbol* getTarget() const;
    const Expression& getInitializer() const;
    const ConstantValue& getValue() const;

    static void fromSyntax(const Scope& scope, const syntax::DefParamSyntax& syntax,
                           SmallVectorBase<const DefParamSymbol*>& results);

    static bool isKind(SymbolKind kind) { return kind == SymbolKind::DefParam; }

    void serializeTo(ASTSerializer& serializer) const;

private:
    void resolve() const;

    mutable const Expression* initializer = nullptr;
    mutable const Symbol* target = nullptr;
};

/// Represents a specify parameter.
class SLANG_EXPORT SpecparamSymbol final : public ValueSymbol {
public:
    bool isPathPulse = false;

    SpecparamSymbol(std::string_view name, SourceLocation loc);

    const ConstantValue& getValue(SourceRange referencingRange = {}) const;

    const ConstantValue& getPulseRejectLimit() const;
    const ConstantValue& getPulseErrorLimit() const;

    const Symbol* getPathSource() const {
        if (!pathPulseResolved)
            resolvePathPulse();
        return pathSource;
    }

    const Symbol* getPathDest() const {
        if (!pathPulseResolved)
            resolvePathPulse();
        return pathDest;
    }

    bool isEvaluating() const { return evaluating; }

    static void fromSyntax(const Scope& scope, const syntax::SpecparamDeclarationSyntax& syntax,
                           SmallVectorBase<const SpecparamSymbol*>& results);

    static bool isKind(SymbolKind kind) { return kind == SymbolKind::Specparam; }

    void serializeTo(ASTSerializer& serializer) const;

private:
    void resolvePathPulse() const;
    const Symbol* resolvePathTerminal(std::string_view terminalName, const Scope& parent,
                                      SourceLocation loc, bool isSource) const;

    mutable const ConstantValue* value1 = nullptr;
    mutable const ConstantValue* value2 = nullptr;
    mutable const Symbol* pathSource = nullptr;
    mutable const Symbol* pathDest = nullptr;
    mutable bool evaluating = false;
    mutable bool pathPulseResolved = false;
};

bool ParameterSymbolBase::allMatching(std::ranges::range auto&& leftParams,
                                      std::ranges::range auto&& rightParams) {
    auto li = leftParams.begin();
    auto ri = rightParams.begin();
    for (; li != leftParams.end() && ri != rightParams.end(); li++, ri++) {

        auto& lp = **li;
        auto& rp = **ri;
        if (lp.kind != rp.kind)
            return false;

        if (lp.kind == SymbolKind::Parameter) {
            auto& lv = lp.template as<ParameterSymbol>().getValue();
            auto& rv = rp.template as<ParameterSymbol>().getValue();
            if (!lv.isIdentical(rv))
                return false;
        }
        else {
            auto& lt = lp.template as<TypeParameterSymbol>().targetType.getType();
            auto& rt = rp.template as<TypeParameterSymbol>().targetType.getType();
            if (!lt.isMatching(rt))
                return false;
        }
    }

    return li == leftParams.end() && ri == rightParams.end();
}

} // namespace slang::ast
