//------------------------------------------------------------------------------
// Lookup.cpp
// Symbol lookup logic
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/Lookup.h"

#include "slang/ast/Compilation.h"
#include "slang/ast/Scope.h"
#include "slang/ast/Symbol.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/ClassSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/CoverSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/diagnostics/CompilationDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/GeneralDiags.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/diagnostics/NumericDiags.h"
#include "slang/diagnostics/ParserDiags.h"
#include "slang/parsing/LexerFacts.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/text/SourceManager.h"
#include "slang/util/String.h"

namespace slang::ast {

using namespace parsing;
using namespace syntax;

const LookupLocation LookupLocation::max{nullptr, UINT_MAX};
const LookupLocation LookupLocation::min{nullptr, 0};
const LookupLocation LookupLocation::sourceOrdered{nullptr, UINT_MAX - 2};

LookupLocation LookupLocation::before(const Symbol& symbol) {
    return LookupLocation(symbol.getParentScope(), (uint32_t)symbol.getIndex());
}

LookupLocation LookupLocation::after(const Symbol& symbol) {
    return LookupLocation(symbol.getParentScope(), (uint32_t)symbol.getIndex() + 1);
}

Diagnostic& LookupResult::addDiag(const Scope& scope, DiagCode code, SourceLocation location) {
    return diagnostics.add(scope.asSymbol(), code, location);
}

Diagnostic& LookupResult::addDiag(const Scope& scope, DiagCode code, SourceRange sourceRange) {
    return diagnostics.add(scope.asSymbol(), code, sourceRange);
}

bool LookupResult::hasError() const {
    // We have an error if we have any diagnostics or if there was a missing explicit import.
    if (!found && flags.has(LookupResultFlags::WasImported))
        return true;

    for (auto& diag : diagnostics) {
        if (diag.isError())
            return true;
    }

    return false;
}

void LookupResult::clear() {
    found = nullptr;
    systemSubroutine = nullptr;
    upwardCount = 0;
    flags = LookupResultFlags::None;
    classQualifier = nullptr;
    nameRange = {};
    selectors.clear();
    path.clear();
    diagnostics.clear();
}

void LookupResult::reportDiags(const ASTContext& context) const {
    context.getCompilation().addDiagnostics(diagnostics);
}

void LookupResult::errorIfSelectors(const ASTContext& context) const {
    if (selectors.empty())
        return;

    SourceRange range;
    auto& sel = selectors[0];
    if (sel.index() == 0)
        range = std::get<0>(sel)->sourceRange();
    else
        range = std::get<1>(sel).nameRange;

    context.addDiag(diag::UnexpectedSelection, range);
}

namespace {

struct NameComponents {
    std::string_view text;
    SourceRange range;
    std::span<const ElementSelectSyntax* const> selectors;
    const ParameterValueAssignmentSyntax* paramAssignments = nullptr;

    NameComponents() = default;
    NameComponents(const NameSyntax& name) {
        switch (name.kind) {
            case SyntaxKind::IdentifierName:
                set(name.as<IdentifierNameSyntax>().identifier);
                break;
            case SyntaxKind::SystemName:
                set(name.as<SystemNameSyntax>().systemIdentifier);
                break;
            case SyntaxKind::IdentifierSelectName: {
                auto& idSelect = name.as<IdentifierSelectNameSyntax>();
                set(idSelect.identifier);
                selectors = idSelect.selectors;
                break;
            }
            case SyntaxKind::ClassName: {
                auto& cn = name.as<ClassNameSyntax>();
                set(cn.identifier);
                paramAssignments = cn.parameters;
                break;
            }
            case SyntaxKind::UnitScope:
            case SyntaxKind::RootScope:
            case SyntaxKind::LocalScope:
            case SyntaxKind::ThisHandle:
            case SyntaxKind::SuperHandle:
            case SyntaxKind::ArrayUniqueMethod:
            case SyntaxKind::ArrayAndMethod:
            case SyntaxKind::ArrayOrMethod:
            case SyntaxKind::ArrayXorMethod:
            case SyntaxKind::ConstructorName:
                set(name.as<KeywordNameSyntax>().keyword);
                break;
            default:
                SLANG_UNREACHABLE;
        }
    }

    void set(Token id) {
        text = id.valueText();
        range = id.range();
    }
};

struct NamePlusLoc {
    NameComponents name;
    SourceLocation dotLocation;
    SyntaxKind kind;
};

// Reports a parameter value assignment applied to a symbol that isn't a generic class.
// An empty assignment, as in C#(), applied to a non-generic class is accepted by other
// tools so it gets its own downgradable diagnostic. Returns true if the lookup can
// continue, which is the case only for that empty class form.
bool reportNotAGenericClass(const Scope& scope, const Symbol& symbol,
                            const ParameterValueAssignmentSyntax& params, SourceRange range,
                            LookupResult& result) {
    const bool isEmptyClassParams = symbol.kind == SymbolKind::ClassType &&
                                    params.parameters.empty();

    auto& diag = result.addDiag(scope,
                                isEmptyClassParams ? diag::EmptyClassParamAssignment
                                                   : diag::NotAGenericClass,
                                range);
    diag << symbol.name;
    diag.addNote(diag::NoteDeclarationHere, symbol.location);
    return isEmptyClassParams;
}

// Checks whether the given symbol is a type parameter or a type defined by an
// interface-based typedef. Either may resolve to a class type, but selecting a
// type through one with :: is restricted [8.23].
bool isRestrictedScopePrefix(const Symbol& symbol) {
    if (symbol.kind == SymbolKind::TypeParameter)
        return true;
    return symbol.kind == SymbolKind::TypeAlias && symbol.as<TypeAliasType>().isInterfaceBased();
}

const Symbol* unwrapTypeParam(const Scope& scope, const Symbol* symbol) {
    if (symbol->kind == SymbolKind::TypeParameter) {
        scope.getCompilation().noteReference(*symbol);

        auto result = &symbol->as<TypeParameterSymbol>().targetType.getType();
        if (result->isError())
            return nullptr;

        return result;
    }
    return symbol;
}

std::optional<bool> isClassType(const Symbol& symbol) {
    if (symbol.isType()) {
        auto& type = symbol.as<Type>();
        if (type.isError())
            return std::nullopt;

        return type.isClass();
    }

    return symbol.kind == SymbolKind::GenericClassDef;
}

const NameSyntax* splitScopedName(const ScopedNameSyntax& syntax,
                                  SmallVectorBase<NamePlusLoc>& nameParts, int& colonParts) {
    // Split the name into easier to manage chunks. The parser will always produce a
    // left-recursive name tree, so that's all we'll bother to handle.
    const ScopedNameSyntax* scoped = &syntax;
    while (true) {
        nameParts.push_back({*scoped->right, scoped->separator.location(), scoped->right->kind});
        if (scoped->separator.kind == TokenKind::Dot)
            colonParts = 0;
        else
            colonParts++;

        if (scoped->left->kind != SyntaxKind::ScopedName)
            break;

        scoped = &scoped->left->as<ScopedNameSyntax>();
    }
    return scoped->left;
}

enum class ProgramKind { None, Anonymous, Named };

ProgramKind getProgramKind(const Symbol& symbol) {
    auto curr = &symbol;
    while (true) {
        if (curr->kind == SymbolKind::AnonymousProgram)
            return ProgramKind::Anonymous;

        if (curr->kind == SymbolKind::InstanceBody) {
            return curr->as<InstanceBodySymbol>().getDefinition().definitionKind ==
                           DefinitionKind::Program
                       ? ProgramKind::Named
                       : ProgramKind::None;
        }

        auto scope = curr->getParentScope();
        if (!scope)
            return ProgramKind::None;

        curr = &scope->asSymbol();
    }
}

bool isInProgram(const Symbol& symbol) {
    return getProgramKind(symbol) != ProgramKind::None;
}

const Symbol* getContainingPackage(const Symbol& symbol) {
    auto curr = &symbol;
    while (true) {
        if (curr->kind == SymbolKind::Package)
            return curr;

        if (curr->kind == SymbolKind::InstanceBody)
            return nullptr;

        auto scope = curr->getParentScope();
        if (!scope)
            return nullptr;

        curr = &scope->asSymbol();
    }
}

bool isBadGenblkAccess(const Symbol& symbol, const Scope& scope, bitmask<LookupFlags> flags) {
    auto check = [&](auto& block) {
        return block.isUnnamed && !flags.has(LookupFlags::AllowUnnamedGenerate) &&
               !scope.getCompilation().hasFlag(CompilationFlags::AllowUnnamedGenerate);
    };

    switch (symbol.kind) {
        case SymbolKind::GenerateBlock:
            return check(symbol.as<GenerateBlockSymbol>());
        case SymbolKind::GenerateBlockArray:
            return check(symbol.as<GenerateBlockArraySymbol>());
        default:
            return false;
    }
}

void applySelectors(const NameComponents& name, const ASTContext& context, LookupResult& result) {
    if (!name.selectors.empty()) {
        // If this is a scope, the selectors should be an index into it.
        if (result.found && result.found->isScope() && !result.found->isType()) {
            result.found = Lookup::selectChild(*result.found, name.selectors, context, result);
        }
        else {
            result.selectors.append_range(name.selectors);
            result.nameRange = {result.nameRange.start(), name.range.end()};
        }
    }
}

// Searches the given scope for a symbol whose name is close to @a name.
// Returns the closest match if within the typo-correction threshold, or nullptr.
const Symbol* findCloseMatch(std::string_view name, const Scope& scope) {
    const Symbol* closest = nullptr;
    int bestDistance = INT_MAX;
    for (auto& member : scope.members()) {
        if (member.name.empty())
            continue;

        int dist = editDistance(member.name, name, bestDistance);
        if (dist < bestDistance) {
            closest = &member;
            bestDistance = dist;
        }
    }

    if (closest && bestDistance > 0 && name.length() / size_t(bestDistance) >= 3)
        return closest;

    return nullptr;
}

// Returns true if the lookup was ok, or if it failed in a way that allows us to continue
// looking up in other ways. Returns false if the entire lookup has failed and should be
// aborted.
bool lookupDownward(std::span<const NamePlusLoc> nameParts, NameComponents name,
                    const ASTContext& context, bitmask<LookupFlags> flags, LookupResult& result) {
    const Symbol* symbol = std::exchange(result.found, nullptr);
    SLANG_ASSERT(symbol);

    // Helper function to check whether class parameter assignments have been
    // incorrectly supplied for a non-class symbol.
    auto checkClassParams = [&](const NameComponents& nc) {
        if (symbol && symbol->kind != SymbolKind::GenericClassDef && nc.paramAssignments) {
            auto& diag = result.addDiag(*context.scope, diag::NotAGenericClass,
                                        nc.paramAssignments->getFirstToken().location());
            diag << nc.range;
            diag << symbol->name;
            diag.addNote(diag::NoteDeclarationHere, symbol->location);
            return false;
        }
        return true;
    };

    auto checkGenblkAccess = [&] {
        if (symbol && isBadGenblkAccess(*symbol, *context.scope, flags)) {
            auto& diag = result.addDiag(*context.scope, diag::UnnamedGenerateReference, name.range);
            diag << name.text;
            diag.addNote(diag::NoteDeclarationHere, symbol->location);
            return false;
        }
        return true;
    };

    // Loop through each dotted name component and try to find it in the preceeding scope.
    for (auto it = nameParts.rbegin(); it != nameParts.rend(); it++) {
        if (!checkClassParams(name))
            return false;

        if (!checkGenblkAccess())
            return true;

        auto isValueLike = [&](const Symbol*& symbol) {
            switch (symbol->kind) {
                case SymbolKind::ConstraintBlock:
                case SymbolKind::Coverpoint:
                case SymbolKind::CoverCross:
                case SymbolKind::Sequence:
                case SymbolKind::Property:
                case SymbolKind::LetDecl:
                case SymbolKind::AssertionPort:
                    return true;
                default:
                    return symbol->isValue();
            }
        };

        // If we found a value, the remaining dots are member access expressions.
        if (isValueLike(symbol)) {
            result.nameRange = {result.nameRange.start(), name.range.end()};
            result.selectors.append_range(name.selectors);

            for (; it != nameParts.rend(); it++) {
                auto& memberName = it->name;
                result.selectors.push_back(LookupResult::MemberSelector{
                    memberName.text, it->dotLocation, memberName.range});

                result.selectors.append_range(memberName.selectors);

                if (!checkClassParams(memberName))
                    return false;
            }

            // Break out to return the symbol.
            name.selectors = {};
            break;
        }

        // This is a hierarchical lookup if we previously decided it was hierarchical, or:
        // - This is not a clocking block access
        // - This is not a direct interface port, package, or $unit reference
        const bool isCB = symbol->kind == SymbolKind::ClockingBlock;
        if (it == nameParts.rbegin()) {
            if (symbol->kind == SymbolKind::InterfacePort) {
                result.flags |= LookupResultFlags::IfacePort;
                result.path.emplace_back(*symbol);
            }
            else if (symbol->kind != SymbolKind::Package &&
                     symbol->kind != SymbolKind::CompilationUnit && !isCB) {
                result.flags |= LookupResultFlags::IsHierarchical;
                result.path.emplace_back(*symbol);
            }
        }
        else if (flags.has(LookupFlags::IfacePortConn) &&
                 (symbol->kind == SymbolKind::GenerateBlock ||
                  symbol->kind == SymbolKind::GenerateBlockArray ||
                  symbol->kind == SymbolKind::InstanceArray)) {
            SourceRange errorRange{name.range.start(), (nameParts.rend() - 1)->name.range.end()};
            result.addDiag(*context.scope, diag::InvalidHierarchicalIfacePortConn, errorRange);
            return false;
        }
        else if (!isCB) {
            result.flags |= LookupResultFlags::IsHierarchical;
            result.path.emplace_back(*symbol);
        }

        const ModportSymbol* modport = nullptr;
        if (symbol->kind == SymbolKind::InterfacePort) {
            auto& ifacePort = symbol->as<InterfacePortSymbol>();
            std::tie(symbol, modport) = ifacePort.getConnection();
            if (!symbol)
                return false;
        }

        if ((!symbol->isScope() && symbol->kind != SymbolKind::Instance) || symbol->isType() ||
            symbol->kind == SymbolKind::Checker) {
            // If we found an uninstantiated def, exit silently. An appropriate error was
            // already issued, so no need to pile on.
            if (symbol->kind == SymbolKind::UninstantiatedDef &&
                (!context.getCompilation().hasFlag(
                     CompilationFlags::DisallowRefsToUnknownInstances) ||
                 context.scope->isUninstantiated())) {
                return false;
            }

            symbol = unwrapTypeParam(*context.scope, symbol);
            if (!symbol)
                return false;

            bool isType;
            if (symbol->isType()) {
                isType = true;
                if (symbol->as<Type>().isError())
                    return false;
            }
            else {
                isType = symbol->kind == SymbolKind::GenericClassDef;
            }

            DiagCode code;
            bool includeName;
            if (isType) {
                code = diag::DotOnType;
                includeName = false;
            }
            else if (symbol->kind == SymbolKind::Checker ||
                     symbol->kind == SymbolKind::CheckerInstance) {
                code = diag::CheckerHierarchical;
                includeName = false;
            }
            else if (symbol->kind == SymbolKind::UninstantiatedDef) {
                code = diag::HierarchicalRefUnknownModule;
                includeName = true;
            }
            else {
                code = diag::NotAHierarchicalScope;
                includeName = true;
            }

            auto& diag = result.addDiag(*context.scope, code, it->dotLocation);
            diag << name.range;
            diag << it->name.range;

            if (includeName)
                diag << name.text;

            diag.addNote(diag::NoteDeclarationHere, symbol->location);
            return true;
        }

        if (!name.selectors.empty()) {
            symbol = Lookup::selectChild(*symbol, name.selectors, context, result);
            if (!symbol)
                return false;
        }

        if (symbol->kind == SymbolKind::Instance) {
            auto& body = symbol->as<InstanceSymbol>().body;
            symbol = &body;

            // Program items cannot be referenced from outside of a program [24.3],
            // and anonymous programs cannot reference other program scopes.
            // The one exception is a defparam, which is explicitly allowed to
            // target the parameters of program instances [23.10.1].
            if (body.getDefinition().definitionKind == DefinitionKind::Program &&
                !flags.has(LookupFlags::DefParamTarget)) {
                auto sourceKind = getProgramKind(context.scope->asSymbol());
                if (sourceKind != ProgramKind::Named) {
                    SourceRange errorRange{name.range.start(),
                                           (nameParts.rend() - 1)->name.range.end()};
                    result.addDiag(*context.scope,
                                   sourceKind == ProgramKind::None
                                       ? diag::IllegalReferenceToProgramItem
                                       : diag::AnonProgramHierarchicalRef,
                                   errorRange);
                }
            }

            // If we had a modport restriction on an interface port lookup
            // we should switch to doing the next lookup in that modport's scope.
            // We need to re-lookup the modport symbol because the one we have
            // is just representative; the real one depends on the result of the
            // selectChild call we made above in the case of an interface array.
            if (modport) {
                symbol = body.find(modport->name);
                SLANG_ASSERT(symbol);
            }
        }
        else if (symbol->kind == SymbolKind::GenerateBlock &&
                 symbol->as<GenerateBlockSymbol>().isUninstantiated) {
            // Don't allow lookups into uninstantiated generate blocks, but do return
            // true so that the lookup can continue elsewhere.
            return true;
        }

        name = it->name;
        if (name.text.empty())
            return false;

        auto& scope = symbol->as<Scope>();
        symbol = scope.find(name.text);
        if (!symbol) {
            // Check if we actually had a method prototype found here but it failed
            // to resolve due to some other error (e.g. a modport import that doesn't
            // match its method), in which case we should keep quiet.
            auto& nameMap = scope.getNameMap();
            if (auto scopeIt = nameMap.find(name.text);
                scopeIt != nameMap.end() && scopeIt->second->kind == SymbolKind::MethodPrototype) {
                return false;
            }

            // If we did the lookup in a modport, check to see if the symbol actually
            // exists in the parent interface.
            auto& prevSym = scope.asSymbol();
            if (prevSym.kind != SymbolKind::Modport ||
                (symbol = prevSym.getParentScope()->find(name.text)) == nullptr) {

                // Which error we report depends on whether this is an array
                // (in which case the user needs to use an index expression instead
                // of dot access) or just some other symbol that is missing the
                // requested member.
                if (prevSym.kind == SymbolKind::GenerateBlockArray ||
                    prevSym.kind == SymbolKind::InstanceArray) {
                    result.addDiag(*context.scope, diag::DotIntoInstArray, it->dotLocation);
                }
                else {
                    auto& diag = result.addDiag(*context.scope,
                                                diag::CouldNotResolveHierarchicalPath,
                                                it->dotLocation);
                    diag << name.text;
                    diag << name.range;
                    Lookup::addTypoCorrectionNote(diag, name.text, scope);
                }
                return true;
            }

            // Variables, nets, subroutines can only be accessed via the modport.
            // Other symbols aren't permitted in a modport, so they are allowed
            // to be accessed through it as if we had accessed the interface
            // instance itself.
            if (SemanticFacts::isAllowedInModport(symbol->kind) ||
                symbol->kind == SymbolKind::Modport) {
                // This is an error, the modport disallows access.
                auto def = prevSym.getDeclaringDefinition();
                SLANG_ASSERT(def);

                auto& diag = result.addDiag(*context.scope, diag::InvalidModportAccess, name.range);
                diag << name.text;
                diag << def->name;
                diag << prevSym.name;
                return false;
            }
        }
    }

    if (!checkClassParams(name))
        return false;

    if (!checkGenblkAccess())
        return true;

    if (result.flags.has(LookupResultFlags::IsHierarchical | LookupResultFlags::IfacePort) &&
        symbol) {
        if (result.flags.has(LookupResultFlags::IsHierarchical)) {
            if (VariableSymbol::isKind(symbol->kind) &&
                symbol->as<VariableSymbol>().lifetime == VariableLifetime::Automatic) {
                // If we found an automatic variable check that we didn't try to reference it
                // hierarchically.
                result.addDiag(*context.scope, diag::AutoVariableHierarchical, name.range);
                return false;
            }
            else if (symbol->isType()) {
                // Types cannot be referenced hierarchically.
                result.addDiag(*context.scope, diag::TypeHierarchical, name.range);
                return false;
            }
        }
        result.path.emplace_back(*symbol);
    }

    result.found = symbol;
    applySelectors(name, context, result);
    return true;
}

// If the given scope is nested within the body of a virtual interface instance
// (possibly through other instances), returns that virtual interface instance.
const InstanceSymbol* getContainingVirtualInstance(const Scope& scope) {
    for (auto curr = &scope; curr; curr = curr->asSymbol().getHierarchicalParent()) {
        auto& sym = curr->asSymbol();
        if (sym.kind == SymbolKind::InstanceBody) {
            auto& body = sym.as<InstanceBodySymbol>();
            if (body.flags.has(InstanceFlags::Virtual))
                return body.parentInstance;
        }
    }
    return nullptr;
}

// Virtual interface instances aren't part of the design hierarchy, so names
// within them that reach outside the interface body can't be resolved. [25.9]
void reportVirtualIfaceHierRef(const InstanceSymbol& virtualInst, SourceRange nameRange,
                               const ASTContext& context, LookupResult& result) {
    auto& diag = result.addDiag(*context.scope, diag::VirtualIfaceHierRef, virtualInst.location);
    diag.addNote(diag::NoteHierarchicalRef, nameRange);
}

// Returns true if the lookup was ok, or if it failed in a way that allows us to continue
// looking up in other ways. Returns false if the entire lookup has failed and should be
// aborted.
bool lookupUpward(std::span<const NamePlusLoc> nameParts, const NameComponents& name,
                  const ASTContext& context, bitmask<LookupFlags> flags, LookupResult& result) {
    // Upward lookups can match either a scope name, or a module definition name (on any of the
    // instances). Imports are not considered.
    const Symbol* firstMatch = nullptr;
    const auto savedRange = result.nameRange;
    auto tryMatch = [&](const Symbol& symbol) {
        // Keep track of the first match we find; if it turns out we can't
        // resolve all of the name parts we'll move on and try elsewhere,
        // but at the end if we couldn't find a full match we'll use this to
        // provide a better error.
        if (!firstMatch)
            firstMatch = &symbol;

        result.clear();
        result.found = &symbol;
        result.nameRange = savedRange;
        return lookupDownward(nameParts, name, context, flags, result);
    };

    uint32_t upwardCount = 0;
    bool crossedInstance = false;
    const InstanceSymbol* virtualInst = nullptr;
    const Scope* scope = context.scope;
    do {
        // Search for a scope or instance target within our current scope.
        auto symbol = scope->find(name.text);
        if (symbol) {
            // Normally an upward lookup can only match the head of a hierarchical name
            // against a scope or instance target, since those are the only things we can
            // descend into.
            const bool viable = !symbol->isValue() && !symbol->isType() &&
                                (symbol->isScope() || symbol->kind == SymbolKind::Instance);

            // If we've walked up into an enclosing class, however, its members are visible
            // throughout the entire class body regardless of textual declaration order. A
            // dotted name whose head resolves to such a member -- for example a class property
            // referenced by an embedded covergroup's coverage expression -- is really an
            // implicit-this member select, so resolve it here even though the order-sensitive
            // unqualified lookup that got us to this point skipped over it.
            const bool enclosingClassMember = scope->asSymbol().kind == SymbolKind::ClassType &&
                                              symbol->isValue();

            if (viable || enclosingClassMember) {
                if (!tryMatch(*symbol))
                    return false;

                if (result.found) {
                    // Resolving a member of an enclosing class is a lexical reference within
                    // the same instance, not an upward hierarchical one, so don't count it as
                    // such (otherwise it would spuriously trigger the upward-name warning).
                    // Likewise a top-level instance named from outside of any instance
                    // (e.g. a bind directive in $unit) isn't reached by going upward.
                    const bool fromOutsideRoot = scope->asSymbol().kind == SymbolKind::Root &&
                                                 !crossedInstance;
                    result.upwardCount = enclosingClassMember || fromOutsideRoot ? 0 : upwardCount;
                    return true;
                }
            }
        }

        // Advance to the next scope, skipping to the parent instance when
        // we hit an instance body instead of going on to the compilation unit.
        symbol = &scope->asSymbol();
        if (symbol->kind != SymbolKind::InstanceBody) {
            scope = symbol->getHierarchicalParent();
        }
        else {
            auto inst = symbol->as<InstanceBodySymbol>().parentInstance;
            SLANG_ASSERT(inst);

            // If the instance's definition name matches our target name,
            // try to match from the current instance.
            scope = inst->getParentScope();
            if (inst->getDefinition().name == name.text) {
                if (!tryMatch(*inst))
                    return false;

                if (result.found) {
                    // A module naming itself always refers to its own instance,
                    // wherever that instance lives, so that isn't an upward reference.
                    result.upwardCount = crossedInstance ? upwardCount : 0;
                    return true;
                }
            }

            // Don't search beyond a virtual interface instance; the scope
            // it was created in isn't actually its parent in the hierarchy.
            if (inst->body.flags.has(InstanceFlags::Virtual)) {
                virtualInst = inst;
                break;
            }
            crossedInstance = true;
        }

        upwardCount++;
    } while (scope);

    result.clear();
    result.nameRange = savedRange;
    if (firstMatch) {
        // If we did find a match at some point, repeat that
        // lookup to provide a real error message.
        result.found = firstMatch;
        lookupDownward(nameParts, name, context, flags, result);
        return false;
    }

    if (virtualInst) {
        reportVirtualIfaceHierRef(*virtualInst, name.range, context, result);
        return false;
    }
    return true;
}

bool checkVisibility(const Symbol& symbol, const Scope& scope,
                     std::optional<SourceRange> sourceRange, LookupResult& result) {
    // All public members and all non-class symbols are visible by default.
    Visibility visibility = Lookup::getVisibility(symbol);
    if (visibility == Visibility::Public)
        return true;

    // All non-public members can only be accessed from scopes that are within a class.
    auto [lp, _] = Lookup::getContainingClass(scope);
    const Symbol& targetParent = symbol.getParentScope()->asSymbol();

    const Symbol* lookupParent = lp;
    if (lookupParent && targetParent.kind == SymbolKind::ClassType) {
        auto genericTarget = targetParent.as<ClassType>().genericClass;
        if (visibility == Visibility::Local) {
            // Local members can only be accessed from the declaring class,
            // or from any nested classes within that class.
            do {
                if (lookupParent == &targetParent)
                    return true;

                if (genericTarget && lookupParent->as<ClassType>().genericClass == genericTarget)
                    return true;

                lookupParent = &lookupParent->getParentScope()->asSymbol();
            } while (lookupParent->kind == SymbolKind::ClassType);
        }
        else {
            // Protected members can be accessed from derived classes as well,
            // in addition to nested classes within those derived classes.
            auto& targetType = targetParent.as<Type>();
            do {
                auto& sourceType = lookupParent->as<ClassType>();
                if (targetType.isAssignmentCompatible(sourceType))
                    return true;

                if (genericTarget && sourceType.genericClass == genericTarget)
                    return true;

                lookupParent = &lookupParent->getParentScope()->asSymbol();
            } while (lookupParent->kind == SymbolKind::ClassType);
        }
    }

    if (sourceRange) {
        if (symbol.kind == SymbolKind::Subroutine &&
            symbol.as<SubroutineSymbol>().flags.has(MethodFlags::Constructor)) {

            auto& diag = result.addDiag(scope, diag::InvalidConstructorAccess, *sourceRange);
            diag << targetParent.name;
            if (visibility == Visibility::Local)
                diag << LexerFacts::getTokenKindText(TokenKind::LocalKeyword);
            else
                diag << LexerFacts::getTokenKindText(TokenKind::ProtectedKeyword);

            diag.addNote(diag::NoteDeclarationHere, symbol.location);
        }
        else {
            auto code = visibility == Visibility::Local ? diag::LocalMemberAccess
                                                        : diag::ProtectedMemberAccess;
            auto& diag = result.addDiag(scope, code, *sourceRange);
            diag << symbol.name << targetParent.name;
            diag.addNote(diag::NoteDeclarationHere, symbol.location);
        }
    }

    return false;
}

// Finds a member of a covergroup body, coverpoint, or cross. Its built-in methods aren't
// declared in its scope, but they can be selected from it [19.8] when no member has the
// same name. Bins can't be selected; they're only named in binsof expressions [19.6].
const Symbol* findCoverMember(const Scope& scope, std::string_view name) {
    auto member = scope.find(name);
    if (member && member->kind != SymbolKind::CoverageBin)
        return member;

    return CovergroupBodySymbol::findBuiltInMethod(scope, name);
}

bool resolveColonNames(SmallVectorBase<NamePlusLoc>& nameParts, int colonParts,
                       NameComponents& name, bitmask<LookupFlags> flags, LookupResult& result,
                       const ASTContext& context) {
    // We only get here without a following name if the prefix is a 'super' handle.
    if (nameParts.empty()) {
        result.found = nullptr;
        result.addDiag(*context.scope, diag::SuperWithoutMember, name.range);
        return false;
    }

    // Unwrap the symbol if it's a type parameter, and bail early if it's an error type.
    const Symbol* symbol = std::exchange(result.found, nullptr);
    const Symbol* prefixSymbol = symbol;
    const bool restrictedPrefix = symbol && isRestrictedScopePrefix(*symbol);
    if (symbol) {
        symbol = unwrapTypeParam(*context.scope, symbol);
        if (!symbol)
            return false;
    }

    auto isCovergroup = [&](const Symbol& symbol) {
        switch (symbol.kind) {
            case SymbolKind::Coverpoint:
            case SymbolKind::CoverCross:
                return true;
            default:
                return symbol.isType() && symbol.as<Type>().isCovergroup();
        }
    };

    // If the prefix name resolved normally to a class object, use that. Otherwise we need
    // to look for a package with the corresponding name.
    bool lookForPackage = symbol == nullptr;
    if (symbol) {
        auto isClass = isClassType(*symbol);
        if (!isClass.has_value())
            return false;

        lookForPackage = !isClass.value() && !isCovergroup(*symbol);
    }

    if (lookForPackage) {
        symbol = context.getCompilation().getPackage(name.text, *context.scope);
        if (!symbol) {
            if (!context.scope->isUninstantiated()) {
                if (prefixSymbol &&
                    (prefixSymbol->isType() || prefixSymbol->kind == SymbolKind::TypeParameter)) {
                    // The name was found but isn't a class.
                    auto& diag = result.addDiag(*context.scope, diag::NotAClass, name.range);
                    diag << name.text;
                    diag.addNote(diag::NoteDeclarationHere, prefixSymbol->location);
                }
                else {
                    result.addDiag(*context.scope, diag::UnknownClassOrPackage, name.range)
                        << name.text;
                }
            }
            return false;
        }
        result.path.emplace_back(*symbol);
    }

    auto validateSymbol = [&](bool isLast) {
        if (symbol->kind == SymbolKind::GenericClassDef) {
            if (name.paramAssignments) {
                // We have param assignments, so use that to get the specialization.
                auto& type = symbol->as<GenericClassDefSymbol>().getSpecialization(
                    context, *name.paramAssignments);
                if (type.isError())
                    return false;

                symbol = &type;
                name.paramAssignments = nullptr;
            }
            else if (!isLast) {
                // If this is the last component in the colon resolution chain we can use the
                // default specialization, so we'll just return the generic class def and let
                // our caller do that for us.
                //
                // Otherwise, the unadorned generic class name here is not allowed if we're
                // outside the context of the class itself. If we're within the class, it refers
                // to the "current" specialization, not the default specialization.
                auto [parent, _] = Lookup::getContainingClass(*context.scope);
                if (parent && parent->genericClass == symbol) {
                    symbol = parent;
                }
                else {
                    // Other tools accept this and use the default specialization,
                    // so the diagnostic can be downgraded.
                    auto& genericClass = symbol->as<GenericClassDefSymbol>();
                    symbol = genericClass.getDefaultSpecialization(*context.scope);
                    if (!symbol) {
                        result.addDiag(*context.scope, diag::NoDefaultSpecialization, name.range)
                            << genericClass.name;
                        return false;
                    }

                    result.addDiag(*context.scope, diag::GenericClassScopeResolution, name.range);
                }
            }
        }
        else if (name.paramAssignments) {
            if (!reportNotAGenericClass(*context.scope, *symbol, *name.paramAssignments, name.range,
                                        result)) {
                return false;
            }
            name.paramAssignments = nullptr;
        }

        // Check its visibility. The last scoped segment becomes the lookup
        // result, which gets checked when it's unwrapped, so don't report twice.
        if (!isLast)
            checkVisibility(*symbol, *context.scope, name.range, result);

        return true;
    };

    while (colonParts--) {
        if (!name.selectors.empty()) {
            Token first = name.selectors.front()->getFirstToken();
            Token last = name.selectors.back()->getLastToken();

            result.addDiag(*context.scope, diag::InvalidScopeIndexExpression,
                           {first.location(), last.location()});
            return false;
        }

        auto& part = nameParts.back();
        symbol = unwrapTypeParam(*context.scope, symbol);
        if (!symbol)
            return false;

        if (symbol->kind != SymbolKind::Package) {
            auto isClass = isClassType(*symbol);
            if (!isClass.has_value())
                return false;

            if (!isClass.value() && !isCovergroup(*symbol)) {
                auto& diag = result.addDiag(*context.scope, diag::NotAClass, part.dotLocation);
                diag << name.range;
                diag << symbol->name;
                diag.addNote(diag::NoteDeclarationHere, symbol->location);
                return false;
            }
        }

        if (!validateSymbol(false))
            return false;

        name = part.name;
        if (name.text.empty())
            return false;

        if (symbol->isType()) {
            if (symbol->kind == SymbolKind::TypeAlias)
                context.getCompilation().noteReference(*symbol);

            symbol = &symbol->as<Type>().getCanonicalType();
        }

        const Symbol* savedSymbol = symbol;
        result.classQualifier = symbol->kind == SymbolKind::ClassType ? &symbol->as<ClassType>()
                                                                      : nullptr;
        if (symbol->kind == SymbolKind::Package) {
            symbol = symbol->as<PackageSymbol>().findForImport(name.text);
            result.flags |= LookupResultFlags::WasImported;
        }
        else if (symbol->kind == SymbolKind::CovergroupType) {
            symbol = findCoverMember(symbol->as<CovergroupType>().getBody(), name.text);
        }
        else if (symbol->kind == SymbolKind::Coverpoint || symbol->kind == SymbolKind::CoverCross) {
            symbol = findCoverMember(symbol->as<Scope>(), name.text);
        }
        else {
            symbol = symbol->as<Scope>().find(name.text);
        }

        if (!symbol) {
            // Don't report missing members of a class whose base class failed
            // to resolve, since the member may be expected to come from that base.
            // This is common for classes that inherit from a type parameter,
            // which is invalid in the uninstantiated version of a generic class.
            if (savedSymbol->kind == SymbolKind::ClassType &&
                savedSymbol->as<ClassType>().hasInvalidBaseClass()) {
                return false;
            }

            DiagCode code = diag::UnknownClassMember;
            const Scope* searchScope;
            if (savedSymbol->kind == SymbolKind::Package) {
                code = diag::UnknownPackageMember;
                searchScope = &savedSymbol->as<Scope>();
            }
            else if (savedSymbol->kind == SymbolKind::CovergroupType) {
                code = diag::UnknownCovergroupMember;
                searchScope = &savedSymbol->as<CovergroupType>().getBody();
            }
            else {
                searchScope = &savedSymbol->as<Scope>();
            }

            auto& diag = result.addDiag(*context.scope, code, part.dotLocation);
            diag << name.text;
            diag << name.range;
            diag << savedSymbol->name;
            Lookup::addTypoCorrectionNote(diag, name.text, *searchScope);
            return false;
        }

        nameParts.pop_back();
    }

    if (!validateSymbol(true))
        return false;

    // The initial symbol found cannot be resolved via a forward typedef (i.e. "incomplete")
    // unless this is within a typedef declaration.
    if (result.flags.has(LookupResultFlags::FromForwardTypedef) &&
        !flags.has(LookupFlags::AllowIncompleteForwardTypedefs) && symbol->isType()) {
        result.flags &= ~LookupResultFlags::FromForwardTypedef;
        result.addDiag(*context.scope, diag::ScopeIncompleteTypedef, name.range);
    }

    // Likewise, a type can't be selected through a type parameter or interface-based
    // typedef prefix outside of those contexts [8.23]. Unlike forward typedefs, the
    // type operator and type parameter values are allowed here in every language version.
    if (restrictedPrefix && !flags.has(LookupFlags::AllowIncompleteForwardTypedefs) &&
        !context.flags.has(ASTFlags::TypeOperator | ASTFlags::TypeParameterValue) &&
        symbol->isType()) {
        result.addDiag(*context.scope, diag::ScopeRestrictedPrefix, name.range);
    }

    result.found = symbol;
    return lookupDownward(nameParts, name, context, flags, result);
}

void unwrapResult(const Scope& scope, LookupResult& result, bool unwrapGenericClasses = true) {
    if (!result.found)
        return;

    // Hierarchical and scoped names can reach a symbol whose type is still being resolved,
    // which means it's being used from within its own definition. (Simple names have
    // already been checked, since they need to account for declaration order.)
    auto declaredType = result.found->getDeclaredType();
    if (declaredType && declaredType->isEvaluating()) {
        auto& diag = result.addDiag(scope, diag::RecursiveDefinition, result.nameRange);
        diag << result.found->name;
        diag.addNote(diag::NoteDeclarationHere, result.found->location);
        result.found = nullptr;
        return;
    }

    checkVisibility(*result.found, scope, result.nameRange, result);

    // Unwrap type parameters into their target type alias.
    if (result.found->kind == SymbolKind::TypeParameter) {
        scope.getCompilation().noteReference(*result.found);

        result.found = &result.found->as<TypeParameterSymbol>().getTypeAlias();
        result.flags |= LookupResultFlags::FromTypeParam;
    }
    else if (result.found->kind == SymbolKind::TypeAlias) {
        scope.getCompilation().noteReference(*result.found);
    }

    // If the found symbol is a generic class, unwrap into
    // the default specialization (if possible).
    if (result.found->kind == SymbolKind::GenericClassDef && unwrapGenericClasses) {
        auto& genericClass = result.found->as<GenericClassDefSymbol>();
        result.found = genericClass.getDefaultSpecialization(scope);

        if (!result.found) {
            result.addDiag(scope, diag::NoDefaultSpecialization, result.nameRange)
                << genericClass.name;
            return;
        }
    }

    if (result.flags.has(LookupResultFlags::WasImported)) {
        // If the symbol was imported from a package, check if it is actually
        // declared within an anonymous program within that package and if so,
        // check whether we're allowed to reference it from our source scope.
        auto parent = result.found->getParentScope();
        while (parent) {
            auto& parentSym = parent->asSymbol();
            if (parentSym.kind == SymbolKind::Package)
                break;

            if (parentSym.kind == SymbolKind::AnonymousProgram) {
                if (!isInProgram(scope.asSymbol())) {
                    auto& diag = result.addDiag(scope, diag::IllegalReferenceToProgramItem,
                                                result.nameRange);
                    diag.addNote(diag::NoteDeclarationHere, result.found->location);
                }
                break;
            }

            parent = parentSym.getParentScope();
        }
    }
    else if (result.flags.has(LookupResultFlags::IsHierarchical)) {
        // Hierarchical references are not allowed from within packages
        // unless the target symbol is also within the same package.
        auto pkg = getContainingPackage(scope.asSymbol());
        if (pkg && getContainingPackage(*result.found) != pkg)
            result.addDiag(scope, diag::HierarchicalFromPackage, result.nameRange);
    }
    else if (auto parent = result.found->getParentScope();
             parent && parent->asSymbol().kind == SymbolKind::CompilationUnit) {
        // Compilation unit items are not allowed to be referenced from a package.
        if (getContainingPackage(scope.asSymbol())) {
            auto& diag = result.addDiag(scope, diag::CompilationUnitFromPackage, result.nameRange);
            diag.addNote(diag::NoteDeclarationHere, result.found->location);
        }
    }
}

const Symbol* findThisHandle(const Scope& scope, bitmask<LookupFlags> flags, SourceRange range,
                             LookupResult& result) {
    if (flags.has(LookupFlags::TypeReference)) {
        // type(this) is allowed to work anywhere within a class, regardless of whether
        // it's a static context or not.
        auto parent = &scope.asSymbol();
        while (parent->kind != SymbolKind::ClassType && parent->kind != SymbolKind::InstanceBody) {
            auto parentScope = parent->getParentScope();
            if (!parentScope)
                break;
            parent = &parentScope->asSymbol();
        }

        if (parent->kind == SymbolKind::ClassType)
            return &parent->as<ClassType>();
    }
    else {
        // Find the parent method, if we can. Enum value initializers are bound
        // inside the enum type, which is nested in whatever declared it.
        const Symbol* parent = &scope.asSymbol();
        while (parent->kind == SymbolKind::StatementBlock ||
               parent->kind == SymbolKind::RandSeqProduction ||
               parent->kind == SymbolKind::EnumType) {
            auto parentScope = parent->getParentScope();
            SLANG_ASSERT(parentScope);
            parent = &parentScope->asSymbol();
        }

        if (parent->kind == SymbolKind::Subroutine) {
            auto& sub = parent->as<SubroutineSymbol>();
            if (sub.thisVar)
                return sub.thisVar;
        }
        else if (parent->kind == SymbolKind::MethodPrototype) {
            // Default argument expressions in an extern method prototype are evaluated
            // in the prototype's scope. Allow 'this' if the prototype is non-static.
            auto& proto = parent->as<MethodPrototypeSymbol>();
            if (!proto.flags.has(MethodFlags::Static)) {
                auto parentScope = parent->getParentScope();
                if (parentScope && parentScope->asSymbol().kind == SymbolKind::ClassType)
                    return parentScope->asSymbol().as<ClassType>().thisVar;
            }
        }
        else if (parent->kind == SymbolKind::ConstraintBlock) {
            auto thisVar = parent->as<ConstraintBlockSymbol>().thisVar;
            if (thisVar)
                return thisVar;
        }
        else if (parent->kind == SymbolKind::ClassType &&
                 !flags.has(LookupFlags::StaticInitializer)) {
            return parent->as<ClassType>().thisVar;
        }
        else {
            // 'this' is also allowed within covergroups embedded in classes [8.11].
            auto isCoverScope = [](const Symbol& sym) {
                switch (sym.kind) {
                    case SymbolKind::CovergroupBody:
                    case SymbolKind::CovergroupType:
                    case SymbolKind::Coverpoint:
                    case SymbolKind::CoverCross:
                    case SymbolKind::CoverCrossBody:
                        return true;
                    default:
                        return false;
                }
            };

            if (isCoverScope(*parent)) {
                while (isCoverScope(*parent)) {
                    auto parentScope = parent->getParentScope();
                    if (!parentScope)
                        break;
                    parent = &parentScope->asSymbol();
                }

                if (parent->kind == SymbolKind::ClassType)
                    return parent->as<ClassType>().thisVar;
            }
        }
    }

    result.addDiag(scope, diag::InvalidThisHandle, range);
    return nullptr;
}

const Symbol* findSuperHandle(const Scope& scope, bitmask<LookupFlags> flags, SourceRange range,
                              LookupResult& result) {
    auto [parent, inStatic] = Lookup::getContainingClass(scope);
    if (!parent) {
        result.addDiag(scope, diag::SuperOutsideClass, range);
        return nullptr;
    }

    if (inStatic || flags.has(LookupFlags::StaticInitializer)) {
        result.addDiag(scope, diag::InvalidSuperHandle, range);
        return nullptr;
    }

    auto base = parent->getBaseClass();
    if (!base && !parent->name.empty()) {
        result.addDiag(scope, diag::SuperNoBase, range) << parent->name;
        return nullptr;
    }

    return base;
}

bool withinCovergroup(const Symbol& symbol, const Scope& initialScope) {
    const Scope* nextScope = &initialScope;
    do {
        switch (nextScope->asSymbol().kind) {
            case SymbolKind::CovergroupType:
            case SymbolKind::CovergroupBody:
            case SymbolKind::Coverpoint:
            case SymbolKind::CoverCross:
            case SymbolKind::CoverCrossBody:
                if (symbol.getParentScope() == nextScope)
                    return true;

                nextScope = nextScope->asSymbol().getParentScope();
                break;
            case SymbolKind::StatementBlock:
                // Coverage options with inline enums are bound in a temporary
                // unnamed block; look through it to the covergroup scope.
                if (!nextScope->asSymbol().name.empty())
                    return false;
                nextScope = nextScope->asSymbol().getParentScope();
                break;
            default:
                nextScope = nullptr;
                break;
        }
    } while (nextScope);

    return false;
}

} // namespace

void Lookup::name(const NameSyntax& syntax, const ASTContext& context, bitmask<LookupFlags> flags,
                  LookupResult& result) {
    auto& scope = *context.scope;
    result.nameRange = syntax.sourceRange();

    NameComponents name;
    switch (syntax.kind) {
        case SyntaxKind::IdentifierName:
        case SyntaxKind::IdentifierSelectName:
        case SyntaxKind::ClassName:
            name = syntax;
            break;
        case SyntaxKind::ScopedName:
            // Handle qualified names separately.
            qualified(syntax.as<ScopedNameSyntax>(), context, flags, result);
            unwrapResult(scope, result);
            if (flags.has(LookupFlags::NoSelectors))
                result.errorIfSelectors(context);
            return;
        case SyntaxKind::ThisHandle:
            result.found = findThisHandle(scope, flags, result.nameRange, result);
            return;
        case SyntaxKind::SystemName: {
            // If this is a system name, look up directly in the compilation.
            Token nameToken = syntax.as<SystemNameSyntax>().systemIdentifier;
            result.found = nullptr;

            if (auto knownNameId = nameToken.systemName();
                knownNameId != KnownSystemName::Unknown) {
                result.systemSubroutine = scope.getCompilation().getSystemSubroutine(knownNameId);
            }
            else {
                result.systemSubroutine = scope.getCompilation().getSystemSubroutine(
                    nameToken.valueText());
            }

            if (!result.systemSubroutine) {
                result.addDiag(scope, diag::UnknownSystemName, nameToken.range())
                    << nameToken.valueText();
            }
            return;
        }
        case SyntaxKind::RootScope:
            if (!flags.has(LookupFlags::AllowRoot)) {
                auto tok = syntax.getFirstToken();
                result.addDiag(scope, diag::ExpectedToken,
                               tok.location() + tok.valueText().length())
                    << "."sv;
                return;
            }
            result.found = &scope.getCompilation().getRoot();
            return;
        case SyntaxKind::UnitScope:
            if (!flags.has(LookupFlags::AllowUnit)) {
                auto tok = syntax.getFirstToken();
                result.addDiag(scope, diag::ExpectedToken,
                               tok.location() + tok.valueText().length())
                    << "::"sv;
                return;
            }
            result.found = scope.getCompilationUnit();
            return;
        case SyntaxKind::ConstructorName:
            result.addDiag(scope, diag::UnexpectedNameToken, result.nameRange)
                << syntax.getFirstToken().valueText();
            result.found = nullptr;
            return;
        case SyntaxKind::LocalScope:
            // This can only happen in error scenarios, where the parser has
            // already issued a diagnostic.
            result.found = nullptr;
            return;
        case SyntaxKind::SuperHandle:
            // Unlike 'this', 'super' is only valid as the prefix of a member name.
            result.addDiag(scope, diag::SuperWithoutMember, result.nameRange);
            return;
        case SyntaxKind::ArrayUniqueMethod:
        case SyntaxKind::ArrayAndMethod:
        case SyntaxKind::ArrayOrMethod:
        case SyntaxKind::ArrayXorMethod:
            // These error cases can't happen here because the parser will always
            // wrap them into a scoped name.
        default:
            SLANG_UNREACHABLE;
    }

    // If the parser added a missing identifier token, it already issued an appropriate error.
    if (name.text.empty())
        return;

    // Perform the lookup.
    unqualifiedImpl(scope, name.text, context.getLocation(), name.range, flags, {}, result, scope,
                    &syntax);

    if (!result.found) {
        // Don't search upward if we already found the name but couldn't use it
        // (e.g. a function whose return type is still being resolved), since
        // we'd just find the same symbol again.
        if (!result.hasError() && !flags.has(LookupFlags::Type)) {
            // Names of tasks, functions, named blocks, and generate blocks are also
            // searched for upward through the hierarchy [23.8], even when they're
            // simple identifiers, such as a function call, a task called without
            // parentheses, or the target of a disable statement. Other tools also
            // find named sequences and properties instantiated with arguments, and
            // instances named as the scope arguments of some system tasks.
            LookupResult originalResult = result;
            if (!lookupUpward({}, name, context, flags, result))
                return;

            // Only take those kinds of symbols, and only from a parent instance;
            // anything in our own instance was already considered by the normal
            // lookup rules. If we're not in an instance at all (e.g. a class
            // declared in the compilation unit) then anything found is upward.
            auto getBody = [](const Scope* scope) -> const Symbol* {
                while (scope && scope->asSymbol().kind != SymbolKind::InstanceBody)
                    scope = scope->asSymbol().getParentScope();
                return scope ? &scope->asSymbol() : nullptr;
            };

            auto ourBody = getBody(&scope);

            auto isUpwardKind = [&](SymbolKind kind) {
                switch (kind) {
                    case SymbolKind::Subroutine:
                    case SymbolKind::StatementBlock:
                    case SymbolKind::GenerateBlock:
                    case SymbolKind::GenerateBlockArray:
                        return true;
                    case SymbolKind::Sequence:
                    case SymbolKind::Property:
                        return flags.has(LookupFlags::HasArguments);
                    case SymbolKind::Instance:
                    case SymbolKind::InstanceArray:
                        return flags.has(LookupFlags::AllowUpwardInstances);
                    default:
                        return false;
                }
            };

            if (!result.found || (ourBody && getBody(result.found->getParentScope()) == ourBody) ||
                !isUpwardKind(result.found->kind)) {
                result = std::move(originalResult);
            }
        }

        if (!result.found && !result.hasError())
            reportUndeclared(scope, name.text, name.range, flags, false, result);
    }

    if (result.found && name.paramAssignments) {
        if (result.found->kind != SymbolKind::GenericClassDef) {
            if (!reportNotAGenericClass(scope, *result.found, *name.paramAssignments,
                                        syntax.sourceRange(), result)) {
                result.found = nullptr;
            }
        }
        else {
            auto& classDef = result.found->as<GenericClassDefSymbol>();
            result.found = &classDef.getSpecialization(context, *name.paramAssignments);
        }
    }

    unwrapResult(scope, result);
    if (!name.selectors.empty() && result.found &&
        (result.found->kind == SymbolKind::InstanceArray ||
         result.found->kind == SymbolKind::GenerateBlockArray)) {
        result.path.emplace_back(*result.found);
    }
    applySelectors(name, context, result);
    if (flags.has(LookupFlags::NoSelectors))
        result.errorIfSelectors(context);

    if (result.found && result.upwardCount > 0)
        result.addDiag(scope, diag::UpwardHierarchicalName, name.range) << name.text;
}

const Symbol* Lookup::unqualified(const Scope& scope, std::string_view name,
                                  bitmask<LookupFlags> flags) {
    if (name.empty())
        return nullptr;

    LookupResult result;
    result.nameRange = SourceRange::NoLocation;
    unqualifiedImpl(scope, name, LookupLocation::max, std::nullopt, flags, {}, result, scope,
                    nullptr);

    SLANG_ASSERT(result.selectors.empty());
    unwrapResult(scope, result, /* unwrapGenericClasses */ false);

    return result.found;
}

const Symbol* Lookup::unqualifiedAt(const Scope& scope, std::string_view name,
                                    LookupLocation location, SourceRange sourceRange,
                                    bitmask<LookupFlags> flags) {
    if (name.empty())
        return nullptr;

    LookupResult result;
    result.nameRange = sourceRange;
    unqualifiedImpl(scope, name, location, sourceRange, flags, {}, result, scope, nullptr);

    SLANG_ASSERT(result.selectors.empty());
    unwrapResult(scope, result, /* unwrapGenericClasses */ false);

    if (!result.found && !result.hasError())
        reportUndeclared(scope, name, sourceRange, flags, false, result);

    if (result.hasError())
        scope.getCompilation().addDiagnostics(result.getDiagnostics());

    return result.found;
}

static const Symbol* selectSingleChild(const Symbol& symbol, const BitSelectSyntax& syntax,
                                       const ASTContext& context, LookupResult& result) {
    auto index = context.evalInteger(*syntax.expr);
    if (!index)
        return nullptr;

    if (symbol.kind == SymbolKind::InstanceArray) {
        auto& array = symbol.as<InstanceArraySymbol>();
        if (array.elements.empty())
            return nullptr;

        if (!array.range.containsPoint(*index)) {
            auto& diag = result.addDiag(*context.scope, diag::ScopeIndexOutOfRange,
                                        syntax.sourceRange());
            diag << *index;
            diag.addNote(diag::NoteDeclarationHere, symbol.location);
            return nullptr;
        }

        int32_t translated = *index - array.range.lower();
        auto child = array.elements[size_t(translated)];
        result.path.emplace_back(*child, translated);
        return child;
    }
    else {
        auto& array = symbol.as<GenerateBlockArraySymbol>();
        if (!array.valid)
            return nullptr;

        int32_t idx = 0;
        for (auto entry : array.entries) {
            if (auto entryIdx = entry->getArrayIndex(); entryIdx && *entryIdx == *index) {
                result.path.emplace_back(*entry, idx);
                return entry;
            }
            idx++;
        }

        auto& diag = result.addDiag(*context.scope, diag::ScopeIndexOutOfRange,
                                    syntax.sourceRange());
        diag << *index;
        diag.addNote(diag::NoteDeclarationHere, symbol.location);
        return nullptr;
    }
}

static const Symbol* selectChildRange(const InstanceArraySymbol& array,
                                      const RangeSelectSyntax& syntax, const ASTContext& context,
                                      LookupResult& result) {
    if (array.elements.empty())
        return nullptr;

    // Evaluate both sides of the range.
    auto left = context.evalInteger(*syntax.left);
    auto right = context.evalInteger(*syntax.right);
    if (!left || !right)
        return nullptr;

    ConstantRange selRange;
    if (syntax.kind == SyntaxKind::SimpleRangeSelect) {
        selRange = {*left, *right};
        if (selRange.isDescending() != array.range.isDescending() && selRange.width() > 1) {
            auto& diag = result.addDiag(*context.scope, diag::InstanceArrayOrderMismatch,
                                        syntax.sourceRange());
            diag << selRange.left << selRange.right;
            diag << array.range.left << array.range.right;
            return nullptr;
        }
    }
    else {
        if (*right <= 0) {
            result.addDiag(*context.scope, diag::ValueMustBePositive, syntax.right->sourceRange());
            return nullptr;
        }

        auto range = ConstantRange::getIndexedRange(*left, *right, array.range.isDescending(),
                                                    syntax.kind ==
                                                        SyntaxKind::AscendingRangeSelect);
        if (!range) {
            result.addDiag(*context.scope, diag::RangeWidthOverflow, syntax.sourceRange());
            return nullptr;
        }

        selRange = *range;
    }

    if (!array.range.containsPoint(selRange.left) || !array.range.containsPoint(selRange.right)) {
        auto& diag = result.addDiag(*context.scope, diag::BadInstanceArrayRange,
                                    syntax.sourceRange());
        diag << selRange.left << selRange.right;
        diag << array.range.left << array.range.right;
        return nullptr;
    }

    int32_t begin = selRange.left - array.range.lower();
    int32_t end = selRange.right - array.range.lower();
    if (begin > end)
        std::swap(begin, end);

    auto elems = array.elements.subspan(size_t(begin), size_t(end - begin) + 1);

    ConstantRange newRange{int32_t(selRange.width()) - 1, 0};
    if (!selRange.isDescending())
        newRange = newRange.reverse();

    // Create a placeholder array symbol that will hold this new sliced array.
    auto& comp = context.getCompilation();
    auto children = comp.emplace<InstanceArraySymbol>(comp, ""sv, syntax.getFirstToken().location(),
                                                      elems, newRange);
    result.path.emplace_back(*children, std::pair(begin, end));
    return children;
}

const Symbol* Lookup::selectChild(const Symbol& initialSymbol,
                                  std::span<const ElementSelectSyntax* const> selectors,
                                  const ASTContext& context, LookupResult& result) {
    const Symbol* symbol = &initialSymbol;
    const SyntaxNode* prevRangeSelect = nullptr;
    for (const ElementSelectSyntax* syntax : selectors) {
        if (symbol->kind != SymbolKind::InstanceArray &&
            symbol->kind != SymbolKind::GenerateBlockArray) {
            // I think it's safe to assume that the symbol name here will not be empty
            // because if it was, it'd be an instance array or generate array.
            auto& diag = result.addDiag(*context.scope, diag::ScopeNotIndexable,
                                        syntax->sourceRange());
            diag << symbol->name;
            diag.addNote(diag::NoteDeclarationHere, symbol->location);
            return nullptr;
        }

        auto selectorError = [&]() -> const Symbol* {
            result.addDiag(*context.scope, diag::InvalidScopeIndexExpression,
                           syntax->sourceRange());
            return nullptr;
        };

        if (!syntax->selector)
            return selectorError();

        if (prevRangeSelect) {
            result.addDiag(*context.scope, diag::SelectAfterRangeSelect, syntax->sourceRange())
                << prevRangeSelect->sourceRange();
            return nullptr;
        }

        switch (syntax->selector->kind) {
            case SyntaxKind::BitSelect:
                symbol = selectSingleChild(*symbol, syntax->selector->as<BitSelectSyntax>(),
                                           context, result);
                if (!symbol)
                    return nullptr;
                break;
            case SyntaxKind::SimpleRangeSelect:
            case SyntaxKind::AscendingRangeSelect:
            case SyntaxKind::DescendingRangeSelect:
                prevRangeSelect = syntax;
                if (symbol->kind != SymbolKind::InstanceArray)
                    return selectorError();

                symbol = selectChildRange(symbol->as<InstanceArraySymbol>(),
                                          syntax->selector->as<RangeSelectSyntax>(), context,
                                          result);
                if (!symbol)
                    return nullptr;
                break;
            default:
                SLANG_UNREACHABLE;
        }
    }

    return symbol;
}

void Lookup::selectChild(const Type& virtualInterface, SourceRange range,
                         std::span<const LookupResult::Selector> selectors,
                         const ASTContext& context, LookupResult& result) {
    NameComponents unused;
    SmallVector<NamePlusLoc, 4> nameParts;
    SmallVector<const ElementSelectSyntax*> elementSelects;
    auto& comp = context.getCompilation();

    for (auto& selector : std::views::reverse(selectors)) {
        if (auto memberSel = std::get_if<LookupResult::MemberSelector>(&selector)) {
            NamePlusLoc npl;
            npl.dotLocation = memberSel->dotLocation;
            npl.name.text = memberSel->name;
            npl.name.range = memberSel->nameRange;
            std::ranges::reverse(elementSelects); // reverse the element selects since we initially
                                                  // saw them in reverse order
            npl.name.selectors = elementSelects.copy(comp);

            nameParts.push_back(npl);
            elementSelects.clear();
        }
        else {
            elementSelects.push_back(std::get<const ElementSelectSyntax*>(selector));
        }
    }

    if (context.flags.has(ASTFlags::NonProcedural))
        context.addDiag(diag::DynamicNotProcedural, range);

    auto& vit = virtualInterface.getCanonicalType().as<VirtualInterfaceType>();
    if (vit.modport)
        result.found = vit.modport;
    else
        result.found = &vit.iface;

    result.nameRange = range;
    if (!selectors.empty()) {
        auto& last = selectors.back();
        if (auto memberSel = std::get_if<LookupResult::MemberSelector>(&last)) {
            result.nameRange = {range.start(), memberSel->nameRange.end()};
        }
        else {
            result.nameRange = {range.start(),
                                std::get<const ElementSelectSyntax*>(last)->sourceRange().end()};
        }
    }

    lookupDownward(nameParts, unused, context, LookupFlags::None, result);
}

const ClassType* Lookup::findClass(const NameSyntax& className, const ASTContext& context,
                                   std::optional<DiagCode> requireInterfaceClass) {
    bitmask<LookupFlags> flags = LookupFlags::Type | LookupFlags::NoSelectors;
    if (context.flags.has(ASTFlags::BindInstantiation))
        flags |= LookupFlags::DisallowWildcardImport;

    LookupResult result;
    Lookup::name(className, context, flags, result);
    result.reportDiags(context);
    if (!result.found)
        return nullptr;

    if (requireInterfaceClass) {
        if (result.flags.has(LookupResultFlags::FromTypeParam)) {
            context.addDiag(diag::IfaceExtendTypeParam, className.sourceRange());
            return nullptr;
        }

        if (result.flags.has(LookupResultFlags::FromForwardTypedef)) {
            context.addDiag(diag::IfaceExtendIncomplete, className.sourceRange());
            return nullptr;
        }
    }

    if (!result.found->isType() || !result.found->as<Type>().isClass()) {
        if (!result.found->isType() || !result.found->as<Type>().isError())
            context.addDiag(diag::NotAClass, className.sourceRange()) << result.found->name;
        return nullptr;
    }

    auto& classType = result.found->as<Type>().getCanonicalType().as<ClassType>();

    if (requireInterfaceClass && !classType.isInterface) {
        context.addDiag(*requireInterfaceClass, className.sourceRange()) << classType.name;
        return nullptr;
    }

    return &classType;
}

std::pair<const ClassType*, bool> Lookup::getContainingClass(const Scope& scope) {
    auto isClassElem = [](SymbolKind kind) {
        switch (kind) {
            case SymbolKind::StatementBlock:
            case SymbolKind::Subroutine:
            case SymbolKind::MethodPrototype:
            case SymbolKind::ConstraintBlock:
            case SymbolKind::RandSeqProduction:
            case SymbolKind::CovergroupBody:
            case SymbolKind::CovergroupType:
            case SymbolKind::Coverpoint:
            case SymbolKind::CoverCross:
            case SymbolKind::CoverCrossBody:
            case SymbolKind::EnumType:
                return true;
            default:
                return false;
        }
    };

    const Symbol* parent = &scope.asSymbol();
    bool inStatic = false;
    while (isClassElem(parent->kind)) {
        if (parent->kind == SymbolKind::Subroutine) {
            // Remember whether this was a static class method.
            if (parent->as<SubroutineSymbol>().flags.has(MethodFlags::Static))
                inStatic = true;
        }
        else if (parent->kind == SymbolKind::MethodPrototype) {
            if (parent->as<MethodPrototypeSymbol>().flags.has(MethodFlags::Static))
                inStatic = true;
        }

        auto parentScope = parent->getParentScope();
        SLANG_ASSERT(parentScope);
        parent = &parentScope->asSymbol();
    }

    if (parent->kind == SymbolKind::ClassType)
        return {&parent->as<ClassType>(), inStatic};

    return {nullptr, inStatic};
}

Visibility Lookup::getVisibility(const Symbol& symbol) {
    switch (symbol.kind) {
        case SymbolKind::MethodPrototype:
            return symbol.as<MethodPrototypeSymbol>().visibility;
        case SymbolKind::ClassProperty:
            return symbol.as<ClassPropertySymbol>().visibility;
        case SymbolKind::Subroutine:
            return symbol.as<SubroutineSymbol>().visibility;
        case SymbolKind::TypeAlias:
            return symbol.as<TypeAliasType>().visibility;
        default:
            return Visibility::Public;
    }
}

bool Lookup::isVisibleFrom(const Symbol& symbol, const Scope& scope) {
    LookupResult result;
    return checkVisibility(symbol, scope, std::nullopt, result);
}

bool Lookup::isAccessibleFrom(const Symbol& target, const Symbol& sourceScope) {
    auto& parentScope = target.getParentScope()->asSymbol();
    if (&sourceScope == &parentScope)
        return true;

    if (parentScope.kind != SymbolKind::ClassType)
        return false;

    // Members of interface classes are never accessible without a handle;
    // implementing an interface class doesn't inherit anything (LRM 8.26.2),
    // and interface classes themselves have no method bodies.
    auto& targetType = parentScope.as<ClassType>();
    if (targetType.isInterface)
        return false;

    auto& sourceType = sourceScope.as<Type>();
    return targetType.isAssignmentCompatible(sourceType);
}

bool Lookup::isNestedWithin(const Scope& scope, const Symbol& outer) {
    const Scope* curr = &scope;
    do {
        if (&curr->asSymbol() == &outer)
            return true;
        curr = curr->asSymbol().getParentScope();
    } while (curr);
    return false;
}

bool Lookup::ensureVisible(const Symbol& symbol, const ASTContext& context,
                           std::optional<SourceRange> sourceRange) {
    LookupResult result;
    if (checkVisibility(symbol, *context.scope, sourceRange, result))
        return true;

    result.reportDiags(context);
    return false;
}

bool Lookup::ensureAccessible(const Symbol& symbol, const ASTContext& context,
                              std::optional<SourceRange> sourceRange) {
    if (context.randomizeDetails && context.randomizeDetails->classType &&
        Lookup::isAccessibleFrom(symbol, context.randomizeDetails->classType->asSymbol())) {
        return true;
    }

    auto [parent, inStatic] = getContainingClass(*context.scope);
    if (parent && !isAccessibleFrom(symbol, *parent) && !withinCovergroup(symbol, *context.scope)) {
        if (sourceRange) {
            auto& targetClass = symbol.getParentScope()->asSymbol();
            if (parent->name.empty() || targetClass.name.empty()) {
                // Classes without names are the result of a parse error,
                // so use the diagnostic that doesn't need to name them.
                context.addDiag(diag::NonStaticClassProperty, *sourceRange) << symbol.name;
            }
            else if (isNestedWithin(*parent, targetClass)) {
                auto& diag = context.addDiag(diag::NestedNonStaticClassProperty, *sourceRange);
                diag << symbol.name << parent->name;
            }
            else {
                auto& diag = context.addDiag(diag::NonStaticClassPropertyNotDerived, *sourceRange);
                diag << symbol.name << parent->name << targetClass.name;
            }
        }
        return false;
    }
    else if (inStatic || context.flags.has(ASTFlags::StaticInitializer) ||
             (!parent && !withinCovergroup(symbol, *context.scope))) {
        if (sourceRange)
            context.addDiag(diag::NonStaticClassProperty, *sourceRange) << symbol.name;
        return false;
    }
    return true;
}

bool Lookup::findTempVar(const Scope& scope, const TempVarSymbol& symbol, const NameSyntax& syntax,
                         LookupResult& result) {
    int colonParts = 0;
    SmallVector<NamePlusLoc, 4> nameParts;
    const NameSyntax* first = &syntax;
    if (syntax.kind == SyntaxKind::ScopedName) {
        first = splitScopedName(syntax.as<ScopedNameSyntax>(), nameParts, colonParts);
        if (colonParts)
            return false;
    }

    NameComponents name;
    switch (first->kind) {
        case SyntaxKind::IdentifierName:
        case SyntaxKind::IdentifierSelectName:
        case SyntaxKind::ClassName:
            name = *first;
            break;
        default:
            return false;
    }

    const TempVarSymbol* curr = &symbol;
    do {
        if (curr->name == name.text) {
            result.found = curr;
            break;
        }
        curr = curr->nextTemp;
    } while (curr);

    if (!result.found)
        return false;

    ASTContext context(scope, LookupLocation::max);
    result.nameRange = syntax.sourceRange();
    return lookupDownward(nameParts, name, context, LookupFlags::None, result);
}

static bool isInstanceMember(const Symbol& symbol) {
    switch (symbol.kind) {
        case SymbolKind::ClassProperty:
            return symbol.as<ClassPropertySymbol>().lifetime != VariableLifetime::Static;
        case SymbolKind::Subroutine:
            return !symbol.as<SubroutineSymbol>().flags.has(MethodFlags::Static);
        default:
            return false;
    }
}

bool Lookup::withinClassRandomize(const ASTContext& context, const NameSyntax& syntax,
                                  bitmask<LookupFlags> flags, LookupResult& result) {
    int colonParts = 0;
    SmallVector<NamePlusLoc, 4> nameParts;
    const NameSyntax* first = &syntax;
    if (syntax.kind == SyntaxKind::ScopedName)
        first = splitScopedName(syntax.as<ScopedNameSyntax>(), nameParts, colonParts);

    SLANG_ASSERT(context.randomizeDetails);
    auto& details = *context.randomizeDetails;
    auto& classScope = *details.classType;

    auto findSuperScope = [&]() -> const Scope& {
        // classScope is the canonical class type of the object being randomized,
        // which is exactly the scope from which 'super' should be resolved. Note
        // that we can't rely on thisVar's declared type here, since it may not be
        // a class type directly (e.g. when randomizing an element of an array of
        // class handles).
        if (details.thisVar)
            return classScope;

        return *context.scope;
    };

    // If we're randomizing some other object via a handle, a non-static property
    // inherited from a common base class refers to a different instance than
    // the same property accessed via the enclosing class.
    auto isOtherInstanceMember = [&](const Symbol& symbol) {
        return details.thisVar && isInstanceMember(symbol);
    };

    NameComponents name = *first;
    result.nameRange = syntax.sourceRange();

    switch (first->kind) {
        case SyntaxKind::IdentifierName:
        case SyntaxKind::IdentifierSelectName:
        case SyntaxKind::ClassName:
            if (name.text.empty())
                return false;

            // If the lookup is restricted we have to verify that the
            // first element is in the list of allowed names.
            if (details.isRestricted) {
                if (std::ranges::find(details.nameRestrictions, name.text) ==
                    details.nameRestrictions.end()) {
                    return false;
                }
            }

            result.found = classScope.find(name.text);

            // Warn if the same identifier is also declared as a value in an enclosing
            // scope. This is a common source of bugs in testbench code: the programmer
            // may expect 'y' to refer to a local variable, but inside a randomize 'with'
            // block it resolves to the class member instead. Arguments of the
            // randomize call can only name class members so there's no ambiguity.
            if (details.inConstraintBlock && result.found && result.found->isValue()) {
                auto localSym = Lookup::unqualified(*context.scope, name.text,
                                                    flags & (LookupFlags::DisallowWildcardImport |
                                                             LookupFlags::DisallowUnitReferences));
                if (localSym && localSym->isValue() &&
                    (localSym != result.found || isOtherInstanceMember(*localSym))) {
                    auto& diag = result.addDiag(*context.scope, diag::RandomizeConstraintShadow,
                                                name.range);
                    diag << name.text << classScope.asSymbol().name << name.text << name.text;
                    diag.addNote(diag::NoteDeclarationHere, localSym->location);
                }
            }

            break;
        case SyntaxKind::ThisHandle:
            result.found = details.thisVar;
            if (!result.found)
                result.found = findThisHandle(*context.scope, flags, name.range, result);

            if (!result.found || nameParts.empty())
                break;

            // 'this' refers to the object being randomized, which might not have the same
            // type as the enclosing class even without a thisVar (for super.randomize()).
            // That makes 'this.foo' the same as looking up 'foo' directly in the class.
            if (nameParts.back().kind != SyntaxKind::SuperHandle) {
                auto& part = nameParts.back();
                name = part.name;
                result.found = classScope.find(name.text);
                if (!result.found) {
                    auto& diag = result.addDiag(*context.scope, diag::UnknownClassMember,
                                                part.dotLocation);
                    diag << name.text << name.range << classScope.asSymbol().name;
                    Lookup::addTypoCorrectionNote(diag, name.text, classScope);
                    return false;
                }

                nameParts.pop_back();
            }
            else {
                // Handle "this.super.whatever" the same as if the user had just
                // written "super.whatever".
                name = nameParts.back().name;
                nameParts.pop_back();
                result.found = findSuperHandle(findSuperScope(), flags, name.range, result);
                colonParts = 1;
            }
            break;
        case SyntaxKind::SuperHandle:
            result.found = findSuperHandle(findSuperScope(), flags, name.range, result);
            colonParts = 1; // pretend we used colon access to resolve class scoped name
            break;
        default:
            // Return not found; the caller should do a normal lookup
            // to handle any of these other cases.
            return false;
    }

    if (!result.found)
        return false;

    ASTContext classContext(classScope, LookupLocation::max);
    if (colonParts) {
        // Disallow package lookups in this function.
        auto isClass = isClassType(*result.found);
        if (!isClass.has_value() || !isClass.value())
            return false;

        if (!resolveColonNames(nameParts, colonParts, name, flags, result, classContext))
            return false;
    }
    else {
        if (!lookupDownward(nameParts, name, classContext, flags, result))
            return false;
    }

    unwrapResult(*context.scope, result);
    if (details.thisVar && result.found && isInstanceMember(*result.found))
        result.flags |= LookupResultFlags::RandomizeTargetMember;

    return true;
}

bool Lookup::findAssertionLocalVar(const ASTContext& context, const NameSyntax& syntax,
                                   LookupResult& result) {
    int colonParts = 0;
    SmallVector<NamePlusLoc, 4> nameParts;
    const NameSyntax* first = &syntax;
    if (syntax.kind == SyntaxKind::ScopedName) {
        first = splitScopedName(syntax.as<ScopedNameSyntax>(), nameParts, colonParts);
        if (colonParts)
            return false;
    }

    NameComponents name;
    switch (first->kind) {
        case SyntaxKind::IdentifierName:
        case SyntaxKind::IdentifierSelectName:
        case SyntaxKind::ClassName:
            name = *first;
            break;
        default:
            return false;
    }

    auto inst = context.assertionInstance;
    SLANG_ASSERT(inst);

    while (inst->argDetails)
        inst = inst->argDetails;

    auto& map = inst->localVars;
    auto it = map.find(name.text);
    if (it == map.end())
        return false;

    result.found = it->second;
    result.nameRange = syntax.sourceRange();
    return lookupDownward(nameParts, name, context, LookupFlags::None, result);
}

// Checks whether something declared at the given location comes before the reference
// in the source, for lookups from inside an enum.
static bool isBeforeInSource(const Scope& scope, SourceLocation declLoc,
                             std::optional<SourceRange> sourceRange,
                             const SyntaxNode* originalSyntax) {
    auto sm = scope.getCompilation().getSourceManager();
    auto loc = sourceRange ? sourceRange->start()
                           : (originalSyntax ? originalSyntax->getFirstToken().location()
                                             : SourceLocation());
    if (!sm || !loc)
        return true;

    // Implicit nets are declared at their first use, so the same location is fine.
    return declLoc == loc || sm->isBeforeInCompilationUnit(declLoc, loc).value_or(true);
}

void Lookup::unqualifiedImpl(const Scope& scope, std::string_view name, LookupLocation location,
                             std::optional<SourceRange> sourceRange, bitmask<LookupFlags> flags,
                             SymbolIndex outOfBlockIndex, LookupResult& result,
                             const Scope& originalScope, const SyntaxNode* originalSyntax) {
    auto reportRecursiveError = [&](const Symbol& symbol) {
        if (sourceRange) {
            auto& diag = result.addDiag(scope, diag::RecursiveDefinition, *sourceRange);
            diag << name;
            diag.addNote(diag::NoteDeclarationHere, symbol.location);
        }
        result.found = nullptr;
    };

    // Lookups from inside an enum can't rely on member indices for ordering since the
    // enum can be declared anywhere in the scope, so we compare source locations instead.
    // These are rare, so check for them once up front and keep the work out of line.
    const bool sourceOrdered = location.getIndex() == LookupLocation::sourceOrdered.getIndex();

    // Try a simple name lookup to see if we find anything.
    auto& nameMap = scope.getNameMap();
    const Symbol* symbol = nullptr;
    if (auto it = nameMap.find(name); it != nameMap.end()) {
        // If the lookup is for a local name, check that we can access the symbol (it must be
        // declared before use). Callables and block names can be referenced anywhere in the
        // scope, so the location doesn't matter for them.
        symbol = it->second;

        bool locationGood = LookupLocation::before(*symbol) < location;
        if (sourceOrdered && locationGood && symbol->kind != SymbolKind::TransparentMember)
            locationGood = isBeforeInSource(scope, symbol->location, sourceRange, originalSyntax);

        if (!locationGood) {
            // A type alias can have forward definitions, so check those locations as well.
            // The forward decls form a linked list that are always ordered by location,
            // so we only need to check the first one.
            const ForwardingTypedefSymbol* forward = nullptr;
            switch (symbol->kind) {
                case SymbolKind::TypeAlias:
                    forward = symbol->as<TypeAliasType>().getFirstForwardDecl();
                    break;
                case SymbolKind::ClassType:
                    forward = symbol->as<ClassType>().getFirstForwardDecl();
                    break;
                case SymbolKind::GenericClassDef:
                    forward = symbol->as<GenericClassDefSymbol>().getFirstForwardDecl();
                    break;
                case SymbolKind::Subroutine: {
                    // Subroutines can be referenced before they are declared if they
                    // are tasks or return void (tasks are always set to have a void
                    // return type internally so we only need one check here).
                    //
                    // It's important to check that we're not in the middle of evaluating
                    // the return type before we try to access that return type or
                    // we'll hard fail.
                    auto& sub = symbol->as<SubroutineSymbol>();
                    if (sub.declaredReturnType.isEvaluating()) {
                        reportRecursiveError(*symbol);
                        return;
                    }

                    // Also allow built-ins to always be found; they don't really
                    // have a location since they're intrinsically defined.
                    locationGood = sub.getReturnType().isVoid() ||
                                   sub.flags.has(MethodFlags::BuiltIn);
                    break;
                }
                case SymbolKind::MethodPrototype: {
                    // Same as above.
                    auto& sub = symbol->as<MethodPrototypeSymbol>();
                    if (sub.declaredReturnType.isEvaluating()) {
                        reportRecursiveError(*symbol);
                        return;
                    }

                    locationGood = sub.getReturnType().isVoid() ||
                                   sub.flags.has(MethodFlags::BuiltIn);
                    break;
                }
                case SymbolKind::Sequence:
                case SymbolKind::Property:
                    // Sequences and properties can always be referenced before declaration.
                    locationGood = true;
                    break;
                // If we find a constant (param, specparam, enum) that's currently evaluating
                // we won't allow looking it up before decl because otherwise it could find
                // itself in its own initializer.
                case SymbolKind::Parameter:
                    if (symbol->as<ParameterSymbol>().isEvaluating())
                        flags &= ~LookupFlags::AllowDeclaredAfter;
                    break;
                case SymbolKind::Specparam:
                    if (symbol->as<SpecparamSymbol>().isEvaluating())
                        flags &= ~LookupFlags::AllowDeclaredAfter;
                    break;
                case SymbolKind::EnumValue:
                    if (symbol->as<EnumValueSymbol>().isEvaluating())
                        flags &= ~LookupFlags::AllowDeclaredAfter;
                    break;
                case SymbolKind::LetDecl:
                    // A let must be declared before it's used, even when it's
                    // instantiated with call syntax [11.12].
                    flags &= ~LookupFlags::AllowDeclaredAfter;
                    break;
                case SymbolKind::Variable:
                case SymbolKind::FormalArgument:
                case SymbolKind::Coverpoint:
                case SymbolKind::CoverCross:
                    // If we find a variable (or coverpoint / cross) that's declared before use,
                    // then use that instead of the one that's declared after use. We only need to
                    // do this if AllowDeclaredAfter is enabled because if it's not, then we end up
                    // looking up the chain anyway.
                    //
                    // Inside a package, nothing outside the package can be referenced
                    // [26.2], so don't let the search escape it; otherwise we could
                    // find a top-level instance or compilation unit item instead.
                    if (flags.has(LookupFlags::AllowDeclaredAfter) &&
                        scope.asSymbol().kind != SymbolKind::Package) {
                        auto parentFlags = flags;
                        if (getContainingPackage(scope.asSymbol()))
                            parentFlags |= LookupFlags::DisallowUnitReferences;

                        LookupLocation parentLocation = LookupLocation::after(scope.asSymbol());
                        if (parentLocation.getScope()) {
                            unqualifiedImpl(*parentLocation.getScope(), name, parentLocation,
                                            sourceRange, parentFlags, outOfBlockIndex, result,
                                            originalScope, originalSyntax);
                            if (result.found)
                                return;
                        }
                    }
                    break;
                default:
                    break;
            }

            if (forward) {
                locationGood = LookupLocation::before(*forward) < location;
                result.flags |= LookupResultFlags::FromForwardTypedef;
            }
        }
        else if (symbol->kind == SymbolKind::TransparentMember && originalSyntax) {
            // Enum values are special in that we can't always get a precise ordering
            // of where they are declared in a scope, since they can be declared inside
            // a nested subexpression. Check for correct location by looking at the
            // actual source locations involved.
            auto& wrapped = symbol->as<TransparentMemberSymbol>().wrapped;
            if (wrapped.kind == SymbolKind::EnumValue) {
                // If the enum was inherited from a base class then we shouldn't
                // worry about the source location; the base class may be declared
                // later in the file.
                bool skipLocationCheck = false;
                auto enumScope = wrapped.getParentScope()->asSymbol().getParentScope();
                SLANG_ASSERT(enumScope);
                if (enumScope->asSymbol().kind == SymbolKind::ClassType) {
                    auto containingClass = getContainingClass(scope).first;
                    if (containingClass &&
                        containingClass->isDerivedFrom(enumScope->asSymbol().as<ClassType>())) {
                        skipLocationCheck = true;
                    }
                }

                if (auto sm = scope.getCompilation().getSourceManager(); sm && !skipLocationCheck) {
                    auto loc = originalSyntax->getFirstToken().location();
                    locationGood =
                        wrapped.location == loc ||
                        sm->isBeforeInCompilationUnit(wrapped.location, loc).value_or(true);
                }
            }
        }

        if (locationGood || flags.has(LookupFlags::AllowDeclaredAfter)) {
            // Unwrap the symbol if it's hidden behind an import or hoisted enum member.
            if (symbol->kind == SymbolKind::TransparentMember) {
                do {
                    symbol = &symbol->as<TransparentMemberSymbol>().wrapped;
                } while (symbol->kind == SymbolKind::TransparentMember);

                // Special case check for a lookup finding hoisted members of an anonymous
                // program. For these we need to verify that the original lookup location is
                // also in a program.
                if (symbol->getParentScope()->asSymbol().kind == SymbolKind::AnonymousProgram &&
                    !isInProgram(originalScope.asSymbol()) && sourceRange) {
                    auto& diag = result.addDiag(scope, diag::IllegalReferenceToProgramItem,
                                                *sourceRange);
                    diag.addNote(diag::NoteDeclarationHere, symbol->location);
                }
            }

            bool done = true;
            switch (symbol->kind) {
                case SymbolKind::ExplicitImport:
                    result.found = symbol->as<ExplicitImportSymbol>().importedSymbol();
                    result.flags |= LookupResultFlags::WasImported;
                    scope.getCompilation().noteReference(*symbol);
                    break;
                case SymbolKind::ForwardingTypedef:
                    // If we find a forwarding typedef, the actual typedef was never defined.
                    // Just ignore it, we'll issue a better error later.
                    break;
                case SymbolKind::MethodPrototype:
                    // Looking up a prototype should always forward on to the actual method.
                    result.found = symbol->as<MethodPrototypeSymbol>().getSubroutine();
                    break;
                case SymbolKind::ModportClocking:
                    result.found = symbol->as<ModportClockingSymbol>().target;
                    break;
                case SymbolKind::CoverageBin:
                    // Bins can only be named through their coverpoint, as in
                    // binsof(cp.bin) [19.6], so they never hide other declarations
                    // from unqualified lookups.
                    done = false;
                    break;
                case SymbolKind::GenerateBlock:
                case SymbolKind::GenerateBlockArray:
                    if (isBadGenblkAccess(*symbol, scope, flags)) {
                        // We can't actually access these blocks by name, so pretend
                        // we didn't find them.
                        done = false;
                    }
                    else {
                        result.found = symbol;
                    }
                    break;
                default:
                    result.found = symbol;
                    break;
            }

            // We have a fully resolved and valid symbol. Before we return back to the caller,
            // make sure that the symbol we're returning isn't in the process of having its type
            // evaluated. This can only happen with a mutually recursive definition of something
            // like a parameter and a function, so detect and report the error here to avoid a
            // stack overflow.
            if (result.found) {
                auto declaredType = result.found->getDeclaredType();
                if (declaredType && declaredType->isEvaluating()) {
                    if (locationGood) {
                        reportRecursiveError(*result.found);
                    }
                    else {
                        // We overrode the location checking via a flag and
                        // it's probably biting us now by causing us to find
                        // our own symbol when we otherwise shouldn't.
                        // Work around this by just pretending we didn't find anything.
                        done = false;
                        auto savedRange = result.nameRange;
                        result.clear();
                        result.nameRange = savedRange;
                    }
                }
            }

            if (done)
                return;
        }
    }

    // Look through any wildcard imports prior to the lookup point and see if their packages
    // contain the name we're looking for.
    if (auto wildcardImportData = scope.getWildcardImportData()) {
        if (flags.has(LookupFlags::DisallowWildcardImport)) {
            // We're in a context that disallows new imports via wildcard imports,
            // but we can still reference any symbols that were previously imported
            // that way from some other lookup. In order to be sure we've seen all of
            // those lookups we need to force elaborate the scope first.
            if (!wildcardImportData->hasForceElaborated) {
                wildcardImportData->hasForceElaborated = true;
                scope.getCompilation().forceElaborate(scope.asSymbol());
            }

            if (auto it = wildcardImportData->importedSymbols.find(name);
                it != wildcardImportData->importedSymbols.end()) {
                // The symbol is only visible if one of the wildcard imports
                // that provides it comes before our lookup location.
                for (auto import : wildcardImportData->wildcardImports) {
                    if (location < LookupLocation::after(*import) ||
                        (sourceOrdered &&
                         !isBeforeInSource(scope, import->location, sourceRange, originalSyntax))) {
                        break;
                    }

                    auto package = import->getPackage();
                    if (package && package->findForImport(name) == it->second) {
                        result.flags |= LookupResultFlags::WasImported;
                        result.found = it->second;
                        return;
                    }
                }
            }
        }
        else {
            struct Import {
                const Symbol* imported;
                const WildcardImportSymbol* import;
            };
            SmallVector<Import, 4> imports;
            SmallSet<const Symbol*, 2> importDedup;

            for (auto import : wildcardImportData->wildcardImports) {
                if (location < LookupLocation::after(*import) ||
                    (sourceOrdered &&
                     !isBeforeInSource(scope, import->location, sourceRange, originalSyntax))) {
                    break;
                }

                auto package = import->getPackage();
                if (!package) {
                    result.flags |= LookupResultFlags::SuppressUndeclared;
                    continue;
                }

                const Symbol* imported = package->findForImport(name);
                if (imported && importDedup.emplace(imported).second)
                    imports.emplace_back(Import{imported, import});
            }

            // If an earlier reference already imported one of these, that symbol
            // became locally visible in this scope [26.3] and takes precedence over
            // the potentially locally visible symbols from later wildcard imports.
            if (imports.size() > 1) {
                if (auto it = wildcardImportData->importedSymbols.find(name);
                    it != wildcardImportData->importedSymbols.end()) {
                    for (auto& entry : imports) {
                        if (entry.imported == it->second) {
                            auto chosen = entry;
                            imports.clear();
                            imports.push_back(chosen);
                            break;
                        }
                    }
                }
            }

            if (!imports.empty()) {
                if (imports.size() > 1) {
                    if (sourceRange) {
                        auto& diag = result.addDiag(scope, diag::AmbiguousWildcardImport,
                                                    *sourceRange);
                        diag << name;
                        for (const auto& pair : imports) {
                            diag.addNote(diag::NoteImportedFrom, pair.import->location);
                            diag.addNote(diag::NoteDeclarationHere, pair.imported->location);
                        }
                    }
                    return;
                }

                // The existing symbol might be an import for the thing we just imported
                // via wildcard, which is fine so don't error for that case. An unnamed
                // generate block's implicit name can't be referenced this way, so it
                // doesn't collide with the import either.
                if (symbol && sourceRange && !isBadGenblkAccess(*symbol, scope, flags)) {
                    if (symbol->kind != SymbolKind::ExplicitImport ||
                        symbol->as<ExplicitImportSymbol>().importedSymbol() !=
                            imports[0].imported) {

                        auto& diag = result.addDiag(scope, diag::ImportNameCollision, *sourceRange);
                        diag << name;
                        diag.addNote(diag::NoteDeclarationHere, symbol->location);
                        diag.addNote(diag::NoteImportedFrom, imports[0].import->location);
                        diag.addNote(diag::NoteDeclarationHere, imports[0].imported->location);
                    }
                }

                result.flags |= LookupResultFlags::WasImported;
                result.found = imports[0].imported;
                scope.getCompilation().noteReference(*imports[0].import);

                wildcardImportData->importedSymbols.try_emplace(result.found->name, result.found);
                return;
            }
        }
    }

    // Continue up the scope chain via our parent. The root scope's members are top-level
    // instances, which aren't lexically visible; they're only reachable via upward
    // hierarchical name resolution [23.8] or $root.
    location = LookupLocation::after(scope.asSymbol());
    if (!location.getScope() || location.getScope()->asSymbol().kind == SymbolKind::Root)
        return;

    // Coverpoint names are only visible in specific contexts, which don't include
    // expressions inside the coverpoint such as its bins [19.5], or expressions in a
    // cross other than the targets of binsof [19.6]. Continue from the start of the
    // covergroup so that coverpoints don't hide outer declarations.
    if (scope.asSymbol().kind == SymbolKind::Coverpoint ||
        (scope.asSymbol().kind == SymbolKind::CoverCross &&
         !flags.has(LookupFlags::AllowCoverpoints))) {
        location = LookupLocation(location.getScope(), 0);
    }

    // If this scope was an out-of-block subroutine, tell the next recursive call about it.
    // Otherwise, if our previous call was for such a situation and we didn't find the symbol
    // in this class scope, we need to use the subroutine's out-of-block lookup location
    // instead in order to properly handle cases like:
    //   class C;
    //     extern function int foo;
    //   endclass
    //   localparam int k = ...;
    //   function int C::foo;
    //     return k;
    //   endfunction
    auto& sym = scope.asSymbol();
    if (sym.kind == SymbolKind::Subroutine) {
        outOfBlockIndex = sym.as<SubroutineSymbol>().outOfBlockIndex;
    }
    else if (sym.kind == SymbolKind::ConstraintBlock) {
        outOfBlockIndex = sym.as<ConstraintBlockSymbol>().getOutOfBlockIndex();
    }
    else if (uint32_t(outOfBlockIndex) != 0) {
        location = LookupLocation(location.getScope(), uint32_t(outOfBlockIndex));
        outOfBlockIndex = SymbolIndex(0);
    }

    if (sym.kind == SymbolKind::ClassType) {
        // Suppress errors when we fail to find a symbol inside a class that
        // had a problem resolving its base class, since the symbol may be
        // expected to be defined in the base.
        if (sym.as<ClassType>().hasInvalidBaseClass())
            result.flags |= LookupResultFlags::SuppressUndeclared;
    }

    if (location.getScope()->asSymbol().kind == SymbolKind::CompilationUnit) {
        if (flags.has(LookupFlags::DisallowUnitReferences))
            return;

        // A package can't refer to items in the compilation unit scope [26.2],
        // including names that were imported into it. Items declared directly
        // in the compilation unit are diagnosed later, once the lookup is complete.
        if (getContainingPackage(originalScope.asSymbol())) {
            unqualifiedImpl(*location.getScope(), name, location, sourceRange, flags,
                            outOfBlockIndex, result, originalScope, originalSyntax);
            // The std package is implicitly imported into every compilation unit [26.7]
            // but its items are visible everywhere, so they're exempt from this rule.
            if (result.found && result.flags.has(LookupResultFlags::WasImported) && sourceRange &&
                result.found->getParentScope() !=
                    static_cast<const Scope*>(&scope.getCompilation().getStdPackage())) {
                auto& diag = result.addDiag(originalScope, diag::CompilationUnitFromPackage,
                                            *sourceRange);
                diag.addNote(diag::NoteDeclarationHere, result.found->location);
            }
            return;
        }
    }

    return unqualifiedImpl(*location.getScope(), name, location, sourceRange, flags,
                           outOfBlockIndex, result, originalScope, originalSyntax);
}

void Lookup::qualified(const ScopedNameSyntax& syntax, const ASTContext& context,
                       bitmask<LookupFlags> flags, LookupResult& result) {
    // Split the name into easier to manage chunks. The parser will always produce a
    // left-recursive name tree, so that's all we'll bother to handle.
    int colonParts = 0;
    SmallVector<NamePlusLoc, 4> nameParts;
    auto leftMost = splitScopedName(syntax, nameParts, colonParts);

    SyntaxKind firstKind = leftMost->kind;
    NameComponents first = *leftMost;
    auto name = first.text;

    auto popFront = [&] {
        first = nameParts.back().name;
        firstKind = nameParts.back().kind;
        nameParts.pop_back();
        name = first.text;
        if (colonParts)
            colonParts--;
    };

    auto& scope = *context.scope;
    auto& compilation = context.getCompilation();

    if (firstKind == SyntaxKind::LocalScope) {
        if (!context.randomizeDetails || !context.randomizeDetails->classType) {
            result.addDiag(scope, diag::LocalNotAllowed, first.range);
            return;
        }

        // The local:: is allowed here. Pop it and look up the rest of
        // the name as if the local hadn't been specified -- the local
        // lookup portion has already been ensured because we exited
        // early from withinClassRandomize.
        popFront();
    }

    if (name.empty())
        return;

    switch (firstKind) {
        case SyntaxKind::IdentifierName:
        case SyntaxKind::IdentifierSelectName:
        case SyntaxKind::ClassName:
            // Start by trying to find the first name segment using normal unqualified lookup
            unqualifiedImpl(scope, name, context.getLocation(), first.range, flags, {}, result,
                            scope, nullptr);
            break;
        case SyntaxKind::UnitScope: {
            // Walk upward to find the compilation unit scope.
            popFront();
            if (name.empty())
                return;

            const Scope* current = &scope;
            LookupLocation location = context.getLocation();
            do {
                auto& symbol = current->asSymbol();
                if (symbol.kind == SymbolKind::CompilationUnit) {
                    unqualifiedImpl(*current, name, location, first.range, flags, {}, result, scope,
                                    nullptr);
                    break;
                }

                location = LookupLocation::after(symbol);
                current = location.getScope();
            } while (current);

            break;
        }
        case SyntaxKind::RootScope:
            // Ignore hierarchical lookups that occur inside uninstantiated modules.
            if (scope.isUninstantiated())
                return;

            if (auto virtualInst = getContainingVirtualInstance(scope)) {
                reportVirtualIfaceHierRef(*virtualInst, first.range, context, result);
                return;
            }

            result.found = &compilation.getRoot();
            lookupDownward(nameParts, first, context, flags, result);
            return;
        case SyntaxKind::ThisHandle:
            result.found = findThisHandle(scope, flags, first.range, result);
            if (result.found && nameParts.back().kind == SyntaxKind::SuperHandle) {
                // Handle "this.super.whatever" the same as if the user had just
                // written "super.whatever".
                first = nameParts.back().name;
                nameParts.pop_back();
                result.found = findSuperHandle(scope, flags, first.range, result);
                colonParts = 1;
            }
            break;
        case SyntaxKind::SuperHandle:
            result.found = findSuperHandle(scope, flags, first.range, result);
            colonParts = 1; // pretend we used colon access to resolve class scoped name
            break;
        case SyntaxKind::LocalScope:
            // This is only reachable in invalid code. An error has already been
            // reported so early out.
            return;
        case SyntaxKind::ArrayUniqueMethod:
        case SyntaxKind::ArrayAndMethod:
        case SyntaxKind::ArrayOrMethod:
        case SyntaxKind::ArrayXorMethod:
        case SyntaxKind::ConstructorName:
            result.addDiag(scope, diag::UnexpectedNameToken, first.range) << name;
            return;
        default:
            SLANG_UNREACHABLE;
    }

    if (result.hasError()) {
        // Don't hand back the first segment as the result of the whole
        // name; the rest of the name was never resolved.
        if (!nameParts.empty())
            result.found = nullptr;
        return;
    }

    // [23.7.1] If we are starting with a colon separator, always do a downwards name
    // resolution.
    if (colonParts) {
        resolveColonNames(nameParts, colonParts, first, flags, result, context);
        return;
    }

    // [23.7] lists the possible cases for dotted names:
    // 1. The name resolves to a value symbol. The dotted name is a member select.
    // 2. The name resolves to a local scope. The dotted name is a hierarchical reference.
    // 3. The name resolves to an imported scope. The dotted name is a hierarchical reference,
    //    but with an added restriction that only a direct downward lookup from the package is
    //    allowed.
    // 4. The name is not found; it's considered a hierarchical reference and participates in
    //    upwards name resolution.

    LookupResult originalResult;
    if (result.found) {
        // Perform the downward lookup.
        if (!lookupDownward(nameParts, first, context, flags, result))
            return;

        // If we found a symbol, we're done with lookup. In case (1) above we'll always have a
        // found symbol here. Otherwise, if we're in case (2) we need to do further upwards name
        // lookup. If we're in case (3) we've already issued an error and just need to give up.
        if (result.found || result.flags.has(LookupResultFlags::WasImported))
            return;

        originalResult = result;
    }

    // If we reach this point we're in case (2) or (4) above. Go up through the instantiation
    // hierarchy and see if we can find a match there.
    if (!lookupUpward(nameParts, first, context, flags, result))
        return;

    if (result.found) {
        if (result.upwardCount > 0)
            result.addDiag(scope, diag::UpwardHierarchicalName, first.range) << first.text;
        return;
    }

    // We couldn't find anything. originalResult has any diagnostics issued by the first
    // downward lookup (if any), so it's fine to just return it as is. If we never found any
    // symbol originally, issue an appropriate error for that.
    result = std::move(originalResult);
    if (!result.found && !result.hasError()) {
        reportUndeclared(scope, name, first.range,
                         flags | LookupFlags::NoUndeclaredErrorIfUninstantiated, true, result);
    }
}

void Lookup::reportUndeclared(const Scope& initialScope, std::string_view name, SourceRange range,
                              bitmask<LookupFlags> flags, bool isHierarchical,
                              LookupResult& result) {
    // If the caller doesn't want an error, don't give him one.
    if (flags.has(LookupFlags::NoUndeclaredError) ||
        (flags.has(LookupFlags::NoUndeclaredErrorIfUninstantiated) &&
         initialScope.isUninstantiated())) {
        return;
    }

    // If we observed a wildcard import we couldn't resolve, we shouldn't report an
    // error for an undeclared identifier because maybe it's supposed to come from that package.
    // In particular it's important that we do this because when we first look at a
    // definition because it's possible we haven't seen the file containing the package yet.
    // This also gets set for class scopes that have an error base class.
    if (result.flags.has(LookupResultFlags::SuppressUndeclared))
        return;

    // The symbol wasn't found, so this is an error. The only question is how helpful we can
    // make that error. Let's try to find the closest named symbol in all reachable scopes,
    // including package imports, to provide a "did you mean" diagnostic. If along the way
    // we happen to actually find the symbol but it's declared later in the source text,
    // we will use that to issue a "used before declared" diagnostic.
    auto& comp = initialScope.getCompilation();
    const Symbol* actualSym = nullptr;
    const Symbol* closestSym = nullptr;
    int bestDistance = INT_MAX;
    bool usedBeforeDeclared = false;
    auto scope = &initialScope;
    while (true) {
        // This lambda returns true if the given symbol is a viable candidate
        // for the kind of lookup that was being performed.
        auto isViable = [flags, &initialScope](const Symbol& sym) {
            const Symbol* s = &sym;
            if (s->kind == SymbolKind::TransparentMember)
                s = &s->as<TransparentMemberSymbol>().wrapped;

            if (flags.has(LookupFlags::Type)) {
                if (!s->isType() && s->kind != SymbolKind::TypeParameter &&
                    s->kind != SymbolKind::GenericClassDef) {
                    return false;
                }
            }
            else {
                switch (s->kind) {
                    case SymbolKind::Subroutine:
                    case SymbolKind::InstanceArray:
                    case SymbolKind::Sequence:
                    case SymbolKind::Property:
                    case SymbolKind::Checker:
                    case SymbolKind::UninstantiatedDef:
                        break;
                    case SymbolKind::Instance:
                        if (!s->as<InstanceSymbol>().isInterface())
                            return false;
                        break;
                    default:
                        if (!s->isValue())
                            return false;
                        break;
                }
            }

            // Ignore special members.
            if (s->kind == SymbolKind::Subroutine &&
                s->as<SubroutineSymbol>().flags.has(MethodFlags::Constructor)) {
                return false;
            }

            if (VariableSymbol::isKind(s->kind) &&
                s->as<VariableSymbol>().flags.has(VariableFlags::CompilerGenerated)) {
                return false;
            }

            if (!isVisibleFrom(*s, initialScope))
                return false;

            return true;
        };

        if (!flags.has(LookupFlags::AllowDeclaredAfter)) {
            actualSym = scope->find(name);
            if (actualSym) {
                usedBeforeDeclared = isViable(*actualSym);
                break;
            }
        }

        // Only check for typos if that functionality is enabled -- it can be
        // disabled by config or if we've tried too many times to correct typos.
        if (comp.doTypoCorrection()) {
            auto checkMembers = [&](const Scope& toCheck) {
                for (auto& member : toCheck.members()) {
                    if (member.name.empty() || !isViable(member))
                        continue;

                    int dist = editDistance(member.name, name, bestDistance);
                    if (dist < bestDistance) {
                        closestSym = &member;
                        bestDistance = dist;
                    }
                }
            };

            // Check the current scope.
            checkMembers(*scope);

            // Also search in package imports.
            if (auto importData = scope->getWildcardImportData()) {
                for (auto import : importData->wildcardImports) {
                    auto package = import->getPackage();
                    if (package)
                        checkMembers(*package);
                }
            }
        }

        scope = scope->asSymbol().getParentScope();
        if (!scope || (scope->asSymbol().kind == SymbolKind::CompilationUnit &&
                       flags.has(LookupFlags::DisallowUnitReferences))) {
            break;
        }
    }

    // If we found the actual named symbol and it's viable for our kind of lookup,
    // report a diagnostic about it being used before declared.
    if (usedBeforeDeclared) {
        auto& diag = result.addDiag(initialScope, diag::UsedBeforeDeclared, range);
        diag << name;
        diag.addNote(diag::NoteDeclarationHere, actualSym->location);
        return;
    }

    // Otherwise, check if this names a definition, in which case we can give a nicer error.
    if (auto def = comp.tryGetDefinition(name, initialScope).definition;
        def && def->kind == SymbolKind::Definition) {
        if (isHierarchical) {
            result.addDiag(initialScope, diag::CouldNotResolveHierarchicalPath, range) << name;
        }
        else {
            auto code = flags.has(LookupFlags::Type) ? diag::DefinitionUsedAsType
                                                     : diag::DefinitionUsedAsValue;
            result.addDiag(initialScope, code, range)
                << name << def->as<DefinitionSymbol>().getArticleKindString();
        }
        return;
    }

    // Also check for a package with this name.
    if (comp.getPackage(name)) {
        result.addDiag(initialScope, diag::UndeclaredButFoundPackage, range.end()) << name << range;
        return;
    }

    // Count the number of times we've performed typo correction.
    comp.didTypoCorrection();

    // See if we found a viable symbol with a name that's somewhat close to the one we wanted.
    // If we did, assume that the user made a typo and report it.
    if (closestSym && bestDistance > 0 && name.length() / size_t(bestDistance) >= 3) {
        auto& diag = result.addDiag(initialScope, diag::TypoIdentifier, range);
        diag << name << closestSym->name;
        diag.addNote(diag::NoteDeclarationHere, closestSym->location);
        return;
    }

    // We couldn't make any sense of this, just report a simple error about a missing identifier.
    result.addDiag(initialScope, diag::UndeclaredIdentifier, range) << name;
}

void Lookup::addTypoCorrectionNote(Diagnostic& diag, std::string_view name, const Scope& scope) {
    auto& comp = scope.getCompilation();
    if (comp.doTypoCorrection()) {
        comp.didTypoCorrection();
        if (auto closest = findCloseMatch(name, scope))
            diag.addNote(diag::NoteDidYouMean, closest->location) << closest->name;
    }
}

} // namespace slang::ast
