//------------------------------------------------------------------------------
// InstanceSymbols.cpp
// Contains instance-related symbol definitions
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/symbols/InstanceSymbols.h"

#include "ParameterBuilder.h"

#include "slang/ast/ASTSerializer.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/Expression.h"
#include "slang/ast/TimingControl.h"
#include "slang/ast/expressions/AssertionExpr.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/symbols/AttributeSymbol.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/NetType.h"
#include "slang/ast/types/Type.h"
#include "slang/diagnostics/CompilationDiags.h"
#include "slang/diagnostics/DeclarationsDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/ParserDiags.h"
#include "slang/diagnostics/TypesDiags.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/util/TimeTrace.h"
#include "slang/util/TypeTraits.h"

namespace {

using namespace slang;
using namespace slang::ast;
using namespace slang::parsing;
using namespace slang::syntax;

// A helper class for building instances of definitions (modules/interfaces/programs).
class InstanceBuilder {
public:
    InstanceBuilder(const ASTContext& context, SmallVectorBase<const Symbol*>& implicitNets,
                    const HierarchyOverrideNode* parentOverrideNode,
                    std::span<const AttributeInstanceSyntax* const> attributes,
                    bitmask<InstanceFlags> flags, const SyntaxNode* overrideSyntax) :
        netType(context.scope->getDefaultNetType()), comp(context.getCompilation()),
        context(context), parentOverrideNode(parentOverrideNode), overrideSyntax(overrideSyntax),
        implicitNets(implicitNets), attributes(attributes), flags(flags) {}

    // Resets the builder to be ready to create more instances with different settings.
    // Must be called at least once prior to creating instances.
    void reset(const DefinitionSymbol& def_, ParameterBuilder& paramBuilder_,
               const ResolvedConfig* resolvedConfig_, const ConfigBlockSymbol* newConfigRoot_,
               uint32_t instanceDepth_) {
        definition = &def_;
        paramBuilder = &paramBuilder_;
        resolvedConfig = resolvedConfig_;
        newConfigRoot = newConfigRoot_;
        instanceDepth = instanceDepth_;
    }

    // Clears the reference to the parameter builder passed to reset, which
    // must not be used after it goes out of scope.
    void clearParams() { paramBuilder = nullptr; }

    // Creates instance(s) for the given syntax node.
    Symbol* create(const HierarchicalInstanceSyntax& syntax) {
        ast::detail::createImplicitNets(syntax, context, netType, flags, implicitNetNames,
                                        implicitNets);

        path.clear();

        if (!syntax.decl) {
            context.addDiag(diag::InstanceNameRequired, syntax.sourceRange());
            return createInstance(syntax, nullptr);
        }

        const HierarchyOverrideNode* overrideNode = nullptr;
        if (parentOverrideNode) {
            if (auto sit = parentOverrideNode->childNodes.find(overrideSyntax ? *overrideSyntax
                                                                              : syntax);
                sit != parentOverrideNode->childNodes.end()) {
                overrideNode = &sit->second;
            }
        }

        auto dims = syntax.decl->dimensions;
        return recurse(syntax, overrideNode, dims.begin(), dims.end());
    }

    SmallSet<std::string_view, 8> implicitNetNames;
    const NetType& netType;

    /// The number of instances created (including array elements).
    size_t numCreated = 0;

private:
    using DimIterator = SyntaxList<VariableDimensionSyntax>::const_iterator;

    Compilation& comp;
    const ASTContext& context;
    const DefinitionSymbol* definition = nullptr;
    ParameterBuilder* paramBuilder = nullptr;
    const HierarchyOverrideNode* parentOverrideNode = nullptr;
    const ResolvedConfig* resolvedConfig = nullptr;
    const ConfigBlockSymbol* newConfigRoot = nullptr;
    const SyntaxNode* overrideSyntax;
    SmallVectorBase<const Symbol*>& implicitNets;
    SmallVector<uint32_t> path;
    std::span<const AttributeInstanceSyntax* const> attributes;
    bitmask<InstanceFlags> flags;
    uint32_t instanceDepth = 0;

    Symbol* createInstance(const HierarchicalInstanceSyntax& syntax,
                           const HierarchyOverrideNode* overrideNode) {
        numCreated++;
        paramBuilder->setOverrides(overrideNode);
        auto [name, loc] = ast::detail::getNameLoc(syntax);
        auto inst = comp.emplace<InstanceSymbol>(comp, name, loc, *definition, *paramBuilder, flags,
                                                 instanceDepth);
        inst->arrayPath = path.copy(comp);
        inst->setSyntax(syntax);
        inst->setAttributes(*context.scope, attributes);

        if (resolvedConfig) {
            if (newConfigRoot)
                inst->resolvedConfig = comp.emplace<ResolvedConfig>(*newConfigRoot, *inst);
            else
                inst->resolvedConfig = resolvedConfig;
        }

        return inst;
    }

    Symbol* recurse(const HierarchicalInstanceSyntax& syntax,
                    const HierarchyOverrideNode* overrideNode, DimIterator it, DimIterator end) {
        if (it == end)
            return createInstance(syntax, overrideNode);

        SLANG_ASSERT(syntax.decl);
        auto nameToken = syntax.decl->name;
        auto& dimSyntax = **it;
        ++it;

        // Evaluate the dimensions of the array. If this fails for some reason,
        // make up an empty array so that we don't get further errors when
        // things try to reference this symbol.
        auto dim = context.evalDimension(dimSyntax, /* requireRange */ true, /* isPacked */ false);
        if (!dim.isRange()) {
            auto result = &InstanceArraySymbol::createEmpty(comp, nameToken.valueText(),
                                                            nameToken.location());
            result->setSyntax(syntax);
            return result;
        }

        ConstantRange range = dim.range;
        if (range.width() > comp.getOptions().maxInstanceArray) {
            auto& diag = context.addDiag(diag::MaxInstanceArrayExceeded, dimSyntax.sourceRange());
            diag << definition->getKindString() << comp.getOptions().maxInstanceArray;
            auto result = &InstanceArraySymbol::createEmpty(comp, nameToken.valueText(),
                                                            nameToken.location());
            result->setSyntax(syntax);
            return result;
        }

        SmallVector<const Symbol*> elements;
        for (uint32_t i = 0; i < range.width(); i++) {
            const HierarchyOverrideNode* childOverrides = nullptr;
            if (overrideNode) {
                auto nodeIt = overrideNode->childNodes.find(i);
                if (nodeIt != overrideNode->childNodes.end())
                    childOverrides = &nodeIt->second;
            }

            path.push_back(i);
            auto symbol = recurse(syntax, childOverrides, it, end);
            path.pop_back();

            symbol->name = "";
            elements.push_back(symbol);
        }

        auto result = comp.emplace<InstanceArraySymbol>(comp, nameToken.valueText(),
                                                        nameToken.location(), elements.copy(comp),
                                                        range);
        result->setSyntax(syntax);

        for (auto element : elements)
            result->addMember(*element);

        return result;
    }
};

void getInstanceArrayDimensions(const InstanceArraySymbol& array,
                                SmallVectorBase<ConstantRange>& dimensions) {
    auto scope = array.getParentScope();
    if (scope && scope->asSymbol().kind == SymbolKind::InstanceArray)
        getInstanceArrayDimensions(scope->asSymbol().as<InstanceArraySymbol>(), dimensions);

    dimensions.push_back(array.range);
}

void checkForInvalidNestedConfigNodes(const ASTContext& context,
                                      const ConfigBlockSymbol::InstanceOverride& node,
                                      const ConfigBlockSymbol& configBlock) {
    if (node.rule) {
        // Mark the rule as used so we don't also get a warning
        // about this rule when we're going to give a hard error anyway.
        node.rule->isUsed = true;

        auto& diag = context.addDiag(diag::ConfigInstanceUnderOtherConfig,
                                     node.rule->syntax->sourceRange());
        diag.addNote(diag::NoteConfigRule, configBlock.getTopCells()[0].sourceRange);
    }

    for (auto& [_, child] : node.childNodes)
        checkForInvalidNestedConfigNodes(context, child, configBlock);
}

using ResolvedInstanceRules =
    SmallVector<std::pair<Compilation::DefinitionLookupResult, const HierarchicalInstanceSyntax*>>;

template<typename TSyntax>
void resolveInstanceOverrides(const ResolvedConfig& resolvedConfig, const ASTContext& context,
                              const TSyntax& syntax, std::string_view defName, DiagCode missingCode,
                              ResolvedInstanceRules& results) {
    auto& instOverrides = resolvedConfig.useConfig.getInstanceOverrides();
    if (instOverrides.empty())
        return;

    // Start by walking up our parent stack and recording each symbol
    // so we can walk back downward in the correct order when traversing
    // the instanceOverrides tree.
    const Scope* scope = context.scope;
    SmallVector<const Symbol*> parentStack;
    while (true) {
        auto sym = &scope->asSymbol();
        if (sym->kind == SymbolKind::InstanceBody) {
            sym = sym->as<InstanceBodySymbol>().parentInstance;
            SLANG_ASSERT(sym);
        }

        parentStack.push_back(sym);

        scope = sym->getParentScope();
        if (!scope || &resolvedConfig.rootInstance == sym)
            break;
    }

    // Start going down the instance path tree, from the root.
    auto rootSym = parentStack.back();
    auto rootName = rootSym->kind == SymbolKind::Instance
                        ? rootSym->as<InstanceSymbol>().getDefinition().name
                        : rootSym->name;

    auto rootIt = instOverrides.find(rootName);
    if (rootIt == instOverrides.end())
        return;

    // Then through child nodes.
    auto overrideNode = &rootIt->second;
    for (size_t i = parentStack.size() - 1; i > 0; i--) {
        overrideNode = overrideNode->findChild(*parentStack[i - 1]);
        if (!overrideNode)
            return;
    }

    // If we reached this point and have child nodes then there's more work
    // to figure out each individual instance.
    if (overrideNode->childNodes.empty())
        return;

    // We need to handle each instance separately, as the config
    // rules allow the entire definition and parameter values
    // to be overridden on a per-instance basis.
    std::optional<Compilation::DefinitionLookupResult> explicitDef;
    auto& comp = context.getCompilation();
    auto& overrideMap = overrideNode->childNodes;
    for (auto instSyntax : syntax.instances) {
        const ConfigBlockSymbol* nestedConfig = nullptr;
        auto instName = instSyntax->decl ? instSyntax->decl->name.valueText() : ""sv;

        auto ruleIt = overrideMap.find(instName);
        if (ruleIt != overrideMap.end() && ruleIt->second.rule) {
            // We have an override rule, so use it to lookup the def.
            auto defResult = comp.getDefinition(defName, *context.scope, *ruleIt->second.rule,
                                                instSyntax->sourceRange(), missingCode);
            results.push_back({defResult, instSyntax});
            nestedConfig = defResult.configRoot;
        }
        else {
            // No specific config rule, so use the default lookup behavior.
            if (!explicitDef) {
                explicitDef = comp.getDefinition(defName, *context.scope, syntax.type.range(),
                                                 missingCode);
            }
            results.push_back({*explicitDef, instSyntax});
            nestedConfig = explicitDef->configRoot;
        }

        // If we found a new nested config block that applies hierarchically
        // to our instance and children, any other rules that would apply
        // further down the tree from the original config are invalid.
        if (nestedConfig && ruleIt != overrideMap.end()) {
            for (auto& [_, child] : ruleIt->second.childNodes)
                checkForInvalidNestedConfigNodes(context, child, *nestedConfig);
        }
    }
}

} // namespace

namespace slang::ast {

const HierarchyOverrideNode* HierarchyOverrideNode::find(const Scope& scope) {
    auto& sym = scope.asSymbol();
    if (sym.kind == SymbolKind::InstanceBody)
        return sym.as<InstanceBodySymbol>().hierarchyOverrideNode;

    auto parentScope = sym.getParentScope();
    SLANG_ASSERT(parentScope);

    auto node = find(*parentScope);
    if (!node)
        return nullptr;

    if (sym.kind == SymbolKind::GenerateBlock &&
        parentScope->asSymbol().kind == SymbolKind::GenerateBlockArray) {

        auto it = node->childNodes.find(sym.as<GenerateBlockSymbol>().constructIndex);
        if (it == node->childNodes.end())
            return nullptr;

        return &it->second;
    }

    auto syntax = sym.getSyntax();
    SLANG_ASSERT(syntax);

    if (auto it = node->childNodes.find(*syntax); it != node->childNodes.end())
        return &it->second;

    return nullptr;
}

std::string_view InstanceSymbolBase::getArrayName() const {
    auto scope = getParentScope();
    if (scope && scope->asSymbol().kind == SymbolKind::InstanceArray)
        return scope->asSymbol().as<InstanceArraySymbol>().getArrayName();

    return name;
}

void InstanceSymbolBase::getArrayDimensions(SmallVectorBase<ConstantRange>& dimensions) const {
    auto scope = getParentScope();
    if (scope && scope->asSymbol().kind == SymbolKind::InstanceArray)
        getInstanceArrayDimensions(scope->asSymbol().as<InstanceArraySymbol>(), dimensions);
}

InstanceSymbol::InstanceSymbol(std::string_view name, SourceLocation loc, InstanceBodySymbol& body,
                               uint32_t instanceDepth) :
    InstanceSymbolBase(SymbolKind::Instance, name, loc), body(body), instanceDepth(instanceDepth) {
    body.parentInstance = this;
}

InstanceSymbol::InstanceSymbol(Compilation& compilation, std::string_view name, SourceLocation loc,
                               const DefinitionSymbol& definition, ParameterBuilder& paramBuilder,
                               bitmask<InstanceFlags> flags, uint32_t instanceDepth) :
    InstanceSymbol(name, loc,
                   InstanceBodySymbol::fromDefinition(compilation, definition, loc, paramBuilder,
                                                      flags),
                   instanceDepth) {
}

InstanceSymbol& InstanceSymbol::createDefault(Compilation& comp, const DefinitionSymbol& definition,
                                              const HierarchyOverrideNode* hierarchyOverrideNode,
                                              const ConfigBlockSymbol* configBlock,
                                              const ConfigRule* configRule) {
    auto& body = InstanceBodySymbol::fromDefinition(comp, definition, definition.location,
                                                    InstanceFlags::None, hierarchyOverrideNode,
                                                    configBlock, configRule);
    auto& result = *comp.emplace<InstanceSymbol>(definition.name, definition.location, body, 0u);

    if (configBlock) {
        auto rc = comp.emplace<ResolvedConfig>(*configBlock, result);
        if (configRule) {
            configRule->isUsed = true;
            if (configRule->liblist)
                rc->liblist = *configRule->liblist;
        }
        result.resolvedConfig = rc;
    }

    return result;
}

const InstanceSymbol* InstanceSymbol::createVirtual(
    const ASTContext& context, SourceLocation loc, const DefinitionSymbol& definition,
    const ParameterValueAssignmentSyntax* paramAssignments) {

    // A virtual interface type inside an instance can create another instance
    // that does the same thing, recursing forever (e.g. a parameter that defaults
    // to a virtual instance of its own interface, or a class property whose type
    // parameter increments each time). Virtual instances count as one level deeper
    // than the instance that declares them, so the max instance depth stops this.
    auto& comp = context.getCompilation();
    uint32_t instanceDepth = 0;
    for (const Scope* scope = context.scope; scope;
         scope = scope->asSymbol().getHierarchicalParent()) {
        auto& sym = scope->asSymbol();
        if (sym.kind == SymbolKind::InstanceBody) {
            instanceDepth = sym.as<InstanceBodySymbol>().parentInstance->instanceDepth + 1;
            break;
        }
    }

    if (instanceDepth > comp.getOptions().maxInstanceDepth) {
        context.addDiag(diag::RecursiveVirtualInterface, loc) << definition.name;
        return nullptr;
    }

    ParameterBuilder paramBuilder(*context.scope, definition.name, definition.parameters);
    paramBuilder.setInstanceContext(context);
    if (paramAssignments)
        paramBuilder.setAssignments(*paramAssignments, /* isFromConfig */ false);

    auto& result = *comp.emplace<InstanceSymbol>(comp, definition.name, loc, definition,
                                                 paramBuilder, InstanceFlags::Virtual,
                                                 instanceDepth);

    // Set the parent pointer so that traversing upwards still works to find
    // the instantiation scope. This "virtual" instance never actually gets
    // added to the scope the proper way as a member.
    result.setParent(*context.scope);

    // Allow the compilation to cache this virtual interface instance.
    return &comp.getOrAddVirtualIface(result);
}

Symbol& InstanceSymbol::createDefaultNested(const Scope& scope,
                                            const ModuleDeclarationSyntax& syntax) {
    auto& comp = scope.getCompilation();
    auto missing = [&](TokenKind tk, SourceLocation loc) {
        return Token::createMissing(comp, tk, loc);
    };

    // Fabricate a fake instantiation syntax to let us reuse all of the real logic
    // with this nested module case as well.
    SmallVector<TokenOrSyntax, 4> instances;
    auto& header = *syntax.header;
    auto loc = header.name.location();
    auto instName = comp.emplace<InstanceNameSyntax>(header.name, nullptr);
    auto instance = comp.emplace<HierarchicalInstanceSyntax>(
        instName, missing(TokenKind::OpenParenthesis, loc), nullptr,
        missing(TokenKind::CloseParenthesis, loc));

    instances.push_back(instance);

    auto instantiation = comp.emplace<HierarchyInstantiationSyntax>(
        nullptr, header.name, nullptr,
        SeparatedSyntaxList<HierarchicalInstanceSyntax>(comp, instances), header.semi);

    ASTContext context(scope, LookupLocation::max);
    SmallVector<const Symbol*> results;
    SmallVector<const Symbol*> implicitNets;
    fromSyntax(comp, *instantiation, context, results, implicitNets, nullptr, &syntax);
    SLANG_ASSERT(implicitNets.empty());
    SLANG_ASSERT(results.size() == 1);

    // We just created this symbol; it's safe to const cast it here.
    auto& result = const_cast<Symbol&>(*results[0]);

    // Swap the syntax back to our original definition syntax
    // so that it's findable in bind directives via the original
    // syntax and not one we just made up.
    if (result.kind == SymbolKind::Instance)
        result.setSyntax(syntax);
    return result;
}

InstanceSymbol& InstanceSymbol::createInvalid(Compilation& comp,
                                              const DefinitionSymbol& definition) {
    // Give this instance an empty name so that it can't be referenced by name.
    auto& body = InstanceBodySymbol::fromDefinition(comp, definition, definition.location,
                                                    InstanceFlags::Uninstantiated, nullptr, nullptr,
                                                    nullptr);
    return *comp.emplace<InstanceSymbol>("", SourceLocation::NoLocation, body, 0u);
}

void InstanceSymbol::fromSyntax(Compilation& comp, const HierarchyInstantiationSyntax& syntax,
                                const ASTContext& context, SmallVectorBase<const Symbol*>& results,
                                SmallVectorBase<const Symbol*>& implicitNets,
                                const BindDirectiveInfo* bindInfo,
                                const SyntaxNode* overrideSyntax) {
    auto defName = syntax.type.valueText();
    TimeTraceScope timeScope("createInstances"sv, [&] { return std::string(defName); });

    // Find our parent instance, if there is one.
    bitmask<InstanceFlags> flags;
    bool inChecker = false;
    const InstanceBodySymbol* parentInst = nullptr;
    const Scope* currScope = context.scope;
    do {
        auto& sym = currScope->asSymbol();
        if (sym.kind == SymbolKind::InstanceBody) {
            parentInst = &sym.as<InstanceBodySymbol>();
            flags |= parentInst->flags & ~(InstanceFlags::FromBind | InstanceFlags::Virtual);
            break;
        }

        if (sym.kind == SymbolKind::CheckerInstanceBody) {
            auto& body = sym.as<CheckerInstanceBodySymbol>();
            inChecker = true;
            flags |= body.flags & ~(InstanceFlags::FromBind | InstanceFlags::Virtual);
            currScope = body.parentInstance->getParentScope();
            continue;
        }

        if (sym.kind == SymbolKind::GenerateBlock) {
            if (sym.as<GenerateBlockSymbol>().isUninstantiated)
                flags |= InstanceFlags::Uninstantiated;
        }
        currScope = sym.getParentScope();
    } while (currScope);

    // If this instance is not instantiated then we'll just fill in a placeholder
    // and move on. This is likely inside an untaken generate branch.
    if (flags.has(InstanceFlags::Uninstantiated) &&
        !comp.hasFlag(CompilationFlags::ElaborateUninstantiated)) {
        UninstantiatedDefSymbol::fromSyntax(comp, syntax, context, results, implicitNets);
        return;
    }

    if (bindInfo)
        flags |= InstanceFlags::FromBind;

    // Unfortunately this instantiation could be for a checker instead of a
    // module/interface/program, so we're forced to do a real name lookup here
    // in the local scope before doing a global definition lookup.
    if (auto sym = Lookup::unqualified(*context.scope, defName, LookupFlags::AllowDeclaredAfter)) {
        if (sym->kind == SymbolKind::Checker) {
            comp.noteReference(*sym);
            CheckerInstanceSymbol::fromSyntax(sym->as<CheckerSymbol>(), syntax, context, results,
                                              implicitNets, flags);
            return;
        }
    }

    const DefinitionSymbol* owningDefinition = nullptr;
    const HierarchyOverrideNode* parentOverrideNode = nullptr;
    const ResolvedConfig* resolvedConfig = nullptr;
    uint32_t instanceDepth = 0;
    if (parentInst) {
        owningDefinition = &parentInst->getDefinition();

        // In the uncommon case that our parent instance has an override
        // node set, we need to go back and make sure we account for any
        // generate blocks that might actually be along the parent path for
        // the new instances we're creating.
        if (parentInst->hierarchyOverrideNode)
            parentOverrideNode = HierarchyOverrideNode::find(*context.scope);

        // Check if our parent has a configuration applied. If so, and if
        // that configuration has instance overrides, we need to check if
        // any of them apply to the instances we're about to create.
        if (parentInst->parentInstance) {
            resolvedConfig = parentInst->parentInstance->resolvedConfig;
            instanceDepth = parentInst->parentInstance->instanceDepth;
        }

        if (flags.has(InstanceFlags::FromBind)) {
            if (flags.has(InstanceFlags::ParentFromBind)) {
                context.addDiag(diag::BindUnderBind, syntax.type.range());
                return;
            }

            // If our parent is from a bind statement, pass down the flag
            // so that we prevent further binds below us too.
            flags |= InstanceFlags::ParentFromBind;
        }
    }

    InstanceBuilder builder(context, implicitNets, parentOverrideNode, syntax.attributes, flags,
                            overrideSyntax);

    auto createUninstantiated = [&](const HierarchicalInstanceSyntax* specificInstance) {
        UninstantiatedDefSymbol::fromSyntax(comp, syntax, specificInstance, context, results,
                                            implicitNets, builder.implicitNetNames,
                                            builder.netType);
    };

    // Creates instance symbols -- if specificInstance is provided then only that
    // instance will be created, otherwise all instances in the original syntax
    // node will be created in one go.
    auto createInstances = [&](const Compilation::DefinitionLookupResult& defResult,
                               const HierarchicalInstanceSyntax* specificInstance) {
        auto def = defResult.definition;
        if (!def) {
            createUninstantiated(specificInstance);
            return;
        }

        auto confRule = defResult.configRule;
        auto addDiag = [&](DiagCode code) -> Diagnostic& {
            if (confRule) {
                SLANG_ASSERT(specificInstance);
                auto& diag = context.addDiag(code, specificInstance->sourceRange());
                diag.addNote(diag::NoteConfigRule, confRule->syntax->sourceRange());
                return diag;
            }
            else {
                auto& diag = context.addDiag(code, syntax.type.range());
                if (specificInstance)
                    diag << specificInstance->sourceRange();
                return diag;
            }
        };

        if (def->kind == SymbolKind::Primitive) {
            PrimitiveInstanceSymbol::fromSyntax(def->as<PrimitiveSymbol>(), syntax,
                                                specificInstance, context, results, implicitNets,
                                                builder.implicitNetNames);
            if (!results.empty()) {
                if (!owningDefinition ||
                    owningDefinition->definitionKind != DefinitionKind::Module || inChecker) {
                    addDiag(diag::InvalidPrimInstanceForParent);
                }
                else if (confRule && confRule->paramOverrides) {
                    addDiag(diag::ConfigParamsForPrimitive);
                }
            }
            return;
        }

        auto& definition = def->as<DefinitionSymbol>();
        definition.noteInstantiated();

        if (inChecker) {
            addDiag(diag::InvalidInstanceForParent)
                << definition.getArticleKindString() << "a checker"sv;
        }
        else if (owningDefinition) {
            auto owningKind = owningDefinition->definitionKind;
            if (owningKind == DefinitionKind::Program ||
                (owningKind == DefinitionKind::Interface &&
                 definition.definitionKind == DefinitionKind::Module)) {
                addDiag(diag::InvalidInstanceForParent) << definition.getArticleKindString()
                                                        << owningDefinition->getArticleKindString();
            }
        }

        // This check breaks infinitely recursive hierarchies. Note that this is deliberately
        // off by one; most of the time this will get hit first in ElabVisitors and we won't
        // even try to create more instances beneath that. In certain cases (or when visiting
        // the AST manually) it's possible to get in here instead.
        if (instanceDepth > comp.getOptions().maxInstanceDepth + 1) {
            auto loc = syntax.type.location();
            if (specificInstance)
                loc = detail::getNameLoc(*specificInstance).second;
            else if (!syntax.instances.empty())
                loc = detail::getNameLoc(*syntax.instances[0]).second;

            auto& diag = context.addDiag(diag::MaxInstanceDepthExceeded, loc);
            diag << definition.getKindString();
            diag << comp.getOptions().maxInstanceDepth;
            createUninstantiated(specificInstance);
            return;
        }

        ParameterBuilder paramBuilder(*context.scope, definition.name, definition.parameters);
        if (syntax.parameters)
            paramBuilder.setAssignments(*syntax.parameters, /* isFromConfig */ false);

        auto localConfig = resolvedConfig;
        if (confRule) {
            SLANG_ASSERT(resolvedConfig);
            auto rc = comp.emplace<ResolvedConfig>(*resolvedConfig);
            confRule->isUsed = true;
            if (confRule->liblist)
                rc->liblist = *confRule->liblist;
            localConfig = rc;

            // Let the instances above know that a config rule changed something inside
            // them, which matters if one of them gets assigned to a virtual interface.
            comp.noteNestedConfigRule(*context.scope, *confRule);

            if (confRule->paramOverrides) {
                paramBuilder.setConfigScope(rc->useConfig);
                paramBuilder.setAssignments(*confRule->paramOverrides, /* isFromConfig */ true);
            }
        }

        builder.reset(definition, paramBuilder, localConfig, defResult.configRoot,
                      instanceDepth + 1);

        auto startCount = builder.numCreated;
        if (specificInstance) {
            results.push_back(builder.create(*specificInstance));
        }
        else {
            // NOLINTNEXTLINE
            for (auto instanceSyntax : syntax.instances)
                results.push_back(builder.create(*instanceSyntax));
        }

        // The definition was noted as instantiated once above; count any additional
        // instances (multiple in one statement, or array elements) so that diagnostics
        // can tell when they apply to only some instances of the definition.
        if (auto created = builder.numCreated - startCount; created > 1)
            definition.noteInstantiated(created - 1);

        builder.clearParams();
    };

    // If we came here from a bind directive we need to make use
    // of the definition / config info that has already been resolved.
    if (bindInfo) {
        auto defResult = comp.getDefinition(defName, *context.scope, syntax.type.range(),
                                            *bindInfo);
        if (defResult.configRoot) {
            SLANG_ASSERT(parentInst && parentInst->parentInstance);
            auto rc = comp.emplace<ResolvedConfig>(*defResult.configRoot,
                                                   *parentInst->parentInstance);
            resolvedConfig = rc;

            if (!bindInfo->isNewConfigRoot) {
                // This is not a new config root, so normally we'd use our parent's
                // config. For binds though we don't know the right parent scope
                // because it's the scope that contains the bind directive, not the
                // one that contains the instance, so recreate it here.
                defResult.configRoot = nullptr;
                rc->liblist = bindInfo->liblist;
            }
        }

        createInstances(defResult, nullptr);
        return;
    }

    if (resolvedConfig) {
        ResolvedInstanceRules instanceRules;
        resolveInstanceOverrides(*resolvedConfig, context, syntax, defName, diag::UnknownModule,
                                 instanceRules);
        if (!instanceRules.empty()) {
            for (auto& [defResult, instSyntax] : instanceRules)
                createInstances(defResult, instSyntax);
            return;
        }
    }

    // Simple case: look up the definition and create all instances in one go.
    auto defResult = comp.getDefinition(defName, *context.scope, syntax.type.range(),
                                        diag::UnknownModule, syntax.attributes);
    createInstances(defResult, nullptr);
}

void InstanceSymbol::fromFixupSyntax(Compilation& comp, const DefinitionSymbol& definition,
                                     const DataDeclarationSyntax& syntax, const ASTContext& context,
                                     SmallVectorBase<const Symbol*>& results) {
    auto missing = [&](TokenKind tk, SourceLocation loc) {
        return Token::createMissing(comp, tk, loc);
    };

    // Fabricate a fake instantiation syntax to let us reuse all of the real logic
    // for this fixup case.
    SmallVector<TokenOrSyntax, 4> instances;
    for (auto decl : syntax.declarators) {
        if (decl->name.valueText().empty())
            continue;

        auto loc = decl->name.location();
        if (!instances.empty())
            instances.push_back(missing(TokenKind::Comma, loc));

        loc = loc + decl->name.rawText().length();
        context.addDiag(diag::InstanceMissingParens, loc) << definition.getKindString();

        auto instName = comp.emplace<InstanceNameSyntax>(decl->name, decl->dimensions);
        auto instance = comp.emplace<HierarchicalInstanceSyntax>(
            instName, missing(TokenKind::OpenParenthesis, loc), nullptr,
            missing(TokenKind::CloseParenthesis, loc));

        instances.push_back(instance);
    }

    auto instantiation = comp.emplace<HierarchyInstantiationSyntax>(
        nullptr, syntax.type->getFirstToken(), nullptr,
        SeparatedSyntaxList<HierarchicalInstanceSyntax>(comp, instances), syntax.semi);

    SmallVector<const Symbol*> implicitNets;
    fromSyntax(comp, *instantiation, context, results, implicitNets);
    SLANG_ASSERT(implicitNets.empty());
}

const DefinitionSymbol& InstanceSymbol::getDefinition() const {
    return body.getDefinition();
}

bool InstanceSymbol::isModule() const {
    return getDefinition().definitionKind == DefinitionKind::Module;
}

bool InstanceSymbol::isInterface() const {
    return getDefinition().definitionKind == DefinitionKind::Interface;
}

bool InstanceSymbol::isTopLevel() const {
    auto parent = getParentScope();
    return parent && parent->asSymbol().kind == SymbolKind::Root &&
           !body.flags.has(InstanceFlags::Uninstantiated);
}

const PortConnection* InstanceSymbol::getPortConnection(const PortSymbol& port) const {
    if (!connectionMap)
        resolvePortConnections();

    auto it = connectionMap->find(reinterpret_cast<uintptr_t>(&port));
    if (it == connectionMap->end())
        return nullptr;

    return reinterpret_cast<const PortConnection*>(it->second);
}

const PortConnection* InstanceSymbol::getPortConnection(const InterfacePortSymbol& port) const {
    if (!connectionMap)
        resolvePortConnections();

    auto it = connectionMap->find(reinterpret_cast<uintptr_t>(&port));
    if (it == connectionMap->end())
        return nullptr;

    return reinterpret_cast<const PortConnection*>(it->second);
}

std::span<const PortConnection* const> InstanceSymbol::getPortConnections() const {
    if (!connectionMap)
        resolvePortConnections();
    return connections;
}

void InstanceSymbol::resolvePortConnections() const {
    // Note: the order of operations here is very subtly important.
    // In order to resolve connections, we need to actually know our list of ports.
    // Asking the body for the list of ports requires fully elaborating the instance,
    // especially because of things like non-ansi port declarations which might be
    // deep in the body. That process of elaboration can actually depend back on the
    // port connections because of interface ports.
    // For example:
    //
    //     interface I #(parameter int i) (); endinterface
    //     module M(I iface, input logic [iface.i - 1 : 0] foo);
    //         localparam int j = $bits(foo);
    //     endmodule
    //
    // In order to resolve connections for an instance of M, we elaborate its body,
    // which then requires evaluating $bits(foo) which then depends on the connection
    // provided to `iface`. In the code, this translates to a reetrant call to this
    // function; the first time we call getPortList() on the body will call back in here.
    auto portList = body.getPortList();
    if (connectionMap)
        return;

    auto scope = getParentScope();
    SLANG_ASSERT(scope);

    auto& comp = scope->getCompilation();
    connectionMap = comp.allocPointerMap();

    auto syntax = getSyntax();
    if (!syntax || syntax->kind != SyntaxKind::HierarchicalInstance) {
        // If this is a top level module and we have interface ports, the user has
        // the option of allowing it by automatically instantiating interface instances
        // to connect them to.
        if (isTopLevel() && comp.hasFlag(CompilationFlags::AllowTopLevelIfacePorts))
            connectDefaultIfacePorts();
        return;
    }

    SmallVector<const PortConnection*> conns;
    PortConnection::makeConnections(*this, portList,
                                    syntax->as<HierarchicalInstanceSyntax>().connections, conns);

    for (auto conn : conns) {
        connectionMap->emplace(reinterpret_cast<uintptr_t>(&conn->port),
                               reinterpret_cast<uintptr_t>(conn));
    }
    connections = conns.copy(comp);
}

struct IfaceParamAccess {
    std::string_view portName;
    std::string_view paramName;
    SmallVector<const ExpressionSyntax*, 4> elementSelectors;
};

static bool parseIfacePortBase(const ExpressionSyntax& expr, std::string_view& portName,
                               SmallVectorBase<const ExpressionSyntax*>& selectors) {
    if (expr.kind == SyntaxKind::IdentifierName) {
        portName = expr.as<IdentifierNameSyntax>().identifier.valueText();
        return true;
    }

    if (expr.kind == SyntaxKind::IdentifierSelectName) {
        auto& selected = expr.as<IdentifierSelectNameSyntax>();
        portName = selected.identifier.valueText();
        for (auto select : selected.selectors) {
            if (!select->selector || select->selector->kind != SyntaxKind::BitSelect)
                return false;

            selectors.push_back(select->selector->as<BitSelectSyntax>().expr);
        }
        return true;
    }

    if (expr.kind == SyntaxKind::ElementSelectExpression) {
        auto& selected = expr.as<ElementSelectExpressionSyntax>();
        if (!selected.select->selector ||
            selected.select->selector->kind != SyntaxKind::BitSelect) {
            return false;
        }

        if (!parseIfacePortBase(*selected.left, portName, selectors))
            return false;

        selectors.push_back(selected.select->selector->as<BitSelectSyntax>().expr);
        return true;
    }

    return false;
}

// Returns the port and parameter names if `expr` is `<port>.<param>`. The access can parse either
// as a member-access expression or, when the left side could be a scope, as a dotted scoped name.
static std::optional<IfaceParamAccess> asPortParamAccess(const ExpressionSyntax& expr) {
    if (expr.kind == SyntaxKind::MemberAccessExpression) {
        auto& access = expr.as<MemberAccessExpressionSyntax>();
        IfaceParamAccess result;
        if (!parseIfacePortBase(*access.left, result.portName, result.elementSelectors))
            return std::nullopt;

        result.paramName = access.name.valueText();
        return result;
    }

    if (expr.kind == SyntaxKind::ScopedName) {
        auto& scoped = expr.as<ScopedNameSyntax>();
        if (scoped.separator.kind != TokenKind::Dot)
            return std::nullopt;
        if (scoped.right->kind != SyntaxKind::IdentifierName)
            return std::nullopt;

        IfaceParamAccess result;
        if (!parseIfacePortBase(*scoped.left, result.portName, result.elementSelectors))
            return std::nullopt;

        result.paramName = scoped.right->as<IdentifierNameSyntax>().identifier.valueText();
        return result;
    }

    return std::nullopt;
}

using IfacePortMap = SmallMap<std::string_view, const InterfacePortSymbol*, 8>;

struct IfaceParamConstraintMatch {
    const InterfacePortSymbol* port;
    std::string_view paramName;
    const ExpressionSyntax* constraintExpr;
    SmallVector<const ExpressionSyntax*, 4> elementSelectors;
    bool isType;
};

// Given a `$static_assert` condition expression, see if it pins an interface port parameter to a
// constant. Two shapes are recognized (with either operand on the left):
//   - value:  `<port>.<param> == <expr>`
//   - type:   `type(<port>.<param>) == type(<expr>)`
static std::optional<IfaceParamConstraintMatch> matchIfaceParamConstraint(
    const ExpressionSyntax& condition, const IfacePortMap& ifacePorts) {
    if (condition.kind != SyntaxKind::EqualityExpression)
        return std::nullopt;

    auto& binExpr = condition.as<BinaryExpressionSyntax>();
    const ExpressionSyntax* paramExpr = binExpr.left;
    const ExpressionSyntax* constraintExpr = binExpr.right;

    // In the type form both sides are `type(...)` references. Keep the full constraint expression
    // for use as the parameter assignment, but unwrap the candidate parameter expression for
    // matching the port access.
    const bool isType = paramExpr->kind == SyntaxKind::TypeReference &&
                        constraintExpr->kind == SyntaxKind::TypeReference;
    auto getParamAccess = [&](const ExpressionSyntax& expr)
        -> std::optional<std::pair<const InterfacePortSymbol*, IfaceParamAccess>> {
        auto& access = isType ? *expr.as<TypeReferenceSyntax>().expr : expr;
        auto result = asPortParamAccess(access);
        if (!result)
            return std::nullopt;

        auto portIt = ifacePorts.find(result->portName);
        if (portIt == ifacePorts.end())
            return std::nullopt;

        return std::pair{portIt->second, std::move(*result)};
    };

    auto paramAccess = getParamAccess(*paramExpr);
    if (!paramAccess) {
        std::swap(paramExpr, constraintExpr);
        paramAccess = getParamAccess(*paramExpr);
        if (!paramAccess)
            return std::nullopt;
    }

    return IfaceParamConstraintMatch{paramAccess->first, paramAccess->second.paramName,
                                     constraintExpr,
                                     std::move(paramAccess->second.elementSelectors), isType};
}

struct IfaceParamAssignment {
    std::string_view paramName;
    const ExpressionSyntax* constraintExpr;
};

using IfaceParamAssignmentMap =
    flat_hash_map<const InterfacePortSymbol*, std::vector<IfaceParamAssignment>>;

// Scan direct-body `$static_assert`s once and collect the parameter assignments they imply for
// each interface port. Asserts nested in generate blocks are skipped because their constraints are
// conditional, but parameter assignments must be applied before elaborating generate branches.
static IfaceParamAssignmentMap collectIfaceParamAssignments(const InstanceBodySymbol& body) {
    auto bodySyntax = body.getSyntax() ? body.getSyntax()->as_if<ModuleDeclarationSyntax>()
                                       : nullptr;
    if (!bodySyntax)
        return {};

    IfacePortMap ifacePorts;
    for (auto port : body.getPortList()) {
        if (port->kind == SymbolKind::InterfacePort) {
            auto& ifacePort = port->as<InterfacePortSymbol>();
            if (ifacePort.interfaceDef)
                ifacePorts.emplace(ifacePort.name, &ifacePort);
        }
    }

    ASTContext context(body, LookupLocation::max);
    IfaceParamAssignmentMap result;
    for (auto member : bodySyntax->members) {
        if (member->kind != SyntaxKind::ElabSystemTask)
            continue;

        auto& task = member->as<ElabSystemTaskSyntax>();
        if (SemanticFacts::getElabSystemTaskKind(task.name) != ElabSystemTaskKind::StaticAssert)
            continue;
        if (!task.arguments || task.arguments->parameters.empty())
            continue;

        auto firstArg = task.arguments->parameters[0];
        if (firstArg->kind != SyntaxKind::OrderedArgument)
            continue;

        // Unwrap the property/sequence wrappers down to a plain expression.
        auto& propExpr = *firstArg->as<OrderedArgumentSyntax>().expr;
        if (propExpr.kind != SyntaxKind::SimplePropertyExpr)
            continue;

        auto& seqExpr = *propExpr.as<SimplePropertyExprSyntax>().expr;
        if (seqExpr.kind != SyntaxKind::SimpleSequenceExpr)
            continue;

        auto& simpleSeq = seqExpr.as<SimpleSequenceExprSyntax>();
        if (simpleSeq.repetition)
            continue;

        auto match = matchIfaceParamConstraint(*simpleSeq.expr, ifacePorts);
        if (!match)
            continue;

        // Only override parameters the interface actually declares, and require the constraint
        // form to agree with the parameter kind. Localparams cannot be overridden.
        auto& def = *match->port->interfaceDef;
        auto declIt = std::ranges::find(def.parameters, match->paramName,
                                        &DefinitionSymbol::ParameterDecl::name);
        if (declIt == def.parameters.end() || declIt->isLocalParam ||
            declIt->isTypeParam != match->isType) {
            continue;
        }

        auto dims = match->port->getDeclaredRange();
        if (!dims || dims->size() != match->elementSelectors.size())
            continue;

        // An interface instance array has one shared parameterization. The selectors identify a
        // valid element whose parameter can appear in the assertion; the inferred assignment is
        // applied to every element below.
        bool validPath = true;
        for (size_t i = 0; i < dims->size(); i++) {
            auto& selectorExpr = Expression::bind(*match->elementSelectors[i], context);
            auto selectorValue = context.tryEval(selectorExpr);
            auto index = selectorValue.isInteger() ? selectorValue.integer().as<int32_t>()
                                                   : std::optional<int32_t>{};
            if (selectorExpr.hasHierarchicalReference() || !index ||
                !(*dims)[i].containsPoint(*index)) {
                validPath = false;
                break;
            }
        }
        if (!validPath)
            continue;

        // The assignment is bound before default interface instances exist, so values that
        // traverse the instance hierarchy could observe stale parameter defaults. Restrict
        // inference to expressions that are constant without any hierarchical references.
        if (!match->isType) {
            auto& expr = Expression::bind(*match->constraintExpr, context);
            if (expr.hasHierarchicalReference() || !context.tryEval(expr))
                continue;
        }
        else {
            auto& typeRef = match->constraintExpr->as<TypeReferenceSyntax>();
            auto access = asPortParamAccess(*typeRef.expr);
            if (access && ifacePorts.contains(access->portName))
                continue;
        }

        result[match->port].push_back({match->paramName, match->constraintExpr});
    }

    return result;
}

static Symbol* recurseDefaultIfaceInst(Compilation& comp, const InterfacePortSymbol& port,
                                       const InstanceSymbol*& firstInst,
                                       ParameterBuilder& paramBuilder,
                                       std::span<const ConstantRange>::iterator it,
                                       std::span<const ConstantRange>::iterator end) {
    if (it == end) {
        auto& body = InstanceBodySymbol::fromDefinition(comp, *port.interfaceDef, port.location,
                                                        paramBuilder, InstanceFlags::None);

        auto& result = *comp.emplace<InstanceSymbol>(port.name, port.location, body, 0u);

        if (!firstInst)
            firstInst = &result;
        return &result;
    }

    ConstantRange range = *it++;
    if (range.width() > comp.getOptions().maxInstanceArray)
        return &InstanceArraySymbol::createEmpty(comp, port.name, port.location);

    SmallVector<const Symbol*> elements;
    for (uint32_t i = 0; i < range.width(); i++) {
        auto symbol = recurseDefaultIfaceInst(comp, port, firstInst, paramBuilder, it, end);
        symbol->name = "";
        elements.push_back(symbol);
    }

    auto result = comp.emplace<InstanceArraySymbol>(comp, port.name, port.location,
                                                    elements.copy(comp), range);
    for (auto element : elements)
        result->addMember(*element);

    return result;
}

void InstanceSymbol::connectDefaultIfacePorts() const {
    auto parent = getParentScope();
    SLANG_ASSERT(parent);

    auto& comp = parent->getCompilation();
    ASTContext context(body, LookupLocation::max);

    // The body of the instantiating module may contain `$static_assert` constraints that
    // pin interface-port parameters to specific values; we honor those when synthesizing
    // the default interface instances below. Ideally one day the language will allow
    // specifying these constraints in the port declaration itself, or typdefing parameterized
    // interfaces.
    auto ifaceParamAssignments = collectIfaceParamAssignments(body);

    // If this is itself an interface created for a port, check whether we're about to
    // create another instance of an interface that we're already inside of. That would
    // never end, since each one would need another to connect to its own ports.
    auto isRecursive = [&](const DefinitionSymbol& def) {
        for (auto inst = this; inst; inst = comp.getDefaultIfaceOwner(*inst)) {
            if (&inst->getDefinition() == &def)
                return true;
        }
        return false;
    };

    SmallVector<const PortConnection*> conns;
    for (auto port : body.getPortList()) {
        if (port->kind == SymbolKind::InterfacePort) {
            auto& ifacePort = port->as<InterfacePortSymbol>();
            if (ifacePort.interfaceDef) {
                auto& def = *ifacePort.interfaceDef;
                if (isRecursive(def)) {
                    body.addDiag(diag::InfinitelyRecursiveHierarchy, port->location) << def.name;
                    continue;
                }

                ParameterBuilder paramBuilder(*def.getParentScope(), def.name, def.parameters);
                paramBuilder.setInstanceContext(context);
                if (comp.hasFlag(CompilationFlags::AllowInvalidTop))
                    paramBuilder.setSuppressErrors(true);

                if (auto it = ifaceParamAssignments.find(&ifacePort);
                    it != ifaceParamAssignments.end()) {
                    for (auto& assignment : it->second) {
                        paramBuilder.addAssignment(assignment.paramName,
                                                   *assignment.constraintExpr);
                    }
                }

                Symbol* inst;
                const ModportSymbol* modport = nullptr;
                if (auto dims = ifacePort.getDeclaredRange()) {
                    const InstanceSymbol* firstInst = nullptr;
                    inst = recurseDefaultIfaceInst(comp, ifacePort, firstInst, paramBuilder,
                                                   dims->begin(), dims->end());
                    if (inst->kind == SymbolKind::Instance)
                        comp.noteDefaultIface(inst->as<InstanceSymbol>(), *this);

                    // Set the parent before looking up the modport, since that
                    // elaborates the interface body which may need to look upward.
                    inst->setParent(*parent);

                    if (firstInst) {
                        auto portRange = SourceRange{port->location,
                                                     port->location + port->name.length()};
                        modport = ifacePort.getModport(context, *firstInst, portRange);
                    }
                }
                else {
                    inst = &InstanceArraySymbol::createEmpty(comp, port->name, port->location);
                    inst->setParent(*parent);
                }

                conns.emplace_back(
                    comp.emplace<PortConnection>(ifacePort, std::pair{inst, modport}, nullptr));
                connectionMap->emplace(reinterpret_cast<uintptr_t>(port),
                                       reinterpret_cast<uintptr_t>(conns.back()));
            }
        }
    }
    connections = conns.copy(comp);
}

void InstanceSymbol::serializeTo(ASTSerializer& serializer) const {
    if (canonicalBody &&
        !serializer.getCompilation().hasFlag(CompilationFlags::DisableInstanceCaching)) {
        serializer.writeLink("body", *canonicalBody);
    }
    else {
        serializer.write("body", body);
    }

    serializer.startArray("connections");
    for (auto conn : getPortConnections()) {
        serializer.startObject();
        conn->serializeTo(serializer);
        serializer.endObject();
    }
    serializer.endArray();
}

InstanceBodySymbol::InstanceBodySymbol(Compilation& compilation, const DefinitionSymbol& definition,
                                       const HierarchyOverrideNode* hierarchyOverrideNode,
                                       bitmask<InstanceFlags> flags) :
    Symbol(SymbolKind::InstanceBody, definition.name, definition.location),
    Scope(compilation, this), hierarchyOverrideNode(hierarchyOverrideNode), flags(flags),
    definition(definition) {

    setParent(*definition.getParentScope(), definition.getIndex());
}

InstanceBodySymbol& InstanceBodySymbol::fromDefinition(
    Compilation& compilation, const DefinitionSymbol& definition, SourceLocation instanceLoc,
    bitmask<InstanceFlags> flags, const HierarchyOverrideNode* hierarchyOverrideNode,
    const ConfigBlockSymbol* configBlock, const ConfigRule* configRule) {

    ParameterBuilder paramBuilder(*definition.getParentScope(), definition.name,
                                  definition.parameters);
    paramBuilder.setForceInvalidValues(flags.has(InstanceFlags::Uninstantiated));
    if (compilation.hasFlag(CompilationFlags::AllowInvalidTop) &&
        instanceLoc == definition.location) {
        paramBuilder.setSuppressErrors(true);
    }
    if (hierarchyOverrideNode)
        paramBuilder.setOverrides(hierarchyOverrideNode);

    if (configRule && configRule->paramOverrides) {
        SLANG_ASSERT(configBlock);
        paramBuilder.setConfigScope(*configBlock);
        paramBuilder.setAssignments(*configRule->paramOverrides, /* isFromConfig */ true);
    }

    return fromDefinition(compilation, definition, instanceLoc, paramBuilder, flags);
}

InstanceBodySymbol& InstanceBodySymbol::fromDefinition(Compilation& comp,
                                                       const DefinitionSymbol& definition,
                                                       SourceLocation instanceLoc,
                                                       ParameterBuilder& paramBuilder,
                                                       bitmask<InstanceFlags> flags) {
    auto overrideNode = paramBuilder.getOverrides();
    auto result = comp.emplace<InstanceBodySymbol>(comp, definition, overrideNode, flags);

    auto& declSyntax = definition.getSyntax()->as<ModuleDeclarationSyntax>();
    result->setSyntax(declSyntax);

    // Package imports from the header always come first. With a wildcard port list
    // the header (including its imports) comes from the extern declaration, since
    // the ports and parameters taken from it can depend on those imports [23.5, 26.4].
    if (definition.externHeader) {
        for (auto import : definition.externHeader->imports)
            result->addMembers(*import);
    }
    for (auto import : declSyntax.header->imports)
        result->addMembers(*import);

    // Add in all parameter ports.
    SmallVector<const ParameterSymbolBase*> params;
    auto paramIt = definition.parameters.begin();
    while (paramIt != definition.parameters.end()) {
        auto& decl = *paramIt;
        if (!decl.isPortParam)
            break;

        auto& param = paramBuilder.createParam(decl, *result, instanceLoc);
        params.push_back(&param);
        paramIt++;
    }

    if (definition.portList)
        result->addMembers(*definition.portList);

    // Finally add members from the body.
    auto createParam = [&](auto& declarator) {
        SLANG_ASSERT(paramIt != definition.parameters.end());

        auto& decl = *paramIt;
        SLANG_ASSERT(declarator.name.valueText() == decl.name);

        auto& param = paramBuilder.createParam(decl, *result, instanceLoc);
        params.push_back(&param);
        paramIt++;
    };

    auto addBodyMembers = [&](auto& self, const SyntaxList<MemberSyntax>& members) -> void {
        for (auto member : members) {
            if (member->kind == SyntaxKind::GenerateRegion) {
                // Generate regions have no semantic meaning, so just add their
                // members directly; this ensures parameters in them get overrides.
                self(self, member->as<GenerateRegionSyntax>().members);
            }
            else if (member->kind != SyntaxKind::ParameterDeclarationStatement) {
                result->addMembers(*member);
            }
            else {
                // If this is a parameter declaration we will create the symbol manually
                // as we need to apply any overrides.
                auto paramBase = member->as<ParameterDeclarationStatementSyntax>().parameter;
                if (paramBase->kind == SyntaxKind::ParameterDeclaration) {
                    for (auto declarator : paramBase->as<ParameterDeclarationSyntax>().declarators)
                        createParam(*declarator);
                }
                else {
                    for (auto declarator :
                         paramBase->as<TypeParameterDeclarationSyntax>().declarators) {
                        createParam(*declarator);
                    }
                }
            }
        }
    };
    addBodyMembers(addBodyMembers, declSyntax.members);

    // Make note of any bind directives targeting this instance.
    if (overrideNode) {
        for (auto& [bindInfo, targetDefSyntax] : overrideNode->binds) {
            if (targetDefSyntax) {
                auto def = comp.getDefinition(*result,
                                              targetDefSyntax->as<ModuleDeclarationSyntax>());
                if (def) {
                    // const_cast is ok; we just created this definition in an addMembers call
                    // above.
                    const_cast<DefinitionSymbol*>(def)->bindDirectives.push_back(bindInfo);
                }
            }
            else {
                result->setNeedElaboration();
                result->flags |= InstanceFlags::TargetedByBind;
            }
        }
    }

    if (!definition.bindDirectives.empty()) {
        result->setNeedElaboration();
        result->flags |= InstanceFlags::TargetedByBind;
        comp.noteInstanceWithDefBind(*result);
    }

    result->parameters = params.copy(comp);
    return *result;
}

void InstanceBodySymbol::finishElaboration(function_ref<void(const Symbol&)> insertCB) const {
    // Force port types to resolve so that back references to internal
    // variables and nets are known.
    for (auto port : portList) {
        switch (port->kind) {
            case SymbolKind::Port:
                port->as<PortSymbol>().getType();
                break;
            case SymbolKind::MultiPort:
                port->as<MultiPortSymbol>().getType();
                break;
            default:
                break;
        }
    }

    // If there are bind directives targeting this instance we need to apply them now.
    if (flags.has(InstanceFlags::TargetedByBind)) {
        SmallSet<const BindDirectiveSyntax*, 4> seenBindDirectives;
        ASTContext context(*this, LookupLocation::max, ASTFlags::BindInstantiation);
        auto handleBind = [&](const BindDirectiveInfo& info) {
            if (!seenBindDirectives.emplace(info.bindSyntax).second) {
                addDiag(diag::DuplicateBind, info.bindSyntax->sourceRange());
                return;
            }

            // The instantiation is resolved in this scope, not the one that contains the
            // bind directive, so any enums it declares need to go here too. The const_cast
            // is ok; this is the same as adding members via insertCB.
            const_cast<InstanceBodySymbol*>(this)->addEnumMembers(*info.bindSyntax->instantiation);

            SmallVector<const Symbol*> instances;
            SmallVector<const Symbol*> implicitNets;
            if (info.bindSyntax->instantiation->kind == SyntaxKind::CheckerInstantiation) {
                CheckerInstanceSymbol::fromSyntax(
                    info.bindSyntax->instantiation->as<CheckerInstantiationSyntax>(), context,
                    instances, implicitNets, InstanceFlags::FromBind);
            }
            else {
                InstanceSymbol::fromSyntax(
                    getCompilation(),
                    info.bindSyntax->instantiation->as<HierarchyInstantiationSyntax>(), context,
                    instances, implicitNets, &info);
            }

            for (auto sym : implicitNets)
                insertCB(*sym);
            for (auto sym : instances)
                insertCB(*sym);
        };

        if (auto node = hierarchyOverrideNode) {
            for (auto& [bindInfo, targetDefSyntax] : node->binds) {
                if (!targetDefSyntax)
                    handleBind(bindInfo);
            }
        }

        for (auto& bindInfo : getDefinition().bindDirectives)
            handleBind(bindInfo);
    }
}

const Symbol* InstanceBodySymbol::findPort(std::string_view portName) const {
    for (auto port : getPortList()) {
        if (port->name == portName)
            return port;
    }
    return nullptr;
}

bool InstanceBodySymbol::hasSameType(const InstanceBodySymbol& other) const {
    if (&other == this)
        return true;

    if (&definition != &other.definition)
        return false;

    // Make sure both bodies are elaborated before resolving parameter values.
    // Otherwise a lookup from within a parameter initializer can trigger elaboration,
    // which resolves port types that may in turn refer back to that same parameter,
    // resulting in a spurious recursive definition error.
    ensureElaborated();
    other.ensureElaborated();

    auto nonlocal = std::views::filter([](auto& paramBase) { return !paramBase->isLocalParam(); });
    auto getSym = std::views::transform([](auto& paramBase) { return &paramBase->symbol; });
    return ParameterSymbolBase::allMatching(parameters | nonlocal | getSym,
                                            other.parameters | nonlocal | getSym);
}

void InstanceBodySymbol::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("definition", definition);
}

std::string_view InstanceArraySymbol::getArrayName() const {
    auto scope = getParentScope();
    if (scope && scope->asSymbol().kind == SymbolKind::InstanceArray)
        return scope->asSymbol().as<InstanceArraySymbol>().getArrayName();

    return name;
}

InstanceArraySymbol& InstanceArraySymbol::createEmpty(Compilation& compilation,
                                                      std::string_view name, SourceLocation loc) {
    return *compilation.emplace<InstanceArraySymbol>(compilation, name, loc,
                                                     std::span<const Symbol* const>{},
                                                     ConstantRange());
}

void InstanceArraySymbol::serializeTo(ASTSerializer& serializer) const {
    serializer.write("range", range.toString());
}

template<typename TSyntax>
static void createUninstantiatedDef(Compilation& compilation, const TSyntax& syntax,
                                    const HierarchicalInstanceSyntax* instanceSyntax,
                                    std::string_view moduleName, const ASTContext& context,
                                    std::span<const Expression* const> params,
                                    SmallVectorBase<const Symbol*>& results,
                                    SmallVectorBase<const Symbol*>& implicitNets,
                                    SmallSet<std::string_view, 8>& implicitNetNames,
                                    const NetType& netType) {
    detail::createImplicitNets(*instanceSyntax, context, netType, InstanceFlags::None,
                               implicitNetNames, implicitNets);

    auto [name, loc] = detail::getNameLoc(*instanceSyntax);
    auto sym = compilation.emplace<UninstantiatedDefSymbol>(name, loc, moduleName, params);
    sym->setSyntax(*instanceSyntax);
    sym->setAttributes(*context.scope, syntax.attributes);
    results.push_back(sym);
}

template<typename TSyntax>
static void createUninstantiatedDefs(Compilation& compilation, const TSyntax& syntax,
                                     std::string_view moduleName, const ASTContext& context,
                                     std::span<const Expression* const> params,
                                     SmallVectorBase<const Symbol*>& results,
                                     SmallVectorBase<const Symbol*>& implicitNets) {
    SmallSet<std::string_view, 8> implicitNetNames;
    auto& netType = context.scope->getDefaultNetType();
    for (auto instanceSyntax : syntax.instances) {
        createUninstantiatedDef(compilation, syntax, instanceSyntax, moduleName, context, params,
                                results, implicitNets, implicitNetNames, netType);
    }
}

static std::span<const Expression* const> createUninstantiatedParams(
    const HierarchyInstantiationSyntax& syntax, const ASTContext& context) {

    SmallVector<const Expression*> params;
    if (syntax.parameters) {
        auto& comp = context.getCompilation();
        for (auto expr : syntax.parameters->parameters) {
            // Empty expressions are just ignored here.
            const ExpressionSyntax* connSyntax = nullptr;
            if (expr->kind == SyntaxKind::OrderedParamAssignment)
                connSyntax = expr->as<OrderedParamAssignmentSyntax>().expr;
            else if (expr->kind == SyntaxKind::NamedParamAssignment)
                connSyntax = expr->as<NamedParamAssignmentSyntax>().expr;

            if (connSyntax) {
                params.push_back(&Expression::bindRValue(comp.getErrorType(), *connSyntax, {},
                                                         context, ASTFlags::AllowDataType));
            }
        }
    }

    return params.copy(context.getCompilation());
}

void UninstantiatedDefSymbol::fromSyntax(Compilation& compilation,
                                         const HierarchyInstantiationSyntax& syntax,
                                         const ASTContext& parentContext,
                                         SmallVectorBase<const Symbol*>& results,
                                         SmallVectorBase<const Symbol*>& implicitNets) {
    ASTContext context = parentContext.resetFlags(ASTFlags::NonProcedural);
    auto params = createUninstantiatedParams(syntax, context);

    createUninstantiatedDefs(compilation, syntax, syntax.type.valueText(), context, params, results,
                             implicitNets);
}

void UninstantiatedDefSymbol::fromSyntax(
    Compilation& compilation, const HierarchyInstantiationSyntax& syntax,
    const HierarchicalInstanceSyntax* specificInstance, const ASTContext& parentContext,
    SmallVectorBase<const Symbol*>& results, SmallVectorBase<const Symbol*>& implicitNets,
    SmallSet<std::string_view, 8>& implicitNetNames, const NetType& netType) {

    ASTContext context = parentContext.resetFlags(ASTFlags::NonProcedural);
    auto params = createUninstantiatedParams(syntax, context);

    if (specificInstance) {
        createUninstantiatedDef(compilation, syntax, specificInstance, syntax.type.valueText(),
                                context, params, results, implicitNets, implicitNetNames, netType);
    }
    else {
        for (auto instanceSyntax : syntax.instances) {
            createUninstantiatedDef(compilation, syntax, instanceSyntax, syntax.type.valueText(),
                                    context, params, results, implicitNets, implicitNetNames,
                                    netType);
        }
    }
}

void UninstantiatedDefSymbol::fromSyntax(Compilation& compilation,
                                         const PrimitiveInstantiationSyntax& syntax,
                                         const HierarchicalInstanceSyntax* specificInstance,
                                         const ASTContext& parentContext,
                                         SmallVectorBase<const Symbol*>& results,
                                         SmallVectorBase<const Symbol*>& implicitNets,
                                         SmallSet<std::string_view, 8>& implicitNetNames) {
    ASTContext context = parentContext.resetFlags(ASTFlags::NonProcedural);
    auto& netType = context.scope->getDefaultNetType();

    if (specificInstance) {
        createUninstantiatedDef(compilation, syntax, specificInstance, syntax.type.valueText(),
                                context, {}, results, implicitNets, implicitNetNames, netType);
    }
    else {
        for (auto instanceSyntax : syntax.instances) {
            createUninstantiatedDef(compilation, syntax, instanceSyntax, syntax.type.valueText(),
                                    context, {}, results, implicitNets, implicitNetNames, netType);
        }
    }
}

void UninstantiatedDefSymbol::fromSyntax(Compilation& compilation,
                                         const CheckerInstantiationSyntax& syntax,
                                         const ASTContext& parentContext,
                                         SmallVectorBase<const Symbol*>& results,
                                         SmallVectorBase<const Symbol*>& implicitNets) {
    ASTContext context = parentContext.resetFlags(ASTFlags::NonProcedural);
    createUninstantiatedDefs(compilation, syntax, syntax.type->getLastToken().valueText(), context,
                             {}, results, implicitNets);

    for (auto sym : results)
        sym->as<UninstantiatedDefSymbol>().mustBeChecker = true;
}

static const AssertionExpr* bindUnknownPortConn(const ASTContext& context,
                                                const PropertyExprSyntax& syntax) {
    // We have to check for a simple reference to an interface instance or port here,
    // since we don't know whether this is an interface port connection or even
    // a normal connection with a virtual interface type.
    const auto flags = ASTFlags::AllowUnboundedLiteral | ASTFlags::StreamingAllowed |
                       ASTFlags::UnknownPortConn;
    const SyntaxNode* node = &syntax;
    if (node->kind == SyntaxKind::SimplePropertyExpr) {
        node = node->as<SimplePropertyExprSyntax>().expr;
        if (node->kind == SyntaxKind::SimpleSequenceExpr) {
            auto& simpSeq = node->as<SimpleSequenceExprSyntax>();
            if (!simpSeq.repetition) {
                auto& comp = context.getCompilation();
                const ExpressionSyntax* expr = simpSeq.expr;
                while (expr->kind == SyntaxKind::ParenthesizedExpression)
                    expr = expr->as<ParenthesizedExpressionSyntax>().expression;

                if (NameSyntax::isKind(expr->kind)) {
                    LookupResult result;
                    Lookup::name(expr->as<NameSyntax>(), context, LookupFlags::None, result);
                    if (result.found) {
                        auto symbol = result.found;
                        if (symbol->kind == SymbolKind::Modport ||
                            symbol->kind == SymbolKind::InterfacePort ||
                            symbol->kind == SymbolKind::Instance ||
                            symbol->kind == SymbolKind::InstanceArray ||
                            symbol->kind == SymbolKind::UninstantiatedDef) {

                            auto hierRef = HierarchicalReference::fromLookup(comp, result);
                            auto hre = comp.emplace<ArbitrarySymbolExpression>(
                                *context.scope, *symbol, comp.getVoidType(), &hierRef,
                                syntax.sourceRange());

                            return comp.emplace<SimpleAssertionExpr>(*hre, std::nullopt);
                        }
                    }
                }

                // Bind self-determined so that typeable connections keep their real
                // type. The UnknownPortConn flag suppresses diagnostics for the
                // genuinely context-dependent expressions that have no such type.
                return comp.emplace<SimpleAssertionExpr>(Expression::bind(*expr, context, flags),
                                                         std::nullopt);
            }
        }
    }

    return &AssertionExpr::bind(syntax,
                                context.resetFlags(ASTFlags::AssertionInstanceArgCheck | flags));
}

std::span<const AssertionExpr* const> UninstantiatedDefSymbol::getPortConnections() const {
    if (!ports) {
        auto syntax = getSyntax();
        auto scope = getParentScope();
        SLANG_ASSERT(syntax && scope);

        auto& comp = scope->getCompilation();
        ASTContext context(*scope, LookupLocation::after(*this));

        SmallVector<const AssertionExpr*> results;
        SmallVector<std::string_view, 8> names;
        for (auto port : syntax->as<HierarchicalInstanceSyntax>().connections) {
            if (port->kind == SyntaxKind::OrderedPortConnection) {
                names.push_back(""sv);
                results.push_back(
                    bindUnknownPortConn(context, *port->as<OrderedPortConnectionSyntax>().expr));
            }
            else if (port->kind == SyntaxKind::NamedPortConnection) {
                auto& npc = port->as<NamedPortConnectionSyntax>();
                names.push_back(npc.name.valueText());

                if (auto ex = npc.expr) {
                    results.push_back(bindUnknownPortConn(context, *ex));
                }
                else if (npc.openParen) {
                    auto emptyExpr = comp.emplace<EmptyArgumentExpression>(comp.getVoidType(),
                                                                           npc.sourceRange());
                    results.push_back(comp.emplace<SimpleAssertionExpr>(*emptyExpr, std::nullopt));
                }
                else {
                    auto idName = comp.emplace<IdentifierNameSyntax>(npc.name);
                    auto simpSeq = comp.emplace<SimpleSequenceExprSyntax>(*idName, nullptr);
                    auto propExpr = comp.emplace<SimplePropertyExprSyntax>(*simpSeq);
                    results.push_back(bindUnknownPortConn(context, *propExpr));
                }
            }
        }

        ports = results.copy(comp);
        portNames = names.copy(comp);

        for (auto port : *ports) {
            if (port->kind == AssertionExprKind::Invalid)
                continue;

            if (port->kind != AssertionExprKind::Simple ||
                port->as<SimpleAssertionExpr>().repetition) {
                mustBeChecker = true;
                break;
            }
        }
    }
    return *ports;
}

std::span<std::string_view const> UninstantiatedDefSymbol::getPortNames() const {
    if (!ports)
        getPortConnections();
    return portNames;
}

bool UninstantiatedDefSymbol::isChecker() const {
    if (!ports)
        getPortConnections();
    return mustBeChecker;
}

void UninstantiatedDefSymbol::serializeTo(ASTSerializer& serializer) const {
    serializer.write("definitionName", definitionName);

    serializer.startArray("parameters");
    for (auto expr : paramExpressions)
        serializer.serialize(*expr);
    serializer.endArray();

    auto conns = getPortConnections();
    auto names = getPortNames();
    SLANG_ASSERT(conns.size() == names.size());

    serializer.startArray("ports");
    for (size_t i = 0; i < conns.size(); i++) {
        serializer.startObject();
        if (!names[i].empty())
            serializer.write("name", names[i]);

        if (mustBeChecker) {
            serializer.write("expr", *conns[i]);
        }
        else {
            serializer.write("expr", conns[i]->as<SimpleAssertionExpr>().expr);
        }

        serializer.endObject();
    }
    serializer.endArray();
}

namespace {

PrimitiveInstanceSymbol* createPrimInst(Compilation& compilation, const Scope& scope,
                                        const PrimitiveSymbol& primitive,
                                        const HierarchicalInstanceSyntax& syntax,
                                        std::span<const AttributeInstanceSyntax* const> attributes,
                                        SmallVectorBase<uint32_t>& path) {
    auto [name, loc] = ast::detail::getNameLoc(syntax);
    auto result = compilation.emplace<PrimitiveInstanceSymbol>(name, loc, primitive);
    result->arrayPath = path.copy(compilation);
    result->setSyntax(syntax);
    result->setAttributes(scope, attributes);
    return result;
}

using DimIterator = SyntaxList<VariableDimensionSyntax>::const_iterator;

Symbol* recursePrimArray(Compilation& comp, const PrimitiveSymbol& primitive,
                         const HierarchicalInstanceSyntax& instance, const ASTContext& context,
                         DimIterator it, DimIterator end,
                         std::span<const AttributeInstanceSyntax* const> attributes,
                         SmallVectorBase<uint32_t>& path) {
    if (it == end)
        return createPrimInst(comp, *context.scope, primitive, instance, attributes, path);

    SLANG_ASSERT(instance.decl);
    auto nameToken = instance.decl->name;
    auto& dimSyntax = **it;
    ++it;

    // Evaluate the dimensions of the array. If this fails for some reason,
    // make up an empty array so that we don't get further errors when
    // things try to reference this symbol.
    auto dim = context.evalDimension(dimSyntax, /* requireRange */ true, /* isPacked */ false);
    if (!dim.isRange()) {
        auto result = &InstanceArraySymbol::createEmpty(comp, nameToken.valueText(),
                                                        nameToken.location());
        result->setSyntax(instance);
        return result;
    }

    ConstantRange range = dim.range;
    if (range.width() > comp.getOptions().maxInstanceArray) {
        auto& diag = context.addDiag(diag::MaxInstanceArrayExceeded, dimSyntax.sourceRange());
        diag << "primitive"sv << comp.getOptions().maxInstanceArray;
        auto result = &InstanceArraySymbol::createEmpty(comp, nameToken.valueText(),
                                                        nameToken.location());
        result->setSyntax(instance);
        return result;
    }

    SmallVector<const Symbol*> elements;
    for (uint32_t i = 0; i < range.width(); i++) {
        path.push_back(i);
        auto symbol = recursePrimArray(comp, primitive, instance, context, it, end, attributes,
                                       path);
        path.pop_back();

        symbol->name = "";
        elements.push_back(symbol);
    }

    auto result = comp.emplace<InstanceArraySymbol>(comp, nameToken.valueText(),
                                                    nameToken.location(), elements.copy(comp),
                                                    range);
    result->setSyntax(instance);
    for (auto element : elements)
        result->addMember(*element);

    return result;
}

template<typename TSyntax>
void createPrimitives(const PrimitiveSymbol& primitive, const TSyntax& syntax,
                      const HierarchicalInstanceSyntax* specificInstance, const ASTContext& context,
                      SmallVectorBase<const Symbol*>& results,
                      SmallVectorBase<const Symbol*>& implicitNets,
                      SmallSet<std::string_view, 8>& implicitNetNames) {
    SmallVector<uint32_t> path;

    auto& comp = context.getCompilation();
    auto& netType = context.scope->getDefaultNetType();

    auto createInst = [&](const HierarchicalInstanceSyntax* instance) {
        path.clear();
        detail::createImplicitNets(*instance, context, netType, InstanceFlags::None,
                                   implicitNetNames, implicitNets);

        if (!instance->decl) {
            results.push_back(createPrimInst(comp, *context.scope, primitive, *instance,
                                             syntax.attributes, path));
        }
        else {
            auto dims = instance->decl->dimensions;
            auto symbol = recursePrimArray(comp, primitive, *instance, context, dims.begin(),
                                           dims.end(), syntax.attributes, path);
            results.push_back(symbol);
        }
    };

    if (specificInstance) {
        createInst(specificInstance);
    }
    else {
        for (auto instance : syntax.instances)
            createInst(instance);
    }
}

} // namespace

void PrimitiveInstanceSymbol::fromSyntax(const PrimitiveSymbol& primitive,
                                         const HierarchyInstantiationSyntax& syntax,
                                         const HierarchicalInstanceSyntax* specificInstance,
                                         const ASTContext& context,
                                         SmallVectorBase<const Symbol*>& results,
                                         SmallVectorBase<const Symbol*>& implicitNets,
                                         SmallSet<std::string_view, 8>& implicitNetNames) {
    createPrimitives(primitive, syntax, specificInstance, context, results, implicitNets,
                     implicitNetNames);
}

void PrimitiveInstanceSymbol::fromSyntax(const PrimitiveInstantiationSyntax& syntax,
                                         const ASTContext& context,
                                         SmallVectorBase<const Symbol*>& results,
                                         SmallVectorBase<const Symbol*>& implicitNets) {
    SmallSet<std::string_view, 8> implicitNetNames;
    auto& comp = context.getCompilation();
    auto name = syntax.type.valueText();

    // If the type is not an identifier then it should be a gate keyword.
    if (syntax.type.kind != TokenKind::Identifier) {
        auto prim = comp.getGateType(name);
        SLANG_ASSERT(prim);
        createPrimitives(*prim, syntax, nullptr, context, results, implicitNets, implicitNetNames);
        return;
    }

    auto createPrims = [&](const Compilation::DefinitionLookupResult& defResult,
                           const HierarchicalInstanceSyntax* specificInstance) {
        if (defResult.configRule)
            defResult.configRule->isUsed = true;

        auto def = defResult.definition;
        if (def) {
            if (def->kind == SymbolKind::Primitive) {
                createPrimitives(def->as<PrimitiveSymbol>(), syntax, specificInstance, context,
                                 results, implicitNets, implicitNetNames);
                return;
            }

            SLANG_ASSERT(syntax.strength || syntax.delay);
            if (syntax.strength) {
                auto& diag = context.addDiag(diag::InstanceWithStrength,
                                             syntax.strength->sourceRange());
                diag << def->name;
                if (specificInstance)
                    diag << specificInstance->sourceRange();
            }
            else if (comp.hasFlag(CompilationFlags::AllowBareValParamAssignment) &&
                     syntax.delay->kind == SyntaxKind::DelayControl) {
                // We're allowing this to be a hierarchical instantiation with a single param
                // assignment, and just pretending the parentheses were provided.
                auto& delaySyntax = syntax.delay->as<DelaySyntax>();
                auto& delayVal = *delaySyntax.delayValue;

                SmallVector<TokenOrSyntax> parameters;
                parameters.push_back(comp.emplace<OrderedParamAssignmentSyntax>(delayVal));

                auto missing = [&](TokenKind tk, SourceLocation loc) {
                    return Token::createMissing(comp, tk, loc);
                };

                auto pvas = comp.emplace<ParameterValueAssignmentSyntax>(
                    delaySyntax.hash,
                    missing(TokenKind::OpenParenthesis, delayVal.getFirstToken().location()),
                    SeparatedSyntaxList<ParamAssignmentSyntax>(comp, parameters),
                    missing(TokenKind::CloseParenthesis, delayVal.getLastToken().location()));

                // Rebuild the instance list. The const_casts are fine because
                // we're going to immediately treat them as const again below.
                SmallVector<TokenOrSyntax> instanceBuf;
                if (specificInstance) {
                    instanceBuf.push_back(
                        const_cast<HierarchicalInstanceSyntax*>(specificInstance));
                }
                else {
                    for (auto inst : syntax.instances)
                        instanceBuf.push_back(const_cast<HierarchicalInstanceSyntax*>(inst));
                }

                auto instantiation = comp.emplace<HierarchyInstantiationSyntax>(
                    syntax.attributes, syntax.type, pvas,
                    SeparatedSyntaxList<HierarchicalInstanceSyntax>(comp, instanceBuf),
                    syntax.semi);
                InstanceSymbol::fromSyntax(comp, *instantiation, context, results, implicitNets);
                return;
            }
            else {
                auto& diag = context.addDiag(diag::InstanceWithDelay,
                                             syntax.delay->getFirstToken().location() + 1);
                if (specificInstance)
                    diag << specificInstance->sourceRange();
            }
        }
        UninstantiatedDefSymbol::fromSyntax(comp, syntax, specificInstance, context, results,
                                            implicitNets, implicitNetNames);
    };

    // Check if there are configuration instance override paths to check.
    auto parentInst = context.scope->getContainingInstance();
    if (parentInst && parentInst->parentInstance && parentInst->parentInstance->resolvedConfig) {
        ResolvedInstanceRules instanceRules;
        resolveInstanceOverrides(*parentInst->parentInstance->resolvedConfig, context, syntax, name,
                                 diag::UnknownPrimitive, instanceRules);
        if (!instanceRules.empty()) {
            for (auto& [defResult, instSyntax] : instanceRules)
                createPrims(defResult, instSyntax);
            return;
        }
    }

    // Simple case; just create the primitive instances.
    auto defResult = comp.getDefinition(name, *context.scope, syntax.type.range(),
                                        diag::UnknownPrimitive);
    createPrims(defResult, nullptr);
}

// Uwire nets can't be connected to bidirectional switch terminals [6.6.2].
static void checkBiDiUWires(const ASTContext& context, const Expression& terminal) {
    terminal.visitSymbolReferences([&](const Expression& expr, const Symbol& symbol) {
        if (symbol.kind == SymbolKind::ModportPort) {
            if (auto conn = symbol.as<ModportPortSymbol>().getConnectionExpr())
                checkBiDiUWires(context, *conn);
        }
        else if (symbol.kind == SymbolKind::Net &&
                 symbol.as<NetSymbol>().netType.netKind == NetType::UWire) {
            context.addDiag(diag::BiDiSwitchUWire, expr.sourceRange) << symbol.name;
        }
    });
}

std::span<const Expression* const> PrimitiveInstanceSymbol::getPortConnections() const {
    if (!ports) {
        auto syntax = getSyntax();
        auto scope = getParentScope();
        SLANG_ASSERT(syntax && scope);

        auto& comp = scope->getCompilation();
        // An interconnect net connected to a primitive terminal is treated
        // as though it were a scalar wire [23.3.3.7.2].
        ASTContext context(*scope, LookupLocation::after(*this),
                           ASTFlags::NonProcedural | ASTFlags::DisallowUDNT |
                               ASTFlags::AllowInterconnect);
        context.setInstance(*this);

        SmallVector<const ExpressionSyntax*> conns;
        auto& his = syntax->as<HierarchicalInstanceSyntax>();
        for (auto port : his.connections) {
            if (port->kind == SyntaxKind::OrderedPortConnection) {
                auto expr = context.requireSimpleExpr(
                    *port->as<OrderedPortConnectionSyntax>().expr);
                if (!expr) {
                    ports.emplace();
                    return *ports;
                }

                conns.push_back(expr);
            }
            else if (port->kind != SyntaxKind::EmptyPortConnection ||
                     primitiveType.primitiveKind != PrimitiveSymbol::UserDefined) {
                context.addDiag(diag::InvalidPrimitivePortConn, port->sourceRange());
                ports.emplace();
                return *ports;
            }
            else {
                context.addDiag(diag::EmptyUdpPort, port->sourceRange());
                conns.push_back(nullptr);
            }
        }

        auto& logic_t = comp.getLogicType();
        SmallVector<const Expression*> results;
        if (primitiveType.primitiveKind == PrimitiveSymbol::NInput ||
            primitiveType.primitiveKind == PrimitiveSymbol::NOutput) {
            // Some of the built-in gates allow n-inputs or n-outputs; handle those specially.
            if (conns.size() < 2) {
                auto& diag = context.addDiag(diag::InvalidNGateCount, his.openParen.location());
                diag << primitiveType.name;
                ports.emplace();
                return *ports;
            }

            for (size_t i = 0; i < conns.size(); i++) {
                ArgumentDirection dir;
                if (primitiveType.primitiveKind == PrimitiveSymbol::NInput)
                    dir = i == 0 ? ArgumentDirection::Out : ArgumentDirection::In;
                else
                    dir = (i == conns.size() - 1) ? ArgumentDirection::In : ArgumentDirection::Out;

                SLANG_ASSERT(conns[i]);
                results.push_back(&Expression::bindArgument(logic_t, dir, {}, *conns[i], context));
            }
        }
        else {
            if (conns.size() != primitiveType.ports.size()) {
                auto& diag = context.addDiag(diag::PrimitivePortCountWrong,
                                             his.openParen.location());
                diag << primitiveType.name;
                diag << conns.size() << primitiveType.ports.size();
                ports.emplace();
                return *ports;
            }

            const bool isBiDi = primitiveType.primitiveKind == PrimitiveSymbol::BiDiSwitch;
            for (size_t i = 0; i < conns.size(); i++) {
                if (!conns[i])
                    continue;

                ArgumentDirection dir = ArgumentDirection::In;
                auto& port = *primitiveType.ports[i];
                switch (port.direction) {
                    case PrimitivePortDirection::In:
                        dir = ArgumentDirection::In;
                        break;
                    case PrimitivePortDirection::InOut:
                        dir = ArgumentDirection::InOut;
                        break;
                    case PrimitivePortDirection::Out:
                    case PrimitivePortDirection::OutReg:
                        dir = ArgumentDirection::Out;
                        break;
                }

                if (isBiDi && i < 2) {
                    // Bidirectional switches allow UDNT connections for their
                    // first two arguments.
                    ASTContext argCtx = context;
                    argCtx.flags &= ~ASTFlags::DisallowUDNT;
                    argCtx.flags |= ASTFlags::LAndRValue;

                    // In an array of instances the connections are sliced
                    // per instance, as for the other terminals.
                    if (arrayPath.empty()) {
                        results.push_back(
                            &Expression::bindLValue(*conns[i], argCtx, AssignFlags::InOutPort));
                    }
                    else {
                        results.push_back(&Expression::bindLValue(*conns[i], logic_t, argCtx,
                                                                  /* isInout */ true));
                    }
                }
                else {
                    results.push_back(
                        &Expression::bindArgument(logic_t, dir, {}, *conns[i], context));
                }
            }

            if (isBiDi) {
                for (size_t i = 0; i < 2 && i < results.size(); i++)
                    checkBiDiUWires(context, *results[i]);
            }

            // The bidirectional terminals of the resistive switches can only
            // connect to scalar nets or bit-selects of vector nets.
            if (primitiveType.name.starts_with("rtran")) {
                for (size_t i = 0; i < 2 && i < results.size(); i++) {
                    auto expr = results[i];
                    if (expr->kind == ExpressionKind::Assignment)
                        expr = &expr->as<AssignmentExpression>().left();

                    // Non-integral connections (e.g. user-defined nettypes)
                    // are diagnosed elsewhere.
                    if (expr->bad() || !expr->type->isIntegral())
                        continue;

                    if (!expr->type->isScalar() ||
                        (expr->kind != ExpressionKind::NamedValue &&
                         expr->kind != ExpressionKind::HierarchicalValue &&
                         expr->kind != ExpressionKind::ElementSelect)) {
                        auto& diag = context.addDiag(diag::RTranTerminalNotScalar,
                                                     expr->sourceRange);
                        diag << primitiveType.name;
                    }
                }
            }

            // Additional checking for bidi switches: the first two ports
            // must be both UDNTs or neither.
            if (isBiDi && results.size() >= 2) {
                auto sym0 = results[0]->getSymbolReference();
                auto sym1 = results[1]->getSymbolReference();
                if (sym0 && sym1 && sym0->kind == SymbolKind::Net &&
                    sym1->kind == SymbolKind::Net) {

                    auto& nt0 = sym0->as<NetSymbol>().netType;
                    auto& nt1 = sym1->as<NetSymbol>().netType;

                    auto reportDiag = [&] {
                        auto& diag = context.addDiag(diag::BiDiSwitchNetTypes, location);
                        diag << nt0.name << nt1.name;
                        diag << results[0]->sourceRange << results[1]->sourceRange;
                    };

                    if (!nt0.isBuiltIn() && !nt1.isBuiltIn()) {
                        if (&nt0 != &nt1)
                            reportDiag();
                    }
                    else if (!nt0.isBuiltIn() || !nt1.isBuiltIn()) {
                        reportDiag();
                    }
                }
            }
        }

        ports = results.copy(scope->getCompilation());
    }
    return *ports;
}

const TimingControl* PrimitiveInstanceSymbol::getDelay() const {
    if (delay)
        return *delay;

    auto scope = getParentScope();
    auto syntax = getSyntax();
    if (!scope || !syntax || !syntax->parent) {
        delay = nullptr;
        return nullptr;
    }

    ASTContext context(*scope, LookupLocation::before(*this), ASTFlags::NonProcedural);

    auto& parent = *syntax->parent;
    if (parent.kind == SyntaxKind::HierarchyInstantiation) {
        if (auto params = parent.as<HierarchyInstantiationSyntax>().parameters) {
            delay = &Delay3Control::fromParams(scope->getCompilation(), *params, context);
            if (delay.value()->kind == TimingControlKind::Delay3) {
                if (auto d3 = delay.value()->as<Delay3Control>().expr3)
                    context.addDiag(diag::Delay3UdpNotAllowed, d3->sourceRange);
            }
            return *delay;
        }
    }
    else {
        auto delaySyntax = parent.as<PrimitiveInstantiationSyntax>().delay;
        if (delaySyntax) {
            delay = &TimingControl::bind(*delaySyntax, context);
            return *delay;
        }
    }

    delay = nullptr;
    return nullptr;
}

std::pair<std::optional<DriveStrength>, std::optional<DriveStrength>> PrimitiveInstanceSymbol::
    getDriveStrength() const {

    auto syntax = getSyntax();
    if (syntax && syntax->parent && syntax->parent->kind == SyntaxKind::PrimitiveInstantiation) {
        auto& pis = syntax->parent->as<PrimitiveInstantiationSyntax>();
        if (pis.strength)
            return SemanticFacts::getDriveStrength(*pis.strength);
    }
    return {};
}

void PrimitiveInstanceSymbol::serializeTo(ASTSerializer& serializer) const {
    serializer.writeLink("primitiveType", primitiveType);

    serializer.startArray("ports");
    for (auto expr : getPortConnections())
        serializer.serialize(*expr);
    serializer.endArray();

    if (auto delayCtrl = getDelay())
        serializer.write("delay", *delayCtrl);

    auto [ds0, ds1] = getDriveStrength();
    if (ds0)
        serializer.write("driveStrength0", toString(*ds0));
    if (ds1)
        serializer.write("driveStrength1", toString(*ds1));
}

namespace detail {

std::pair<std::string_view, SourceLocation> getNameLoc(const HierarchicalInstanceSyntax& syntax) {
    std::string_view name;
    SourceLocation loc;
    if (syntax.decl) {
        name = syntax.decl->name.valueText();
        loc = syntax.decl->name.location();
    }
    else {
        name = "";
        loc = syntax.getFirstToken().location();
    }
    return std::make_pair(name, loc);
}

void createImplicitNets(const HierarchicalInstanceSyntax& instance, const ASTContext& context,
                        const NetType& netType, bitmask<InstanceFlags> flags,
                        SmallSet<std::string_view, 8>& implicitNetNames,
                        SmallVectorBase<const Symbol*>& results) {
    // If no default nettype is set, we don't create implicit nets.
    if (netType.isError())
        return;

    ASTContext ctx = context;
    if (flags.has(InstanceFlags::FromBind))
        ctx.flags |= ASTFlags::BindInstantiation;

    for (auto conn : instance.connections) {
        const PropertyExprSyntax* expr = nullptr;
        switch (conn->kind) {
            case SyntaxKind::OrderedPortConnection:
                expr = conn->as<OrderedPortConnectionSyntax>().expr;
                break;
            case SyntaxKind::NamedPortConnection:
                expr = conn->as<NamedPortConnectionSyntax>().expr;
                break;
            default:
                break;
        }

        if (!expr)
            continue;

        SmallVector<const IdentifierNameSyntax*> implicitNets;
        Expression::findPotentiallyImplicitNets(*expr, ctx, implicitNets);

        for (auto ins : implicitNets) {
            if (implicitNetNames.emplace(ins->identifier.valueText()).second)
                results.push_back(&NetSymbol::createImplicit(ctx, *ins, netType));
        }
    }
}

} // namespace detail

} // namespace slang::ast
