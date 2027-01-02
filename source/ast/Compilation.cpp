//------------------------------------------------------------------------------
// Compilation.cpp
// Central manager for compilation processes
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/Compilation.h"

#include "ConstEvalChecks.h"
#include "ElabVisitors.h"
#include "builtins/Builtins.h"
#include <fmt/format.h>
#include <mutex>

#include "slang/ast/ScriptSession.h"
#include "slang/ast/SystemSubroutine.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/TypePrinter.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/diagnostics/Diagnostics.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/LookupDiags.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/syntax/SyntaxVisitor.h"
#include "slang/text/CharInfo.h"
#include "slang/text/SourceManager.h"
#include "slang/util/TimeTrace.h"

using namespace slang::parsing;

namespace slang::ast::builtins {

Builtins Builtins::Instance;

void registerGateTypes(Compilation&);
const PackageSymbol& createStdPackage(Compilation&);

} // namespace slang::ast::builtins

namespace slang::ast {

struct Compilation::ConstantCallCache {
    // Owning version of ConstantCallKey that is stored in the map.
    struct StoredKey {
        const SubroutineSymbol* subroutine;
        std::vector<ConstantValue> args;

        explicit StoredKey(const ConstantCallKey& key) :
            subroutine(key.subroutine), args(key.args.begin(), key.args.end()) {}

        ConstantCallKey view() const { return {subroutine, args}; }
    };

    // Both functors are transparent so that lookups don't need to copy arguments.
    struct Hash {
        using is_transparent = void;

        size_t operator()(const ConstantCallKey& key) const {
            size_t h = 0;
            hash_combine(h, key.subroutine.get());
            for (auto& arg : key.args)
                hash_combine(h, arg.hash());
            return h;
        }

        size_t operator()(const StoredKey& key) const { return (*this)(key.view()); }
    };

    struct Equal {
        using is_transparent = void;

        bool operator()(const ConstantCallKey& a, const ConstantCallKey& b) const {
            // Arguments must be identical, not merely equal: e.g. 0.0 and -0.0
            // compare equal but a function can tell them apart.
            return a.subroutine == b.subroutine &&
                   std::ranges::equal(a.args, b.args,
                                      [](auto& l, auto& r) { return l.isIdentical(r); });
        }

        bool operator()(const StoredKey& a, const ConstantCallKey& b) const {
            return (*this)(a.view(), b);
        }
        bool operator()(const ConstantCallKey& a, const StoredKey& b) const {
            return (*this)(a, b.view());
        }
        bool operator()(const StoredKey& a, const StoredKey& b) const {
            return (*this)(a.view(), b.view());
        }
    };

    // Bounds the memory used by the cache. Going over the limit only
    // costs performance; calls that don't fit are evaluated normally.
    static constexpr size_t MaxEntries = 1 << 16;

    flat_hash_map<StoredKey, ConstantCallResult, Hash, Equal> map;
};

Compilation::Compilation(const Bag& options, const SourceLibrary* defaultLib) :
    options(options.getOrDefault<CompilationOptions>()),
    constantCallCache(std::make_unique<ConstantCallCache>()), tempDiag({}, {}),
    netAliasAllocator(*this), defaultLibPtr(defaultLib) {

    // Construct all built-in types.
    auto& bi = builtins::Builtins::Instance;
    bitType = &bi.bitType;
    logicType = &bi.logicType;
    intType = &bi.intType;
    byteType = &bi.byteType;
    integerType = &bi.integerType;
    realType = &bi.realType;
    shortRealType = &bi.shortRealType;
    stringType = &bi.stringType;
    voidType = &bi.voidType;
    errorType = &ErrorType::Instance;

    auto regType = &bi.regType;
    auto shortIntType = &bi.shortIntType;
    auto longIntType = &bi.longIntType;
    auto timeType = &bi.timeType;
    auto realTimeType = &bi.realTimeType;
    auto chandleType = &bi.chandleType;
    auto nullType = &bi.nullType;
    auto eventType = &bi.eventType;
    auto unboundedType = &bi.unboundedType;
    auto typeRefType = &bi.typeRefType;
    auto untypedType = &bi.untypedType;
    auto sequenceType = &bi.sequenceType;
    auto propertyType = &bi.propertyType;

    // Register built-in types for lookup by syntax kind.
    knownTypes.reserve(32);
    knownTypes[SyntaxKind::ShortIntType] = shortIntType;
    knownTypes[SyntaxKind::IntType] = intType;
    knownTypes[SyntaxKind::LongIntType] = longIntType;
    knownTypes[SyntaxKind::ByteType] = byteType;
    knownTypes[SyntaxKind::BitType] = bitType;
    knownTypes[SyntaxKind::LogicType] = logicType;
    knownTypes[SyntaxKind::RegType] = regType;
    knownTypes[SyntaxKind::IntegerType] = integerType;
    knownTypes[SyntaxKind::TimeType] = timeType;
    knownTypes[SyntaxKind::RealType] = realType;
    knownTypes[SyntaxKind::RealTimeType] = realTimeType;
    knownTypes[SyntaxKind::ShortRealType] = shortRealType;
    knownTypes[SyntaxKind::StringType] = stringType;
    knownTypes[SyntaxKind::CHandleType] = chandleType;
    knownTypes[SyntaxKind::NullLiteralExpression] = nullType;
    knownTypes[SyntaxKind::VoidType] = voidType;
    knownTypes[SyntaxKind::EventType] = eventType;
    knownTypes[SyntaxKind::WildcardLiteralExpression] = unboundedType;
    knownTypes[SyntaxKind::TypeReference] = typeRefType;
    knownTypes[SyntaxKind::Untyped] = untypedType;
    knownTypes[SyntaxKind::SequenceType] = sequenceType;
    knownTypes[SyntaxKind::PropertyType] = propertyType;
    knownTypes[SyntaxKind::Unknown] = errorType;

#define MAKE_NETTYPE(type)                                               \
    knownNetTypes[TokenKind::type##Keyword] = std::make_unique<NetType>( \
        NetType::type, LexerFacts::getTokenKindText(TokenKind::type##Keyword), *logicType)

    knownNetTypes.reserve(16);
    MAKE_NETTYPE(Wire);
    MAKE_NETTYPE(WAnd);
    MAKE_NETTYPE(WOr);
    MAKE_NETTYPE(Tri);
    MAKE_NETTYPE(TriAnd);
    MAKE_NETTYPE(TriOr);
    MAKE_NETTYPE(Tri0);
    MAKE_NETTYPE(Tri1);
    MAKE_NETTYPE(TriReg);
    MAKE_NETTYPE(Supply0);
    MAKE_NETTYPE(Supply1);
    MAKE_NETTYPE(UWire);
    MAKE_NETTYPE(Interconnect);

    knownNetTypes[TokenKind::Unknown] = std::make_unique<NetType>(NetType::Unknown, "<error>",
                                                                  *logicType);
    wireNetType = knownNetTypes[TokenKind::WireKeyword].get();

#undef MAKE_NETTYPE

    root = std::make_unique<RootSymbol>(*this);

    // Copy in all built-in system tasks, functions, and methods.
    systemSubroutines = bi.systemSubroutines;
    subroutineNameMap = bi.subroutineNameMap;
    methodMap = bi.methodMap;

    // Register the built-in std package.
    stdPkg = &builtins::createStdPackage(*this);
    packageMap[stdPkg->name].push_back(stdPkg);

    // Register the built-in gate types.
    builtins::registerGateTypes(*this);

    // Register the default library.
    if (defaultLibPtr) {
        SLANG_ASSERT(defaultLibPtr->isDefault);
    }
    else {
        defaultLibMem = std::make_unique<SourceLibrary>("work"s, INT_MAX);
        defaultLibMem->isDefault = true;
        defaultLibPtr = defaultLibMem.get();
    }
    libraryNameMap[defaultLibPtr->name] = defaultLibPtr;

    // Set a default handler for printing types and symbol paths, for convenience.
    static std::once_flag onceFlag;
    std::call_once(onceFlag, [] {
        DiagnosticEngine::setDefaultFormatter<const Type*>(std::make_unique<TypeArgFormatter>());
        DiagnosticEngine::setDefaultSymbolPathCB(
            [](const Symbol& sym) { return sym.getHierarchicalPath(); });
    });

    // Reset systemId counters that may have been changed due to creation of types
    // in the std package.
    nextEnumSystemId = 1;
    nextStructSystemId = 1;
    nextUnionSystemId = 1;
}

Compilation::~Compilation() = default;

void Compilation::addSyntaxTree(std::shared_ptr<SyntaxTree> tree) {
    SLANG_ASSERT(!isFrozen());

    if (!tree)
        SLANG_THROW(std::invalid_argument("tree cannot be null"));

    if (finalized)
        SLANG_THROW(std::logic_error("The compilation has already been finalized"));

    if (&tree->sourceManager() != sourceManager) {
        if (!sourceManager)
            sourceManager = &tree->sourceManager();
        else {
            SLANG_THROW(std::logic_error(
                "All syntax trees added to the compilation must use the same source manager"));
        }
    }

    auto lib = tree->getSourceLibrary();
    if (lib) {
        auto& entry = libraryNameMap[lib->name];
        SLANG_ASSERT(entry == nullptr || entry == lib);
        entry = lib;
    }
    else {
        lib = defaultLibPtr;
    }

    const SyntaxNode& node = tree->root();
    const SyntaxNode* topNode = &node;
    while (topNode->parent)
        topNode = topNode->parent;

    auto unit = emplace<CompilationUnitSymbol>(*this, *lib);
    unit->setSyntax(*topNode);
    root->addMember(*unit);
    compilationUnits.push_back(unit);

    for (auto& [n, meta] : tree->getMetadata().nodeMeta) {
        SyntaxMetadata result;
        result.tree = tree.get();
        result.defaultNetType = &getNetType(meta.defaultNetType);
        result.timeScale = meta.timeScale;

        switch (meta.unconnectedDrive) {
            case TokenKind::Pull0Keyword:
                result.unconnectedDrive = UnconnectedDrive::Pull0;
                break;
            case TokenKind::Pull1Keyword:
                result.unconnectedDrive = UnconnectedDrive::Pull1;
                break;
            default:
                result.unconnectedDrive = UnconnectedDrive::None;
                break;
        }

        result.cellDefine = meta.cellDefine;

        syntaxMetadata[n] = result;
    }

    for (auto ref : tree->getMetadata().refs) {
        if (auto inst = ref->as_if<HierarchyInstantiationSyntax>())
            globalInstantiations.emplace(inst->type.valueText());
    }

    if (node.kind == SyntaxKind::CompilationUnit) {
        for (auto member : node.as<CompilationUnitSyntax>().members)
            unit->addMembers(*member);
    }
    else if (node.kind == SyntaxKind::LibraryMap) {
        for (auto member : node.as<LibraryMapSyntax>().members)
            unit->addMembers(*member);
    }
    else {
        unit->addMembers(node);
    }

    syntaxTrees.emplace_back(std::move(tree));
    cachedParseDiagnostics.reset();
}

std::span<const std::shared_ptr<SyntaxTree>> Compilation::getSyntaxTrees() const {
    return syntaxTrees;
}

std::span<const CompilationUnitSymbol* const> Compilation::getCompilationUnits() const {
    return compilationUnits;
}

std::vector<const Symbol*> Compilation::getDefinitions() const {
    std::vector<const Symbol*> result;
    for (auto& [key, val] : definitionMap) {
        for (auto sym : val.first) {
            result.insert(std::ranges::upper_bound(result, sym->name, {},
                                                   [](auto item) { return item->name; }),
                          sym);
        }
    }

    return result;
}

std::vector<const PackageSymbol*> Compilation::getPackages() const {
    std::vector<const PackageSymbol*> result;
    for (auto& [name, pkgs] : packageMap) {
        result.insert(std::ranges::upper_bound(result, name, {},
                                               [](auto item) { return item->name; }),
                      pkgs.begin(), pkgs.end());
    }
    return result;
}

TimeScaleValue Compilation::getSimulationTimeUnit() const {
    // The simulation time unit is the smallest time precision used in the design [3.14.3].
    // Compilation units and packages that don't declare their own time scale only
    // participate if they contain constructs that run in terms of the time scale they
    // inherit.
    std::optional<TimeScaleValue> result;
    auto check = [&](const std::optional<TimeScale>& ts) {
        auto precision = ts.value_or(TimeScale()).precision;
        result = result ? std::min(*result, precision) : precision;
    };

    for (auto unit : getCompilationUnits()) {
        if (unit->usesTimeScale)
            check(unit->timeScale);
    }

    // Note that the built-in std package never participates here.
    for (auto& [name, pkgs] : packageMap) {
        for (auto pkg : pkgs) {
            if (pkg->usesTimeScale)
                check(pkg->timeScale);
        }
    }

    for (auto& [key, val] : definitionMap) {
        for (auto sym : val.first) {
            if (sym->kind == SymbolKind::Definition)
                check(sym->as<DefinitionSymbol>().timeScale);
        }
    }

    if (result)
        return *result;
    return getDefaultTimeScale().value_or(TimeScale()).precision;
}

const SourceLibrary* Compilation::getSourceLibrary(std::string_view name) const {
    if (auto it = libraryNameMap.find(name); it != libraryNameMap.end())
        return it->second;
    return nullptr;
}

const RootSymbol& Compilation::getRoot() {
    return getRoot(/* skipDefParamsAndBinds */ false);
}

const RootSymbol& Compilation::getRoot(bool skipDefParamsAndBinds) {
    if (finalized)
        return *root;

    SLANG_ASSERT(!isFrozen());

    // Resolve default lib list now that we have all syntax trees added.
    defaultLiblist.reserve(options.defaultLiblist.size());
    for (auto& libName : options.defaultLiblist) {
        if (auto lib = getSourceLibrary(libName))
            defaultLiblist.push_back(lib);
    }

    // If any top-level parameter overrides were provided, parse them now.
    flat_hash_map<std::string_view, HierarchyOverrideNode::ParamOverride> cliOverrides;
    parseParamOverrides(skipDefParamsAndBinds, cliOverrides);

    // If there are defparams we need to fully resolve their values up front before
    // we start elaborating any instances.
    if (!skipDefParamsAndBinds) {
        for (auto& tree : syntaxTrees) {
            auto& meta = tree->getMetadata();
            if (meta.hasDefparams || meta.hasBindDirectives) {
                resolveDefParamsAndBinds();
                break;
            }
        }
    }

    SLANG_ASSERT(!finalizing);
    finalizing = true;
    auto guard = ScopeGuard([this] { finalizing = false; });

    auto isValidTop = [&](auto& definition) {
        if (hasFlag(CompilationFlags::AllowInvalidTop))
            return true;

        // All parameters must have defaults.
        for (auto& param : definition.parameters) {
            if (!param.hasDefault() &&
                (param.isTypeParam || cliOverrides.find(param.name) == cliOverrides.end())) {
                return false;
            }
        }
        return true;
    };

    // Find top level modules (and programs) that form the root of the design.
    // Iterate the definitions map before instantiating any top level modules,
    // since that can cause changes to the definition map itself.
    SmallVector<std::pair<DefinitionLookupResult, SourceRange>> topDefs;
    if (options.topModules.empty()) {
        for (auto& [key, defList] : definitionMap) {
            if (std::get<1>(key) != root.get())
                continue;

            for (auto defSym : defList.first) {
                // Ignore definitions that are not top level. Top level definitions are:
                // - Modules and programs
                // - Not nested
                // - Have no non-defaulted parameters
                // - Not instantiated anywhere
                // - Not in a library
                if (defSym->kind != SymbolKind::Definition)
                    continue;

                auto& def = defSym->as<DefinitionSymbol>();
                if (!def.sourceLibrary.isDefault ||
                    globalInstantiations.find(def.name) != globalInstantiations.end()) {
                    continue;
                }

                // Library definitions are never automatically instantiated in any capacity.
                if (!def.syntaxTree || !def.syntaxTree->isLibraryUnit) {
                    if (def.definitionKind == DefinitionKind::Module ||
                        def.definitionKind == DefinitionKind::Program) {
                        if (isValidTop(def)) {
                            // This definition can be automatically instantiated. Break out
                            // of the inner loop since there may be duplicate definitions
                            // with the same name; we only want to instantiate one of them.
                            topDefs.push_back({{&def}, {}});
                            break;
                        }
                    }
                }

                // Otherwise this definition is unreferenced and not automatically instantiated.
                unreferencedDefs.push_back(&def);
            }
        }
    }
    else {
        SmallMap<std::string_view, size_t, 4> topNameMap;
        auto tryAddTop = [&](DefinitionLookupResult result, SourceRange sourceRange) {
            // Make sure this definition's name doesn't collide with a top
            // module we already previously selected.
            auto def = result.definition;
            auto [it, inserted] = topNameMap.emplace(def->name, topDefs.size());
            if (inserted) {
                topDefs.push_back({result, sourceRange});
                SLANG_ASSERT(def->kind == SymbolKind::Definition);
                def->as<DefinitionSymbol>().noteInstantiated();
            }
            else {
                auto& diag = root->addDiag(diag::MultipleTopDupName, sourceRange.start()
                                                                         ? sourceRange
                                                                         : SourceRange::NoLocation);
                diag << def->name;

                auto& entry = topDefs[it->second];
                if (entry.first.configRoot)
                    diag.addNote(diag::NoteConfigRule, entry.second);
            }
        };

        // If the list of top modules has already been provided we just need to
        // find and instantiate them.
        for (auto userProvidedName : options.topModules) {
            // Find the target library, if there is one specified.
            auto searchName = userProvidedName;
            const SourceLibrary* targetLib = nullptr;
            if (auto idx = searchName.find('.'); idx != std::string_view::npos) {
                targetLib = getSourceLibrary(searchName.substr(0, idx));
                if (!targetLib) {
                    root->addDiag(diag::InvalidTopModule, SourceLocation::NoLocation)
                        << userProvidedName;
                    continue;
                }

                searchName = searchName.substr(idx + 1);
            }

            // A trailing ':config' is stripped -- it's there to allow the user
            // to disambiguate modules and config blocks.
            bool onlyConfig = false;
            constexpr std::string_view configSuffix = ":config";
            if (searchName.ends_with(configSuffix)) {
                onlyConfig = true;
                searchName = searchName.substr(0, searchName.length() - configSuffix.length());
            }

            if (!onlyConfig) {
                if (auto defIt = definitionMap.find(std::tuple{searchName, root.get()});
                    defIt != definitionMap.end()) {

                    const DefinitionSymbol* foundDef = nullptr;
                    for (auto defSym : defIt->second.first) {
                        if (defSym->kind != SymbolKind::Definition)
                            continue;

                        auto& def = defSym->as<DefinitionSymbol>();
                        if (&def.sourceLibrary == targetLib ||
                            (!targetLib && def.sourceLibrary.isDefault)) {
                            foundDef = &def;
                            break;
                        }
                    }

                    if (foundDef) {
                        if ((foundDef->definitionKind == DefinitionKind::Module ||
                             foundDef->definitionKind == DefinitionKind::Program) &&
                            isValidTop(*foundDef)) {

                            tryAddTop({foundDef}, {});
                        }
                        else {
                            // Otherwise, issue an error because the user asked us to instantiate
                            // this.
                            foundDef->getParentScope()->addDiag(diag::InvalidTopModule,
                                                                SourceLocation::NoLocation)
                                << userProvidedName;
                        }
                        continue;
                    }
                }
            }

            if (auto confIt = configBlocks.find(searchName); confIt != configBlocks.end()) {
                const ConfigBlockSymbol* foundConf = nullptr;
                for (auto conf : confIt->second) {
                    auto lib = conf->getSourceLibrary();
                    SLANG_ASSERT(lib);

                    if (lib == targetLib || (!targetLib && lib->isDefault)) {
                        foundConf = conf;
                        break;
                    }
                }

                if (foundConf) {
                    foundConf->isUsed = true;
                    for (auto& cell : foundConf->getTopCells())
                        tryAddTop({&cell.definition, foundConf, cell.rule}, cell.sourceRange);
                    continue;
                }
            }

            root->addDiag(diag::InvalidTopModule, SourceLocation::NoLocation) << userProvidedName;
        }

        // Go back through the definition map and find all definitions that are unused,
        // unreferenced in the design, and candidates for instantiating in unreferenced
        // form to get some error checking of their contents.
        for (auto& [key, defList] : definitionMap) {
            if (std::get<1>(key) != root.get())
                continue;

            for (auto defSym : defList.first) {
                if (defSym->kind != SymbolKind::Definition)
                    continue;

                auto& def = defSym->as<DefinitionSymbol>();
                if (globalInstantiations.find(def.name) == globalInstantiations.end() &&
                    def.sourceLibrary.isDefault && def.getInstanceCount() == 0) {
                    unreferencedDefs.push_back(&def);
                }
            }
        }
    }

    // Sort the list of definitions so that we get deterministic ordering of instances;
    // the order is otherwise dependent on iterating over a hash table.
    std::ranges::sort(topDefs, [](auto a, auto b) {
        return a.first.definition->name < b.first.definition->name;
    });
    std::ranges::sort(unreferencedDefs, [](auto a, auto b) { return a->name < b->name; });

    // If we have any cli param overrides we should apply them to each top-level instance.
    if (!cliOverrides.empty()) {
        for (auto [result, _] : topDefs) {
            auto& def = result.definition->as<DefinitionSymbol>();
            for (auto& param : def.parameters) {
                if (!param.isTypeParam && param.hasSyntax) {
                    auto it = cliOverrides.find(param.name);
                    if (it != cliOverrides.end()) {
                        hierarchyOverrides.childNodes[*def.getSyntax()].paramOverrides.emplace(
                            param.valueDecl, it->second);
                    }
                }
            }
        }
    }

    SmallVector<const InstanceSymbol*> topList;
    for (auto [result, _] : topDefs) {
        auto& def = result.definition->as<DefinitionSymbol>();
        HierarchyOverrideNode* hierarchyOverrideNode = nullptr;
        if (auto sit = hierarchyOverrides.childNodes.find(*def.getSyntax());
            sit != hierarchyOverrides.childNodes.end()) {
            hierarchyOverrideNode = &sit->second;
        }

        auto& instance = InstanceSymbol::createDefault(*this, def, hierarchyOverrideNode,
                                                       result.configRoot, result.configRule);
        root->addMember(instance);
        topList.push_back(&instance);
    }

    if (!hasFlag(CompilationFlags::LintMode | CompilationFlags::AllowTopLevelIfacePorts) &&
        topDefs.empty()) {
        root->addDiag(diag::NoTopModules, SourceLocation::NoLocation);
    }

    // For unreferenced definitions, go through and instantiate them with all empty
    // parameter values so that we get at least some semantic checking of the contents.
    if (!hasFlag(CompilationFlags::IgnoreUnusedCode)) {
        for (auto def : unreferencedDefs)
            root->addMember(InstanceSymbol::createInvalid(*this, *def));
    }

    root->topInstances = topList.copy(*this);
    root->compilationUnits = compilationUnits;
    finalizing = false;
    finalized = true;

    return *root;
}

const CompilationUnitSymbol* Compilation::getCompilationUnit(
    const CompilationUnitSyntax& syntax) const {

    for (auto unit : compilationUnits) {
        if (unit->getSyntax() == &syntax)
            return unit;
    }
    return nullptr;
}

Compilation::DefinitionLookupResult Compilation::tryGetDefinition(std::string_view lookupName,
                                                                  const Scope& scope) const {
    // Try to find a config block for this scope to help choose the right definition.
    const ResolvedConfig* resolvedConfig = nullptr;
    if (auto inst = scope.getContainingInstance(); inst && inst->parentInstance)
        resolvedConfig = inst->parentInstance->resolvedConfig;

    return lookupDefinition(lookupName, scope, resolvedConfig);
}

Compilation::DefinitionLookupResult Compilation::lookupDefinition(
    std::string_view lookupName, const Scope& scope, const ResolvedConfig* resolvedConfig) const {
    // Always search in the root scope to start. Most definitions are global.
    auto it = definitionMap.find({lookupName, root.get()});
    if (it == definitionMap.end()) {
        // If there's a config it might be able to provide an
        // override for this cell name.
        if (resolvedConfig)
            return resolveConfigRules(lookupName, scope, resolvedConfig, nullptr, {}).first;
        return {};
    }

    // If the second flag is set it means there are nested modules
    // with this name, so we need to do full scope resolution.
    if (it->second.second) {
        auto searchScope = &scope;
        do {
            auto scopeIt = definitionMap.find({lookupName, searchScope});
            if (scopeIt != definitionMap.end()) {
                it = scopeIt;
                break;
            }

            searchScope = searchScope->asSymbol().getParentScope();
        } while (searchScope && searchScope != root.get());
    }

    auto& defList = it->second.first;
    if (resolvedConfig)
        return resolveConfigRules(lookupName, scope, resolvedConfig, nullptr, defList).first;

    // If there is a global priority list try to use that.
    for (auto lib : defaultLiblist) {
        for (auto def : defList) {
            if (def->getSourceLibrary() == lib)
                return def;
        }
    }

    // Otherwise return the first definition in the list -- it's already
    // sorted in priority order.
    return defList.empty() ? DefinitionLookupResult{} : DefinitionLookupResult{defList.front()};
}

static Token getExternNameToken(const SyntaxNode& sn) {
    return sn.kind == SyntaxKind::ExternModuleDecl ? sn.as<ExternModuleDeclSyntax>().header->name
                                                   : sn.as<ExternUdpDeclSyntax>().name;
}

Compilation::DefinitionLookupResult Compilation::getDefinition(
    std::string_view name, const Scope& scope, SourceRange sourceRange, DiagCode code,
    std::span<syntax::AttributeInstanceSyntax* const> attributes) const {
    if (auto result = tryGetDefinition(name, scope); result.definition)
        return result;

    for (auto attrInst : attributes) {
        for (auto spec : attrInst->specs) {
            if (spec->name.valueText() == "maybe_unknown"sv)
                return {};
        }
    }

    errorMissingDef(name, scope, sourceRange, code);
    return {};
}

Compilation::DefinitionLookupResult Compilation::getDefinitionIgnoringConfig(
    std::string_view name, const Scope& scope, SourceRange sourceRange, DiagCode code) const {
    if (auto result = lookupDefinition(name, scope, nullptr); result.definition)
        return result;

    errorMissingDef(name, scope, sourceRange, code);
    return {};
}

Compilation::DefinitionLookupResult Compilation::getDefinition(std::string_view lookupName,
                                                               const Scope& scope,
                                                               const ConfigRule& configRule,
                                                               SourceRange sourceRange,
                                                               DiagCode code) const {
    std::pair<DefinitionLookupResult, bool> result;
    if (auto it = definitionMap.find({lookupName, root.get()}); it != definitionMap.end())
        result = resolveConfigRules(lookupName, scope, nullptr, &configRule, it->second.first);
    else
        result = resolveConfigRules(lookupName, scope, nullptr, &configRule, {});

    if (!result.first.definition && !result.second) {
        // No definition found and no error issued, so issue one ourselves.
        auto diag = errorMissingDef(lookupName, scope, sourceRange, code);
        if (diag)
            diag->addNote(diag::NoteConfigRule, configRule.syntax->sourceRange());
    }

    return result.first;
}

Compilation::DefinitionLookupResult Compilation::getDefinition(
    std::string_view name, const Scope& scope, SourceRange sourceRange,
    const BindDirectiveInfo& bindInfo) const {

    DefinitionLookupResult result;
    if (bindInfo.instantiationDefSyntax) {
        switch (bindInfo.instantiationDefSyntax->kind) {
            case SyntaxKind::ModuleDeclaration:
            case SyntaxKind::InterfaceDeclaration:
            case SyntaxKind::ProgramDeclaration: {
                auto& mds = bindInfo.instantiationDefSyntax->as<ModuleDeclarationSyntax>();
                result.definition = getDefinition(scope, mds);
                if (!result.definition)
                    errorMissingDef(name, scope, sourceRange, diag::UnknownModule);
                break;
            }
            case SyntaxKind::UdpDeclaration:
                scope.addDiag(diag::BindTargetPrimitive, sourceRange);
                break;
            default:
                SLANG_UNREACHABLE;
        }
    }
    else {
        errorMissingDef(name, scope, sourceRange, diag::UnknownModule);
    }

    if (auto it = configBySyntax.find(bindInfo.configBlockSyntax); it != configBySyntax.end())
        result.configRoot = it->second;

    if (auto it = configBySyntax.find(bindInfo.configRuleSyntax); it != configBySyntax.end()) {
        // This rule maps to a config block, so map further to the actual rule object.
        result.configRule = it->second->findRuleFromSyntax(*bindInfo.configRuleSyntax);
    }

    return result;
}

const DefinitionSymbol* Compilation::getDefinition(const Scope& scope,
                                                   const ModuleDeclarationSyntax& syntax) const {
    if (auto it = definitionFromSyntax.find(&syntax); it != definitionFromSyntax.end()) {
        auto& scopeMap = it->second;
        auto lookupScope = &scope;
        do {
            if (auto scopeIt = scopeMap.find(lookupScope); scopeIt != scopeMap.end())
                return scopeIt->second;

            lookupScope = lookupScope->asSymbol().getParentScope();
        } while (lookupScope);
    }
    return nullptr;
}

const DefinitionSymbol* Compilation::getDefinition(const ConfigBlockSymbol& config,
                                                   std::string_view cellName,
                                                   std::string_view libName,
                                                   SourceRange sourceRange) const {
    if (auto defIt = definitionMap.find(std::tuple{cellName, root.get()});
        defIt != definitionMap.end()) {

        const DefinitionSymbol* foundDef = nullptr;
        for (auto defSym : defIt->second.first) {
            if (defSym->kind != SymbolKind::Definition)
                continue;

            auto& def = defSym->as<DefinitionSymbol>();
            if (def.sourceLibrary.name == libName ||
                (libName.empty() && &def.sourceLibrary == config.getSourceLibrary())) {
                foundDef = &def;
                break;
            }
        }

        if (foundDef && (foundDef->definitionKind == DefinitionKind::Module ||
                         foundDef->definitionKind == DefinitionKind::Program)) {
            return foundDef;
        }
    }

    std::string errorName;
    if (!libName.empty())
        errorName = fmt::format("{}.{}", libName, cellName);
    else
        errorName = cellName;

    root->addDiag(diag::InvalidTopModule, sourceRange) << errorName;
    return nullptr;
}

static void checkExternModMatch(const Scope& scope, const ModuleHeaderSyntax& externNode,
                                const ModuleHeaderSyntax& prevNode, DiagCode code) {
    auto isEmptyPortList = [](const PortListSyntax* pls) {
        return !pls || (pls->kind == SyntaxKind::NonAnsiPortList &&
                        pls->as<NonAnsiPortListSyntax>().ports.empty());
    };

    const bool prevIsWildcard = prevNode.ports &&
                                prevNode.ports->kind == SyntaxKind::WildcardPortList;

    bool portsMatch;
    if (prevIsWildcard)
        portsMatch = true;
    else if (bool(externNode.ports) == bool(prevNode.ports))
        portsMatch = !externNode.ports || externNode.ports->isEquivalentTo(*prevNode.ports);
    else
        portsMatch = isEmptyPortList(externNode.ports) && isEmptyPortList(prevNode.ports);

    bool paramsMatch;
    if (prevIsWildcard)
        paramsMatch = true;
    else if (bool(externNode.parameters) != bool(prevNode.parameters))
        paramsMatch = false;
    else {
        paramsMatch = !externNode.parameters ||
                      externNode.parameters->isEquivalentTo(*prevNode.parameters);
    }

    if (!portsMatch || !paramsMatch ||
        externNode.moduleKeyword.kind != prevNode.moduleKeyword.kind) {
        auto& diag = scope.addDiag(code, externNode.sourceRange());
        diag << externNode.moduleKeyword.valueText() << externNode.name.valueText();
        diag.addNote(diag::NotePreviousDefinition, prevNode.sourceRange());
    }
}

static void checkExternUdpMatch(const Scope& scope, const UdpPortListSyntax& externNode,
                                const UdpPortListSyntax& prevNode, std::string_view name,
                                DiagCode code) {
    if (prevNode.kind != SyntaxKind::WildcardUdpPortList && !externNode.isEquivalentTo(prevNode)) {
        auto& diag = scope.addDiag(code, externNode.sourceRange());
        diag << "primitive"sv << name;
        diag.addNote(diag::NotePreviousDefinition, prevNode.sourceRange());
    }
}

void Compilation::createDefinition(const Scope& scope, LookupLocation location,
                                   const ModuleDeclarationSyntax& syntax) {
    SLANG_ASSERT(!isFrozen());

    // We can only be missing metadata if the definition is created programmatically
    // (i.e. not via the parser) so we just fill in the parent's default net type
    // so that it's not a null pointer.
    auto& metadata = syntaxMetadata[&syntax];
    if (!metadata.defaultNetType)
        metadata.defaultNetType = &scope.getDefaultNetType();

    auto def = definitionMemory
                   .emplace_back(std::make_unique<DefinitionSymbol>(
                       scope, location, syntax, *metadata.defaultNetType, metadata.unconnectedDrive,
                       metadata.cellDefine, metadata.timeScale, metadata.tree))
                   .get();

    insertDefinition(*def, scope);

    auto targetScope = scope.asSymbol().kind == SymbolKind::CompilationUnit ? root.get() : &scope;
    definitionFromSyntax[&syntax][targetScope] = def;

    const bool isRoot = targetScope == root.get();
    if (isRoot)
        checkElemTimeScale(def->timeScale, syntax.header->name.range());
}

void Compilation::insertDefinition(Symbol& symbol, const Scope& scope) {
    SLANG_ASSERT(!isFrozen());

    auto reportRedefinition = [&](SourceLocation oldLoc, DiagCode code) {
        if (!symbol.name.empty()) {
            auto& diag = scope.addDiag(code, symbol.location);
            diag << symbol.name;
            diag.addNote(diag::NotePreviousDefinition, oldLoc);
        }
    };

    // Record that the given scope contains this definition. If the scope is a compilation unit, add
    // it to the root scope instead so that lookups from other compilation units will find it.
    auto targetScope = scope.asSymbol().kind == SymbolKind::CompilationUnit ? root.get() : &scope;
    const bool isRoot = targetScope == root.get();
    auto key = std::tuple(symbol.name, targetScope);
    if (symbol.name.empty())
        return;

    if (auto it = definitionMap.find(key); it != definitionMap.end()) {
        // There is already a definition with this name in this scope.
        // If we're not at the root scope, it's a straightforward error.
        auto& defList = it->second.first;
        if (!isRoot) {
            SLANG_ASSERT(defList[0]);
            reportRedefinition(defList[0]->location, diag::DuplicateDefinition);
            return;
        }

        // Otherwise we have a duplicate at the root scope; figure out where
        // we should insert this definition. If they are in different libraries
        // then keep them sorted in priority order. If they're in the same library
        // then we want to error (or maybe warn).
        auto vecIt = std::ranges::lower_bound(defList, &symbol, [](auto a, auto b) {
            auto libA = a->getSourceLibrary();
            auto libB = b->getSourceLibrary();
            SLANG_ASSERT(libA && libB);
            return libA->priority < libB->priority;
        });

        if (vecIt != defList.end()) {
            bool warned = false;
            auto symLib = symbol.getSourceLibrary();
            for (auto v = vecIt; v != defList.end(); v++) {
                auto vSym = *v;
                auto vLib = vSym->getSourceLibrary();
                if (vLib == symLib) {
                    // Duplicate in the same library.
                    if (hasFlag(CompilationFlags::AllowLibModuleRedefinition)) {
                        // Silently keep the first definition and discard all subsequent ones,
                        // but only when the incoming duplicate comes from a library file.
                        if (symbol.kind == SymbolKind::Definition) {
                            auto st = symbol.as<DefinitionSymbol>().syntaxTree;
                            if (st && st->isLibraryUnit)
                                return;
                        }
                        else if (sourceManager) {
                            auto loc = symbol.location;
                            if (loc.valid() && sourceManager->getBufferKind(loc.buffer()) ==
                                                   SourceManager::BufferKind::LibraryFile) {
                                return;
                            }
                        }
                    }

                    // If they are both the same kind then we report a warning and
                    // take the first one, otherwise we give a hard error.
                    if (vSym->kind == symbol.kind) {
                        if (!warned) {
                            // We keep going after this because there might also
                            // be a mismatching primitive / definition worth erroring about
                            // and the DuplicateDefinition warning can be suppressed.
                            reportRedefinition(vSym->location, diag::DuplicateDefinition);
                            warned = true;
                        }
                    }
                    else {
                        reportRedefinition(vSym->location, diag::Redefinition);
                        return;
                    }
                }
                else if (vLib->priority != symLib->priority) {
                    // We know for sure there are no more duplicates because the
                    // library and/or the priority has changed.
                    break;
                }
            }
        }

        defList.insert(vecIt, &symbol);
    }
    else {
        definitionMap.emplace(key, std::pair{std::vector{&symbol}, !isRoot});
    }

    if (isRoot) {
        if (auto externDef = getExternDefinition(symbol.name, scope)) {
            auto syntax = symbol.getSyntax();
            SLANG_ASSERT(syntax);

            if (externDef->kind == SyntaxKind::ExternModuleDecl &&
                symbol.kind == SymbolKind::Definition) {
                checkExternModMatch(scope, *externDef->as<ExternModuleDeclSyntax>().header,
                                    *syntax->as<ModuleDeclarationSyntax>().header,
                                    diag::ExternDeclMismatchImpl);
            }
            else if (externDef->kind == SyntaxKind::ExternUdpDecl &&
                     symbol.kind == SymbolKind::Primitive) {
                checkExternUdpMatch(scope, *externDef->as<ExternUdpDeclSyntax>().portList,
                                    *syntax->as<UdpDeclarationSyntax>().portList, symbol.name,
                                    diag::ExternDeclMismatchImpl);
            }
            else {
                reportRedefinition(getExternNameToken(*externDef).location(), diag::Redefinition);
            }
        }
    }
    else {
        // Record the fact that we have nested modules with this name.
        definitionMap[std::tuple(symbol.name, root.get())].second = true;
    }
}

const PackageSymbol* Compilation::getPackage(std::string_view lookupName) const {
    auto it = packageMap.find(lookupName);
    if (it == packageMap.end() || it->second.empty())
        return nullptr;
    return it->second.front();
}

const PackageSymbol* Compilation::getPackage(std::string_view lookupName,
                                             const Scope& lookupScope) const {
    auto it = packageMap.find(lookupName);
    if (it == packageMap.end() || it->second.empty())
        return nullptr;

    // Prefer a package in the same library as the scope doing the lookup.
    auto& pkgs = it->second;
    if (pkgs.size() > 1) {
        if (auto lib = lookupScope.asSymbol().getSourceLibrary()) {
            for (auto pkg : pkgs) {
                if (pkg->getSourceLibrary() == lib)
                    return pkg;
            }
        }
    }
    return pkgs.front();
}

const PackageSymbol& Compilation::createPackage(const Scope& scope,
                                                const ModuleDeclarationSyntax& syntax) {
    SLANG_ASSERT(!isFrozen());

    auto& metadata = syntaxMetadata[&syntax];
    if (!metadata.defaultNetType)
        metadata.defaultNetType = &scope.getDefaultNetType();

    auto& package = PackageSymbol::fromSyntax(scope, syntax, *metadata.defaultNetType,
                                              metadata.timeScale);

    // Each library has its own package namespace, so look for an existing package
    // with this name in the same library (taken from the scope, since the package
    // hasn't been added to it yet). The built-in std package conflicts with a
    // package of the same name in any library.
    auto& pkgs = packageMap[package.name];
    auto lib = scope.asSymbol().getSourceLibrary();
    auto existing = std::ranges::find_if(pkgs, [&](const PackageSymbol* pkg) {
        return pkg == stdPkg || pkg->getSourceLibrary() == lib;
    });

    if (existing == pkgs.end()) {
        auto priority = [](const SourceLibrary* pkgLib) {
            return pkgLib ? pkgLib->priority : INT_MIN;
        };
        auto it = std::ranges::upper_bound(pkgs, priority(lib), {}, [&](const PackageSymbol* pkg) {
            return priority(pkg->getSourceLibrary());
        });
        pkgs.insert(it, &package);
    }
    else if (!package.name.empty() && scope.asSymbol().kind == SymbolKind::CompilationUnit) {
        auto& diag = scope.addDiag(diag::DuplicateDefinition, package.location);
        diag << package.name;
        diag.addNote(diag::NotePreviousDefinition, (*existing)->location);

        // The last definition encountered wins [33.3.1.1].
        if (*existing != stdPkg)
            *existing = &package;
    }

    checkElemTimeScale(package.timeScale, syntax.header->name.range());

    return package;
}

const ConfigBlockSymbol& Compilation::createConfigBlock(const Scope& scope,
                                                        const ConfigDeclarationSyntax& syntax) {
    SLANG_ASSERT(!isFrozen());

    auto& config = ConfigBlockSymbol::fromSyntax(scope, syntax);

    // Register lookups by syntax node. Note that we register rule entries here
    // by looking directly at the syntax so that we don't trigger resolution
    // of the config block early, which could cause spurious errors.
    configBySyntax[config.getSyntax()] = &config;
    for (auto ruleSyntax : syntax.rules)
        configBySyntax[ruleSyntax] = &config;

    if (!config.name.empty()) {
        auto it = configBlocks.find(config.name);
        if (it == configBlocks.end()) {
            configBlocks.emplace(config.name, std::vector<const ConfigBlockSymbol*>{&config});
        }
        else {
            auto configLib = scope.asSymbol().getSourceLibrary();
            auto findIt = std::ranges::find_if(it->second, [&](const ConfigBlockSymbol* elem) {
                return elem->getSourceLibrary() == configLib;
            });

            if (findIt != it->second.end()) {
                auto& diag = scope.addDiag(diag::Redefinition, config.location);
                diag << config.name;
                diag.addNote(diag::NotePreviousDefinition, (*findIt)->location);

                // The last definition encountered wins [33.3.1.1].
                *findIt = &config;
            }
            else {
                it->second.emplace_back(&config);
            }
        }
    }

    return config;
}

const PrimitiveSymbol& Compilation::createPrimitive(Scope& scope,
                                                    const UdpDeclarationSyntax& syntax) {
    SLANG_ASSERT(!isFrozen());

    auto& prim = PrimitiveSymbol::fromSyntax(scope, syntax);
    scope.addMember(prim);
    insertDefinition(prim, scope);
    return prim;
}

const PrimitiveSymbol* Compilation::getGateType(std::string_view lookupName) const {
    if (auto it = gateMap.find(lookupName); it != gateMap.end())
        return it->second;
    return nullptr;
}

void Compilation::addGateType(const PrimitiveSymbol& prim) {
    SLANG_ASSERT(!isFrozen());
    SLANG_ASSERT(!prim.name.empty());
    gateMap.emplace(prim.name, &prim);
}

void Compilation::addSystemSubroutine(const std::shared_ptr<SystemSubroutine>& subroutine) {
    SLANG_ASSERT(!isFrozen());
    SLANG_ASSERT(!subroutine->name.empty());
    SLANG_ASSERT(subroutine->knownNameId == KnownSystemName::Unknown);
    subroutineNameMap.emplace(subroutine->name, subroutine);
}

void Compilation::addSystemMethod(SymbolKind typeKind,
                                  const std::shared_ptr<SystemSubroutine>& method) {
    SLANG_ASSERT(!isFrozen());
    SLANG_ASSERT(!method->name.empty());
    SLANG_ASSERT(method->knownNameId == KnownSystemName::Unknown);
    methodMap.emplace(std::make_tuple(std::string_view(method->name), typeKind), method);
}

const SystemSubroutine* Compilation::getSystemSubroutine(std::string_view name) const {
    auto it = subroutineNameMap.find(name);
    if (it == subroutineNameMap.end())
        return nullptr;
    return it->second.get();
}

const SystemSubroutine* Compilation::getSystemSubroutine(
    parsing::KnownSystemName knownNameId) const {

    return systemSubroutines[(size_t)knownNameId].get();
}

const SystemSubroutine* Compilation::getSystemMethod(SymbolKind typeKind,
                                                     std::string_view name) const {
    auto it = methodMap.find(std::make_tuple(name, typeKind));
    if (it == methodMap.end())
        return nullptr;
    return it->second.get();
}

void Compilation::setAttributes(const Symbol& symbol,
                                std::span<const AttributeSymbol* const> attributes) {
    attributeMap[&symbol] = attributes;
}

void Compilation::setAttributes(const Statement& stmt,
                                std::span<const AttributeSymbol* const> attributes) {
    attributeMap[&stmt] = attributes;
}

void Compilation::setAttributes(const Expression& expr,
                                std::span<const AttributeSymbol* const> attributes) {
    attributeMap[&expr] = attributes;
}

void Compilation::setAttributes(const PortConnection& conn,
                                std::span<const AttributeSymbol* const> attributes) {
    attributeMap[&conn] = attributes;
}

std::span<const AttributeSymbol* const> Compilation::getAttributes(const Symbol& symbol) const {
    return getAttributes(static_cast<const void*>(&symbol));
}

std::span<const AttributeSymbol* const> Compilation::getAttributes(const Statement& stmt) const {
    return getAttributes(static_cast<const void*>(&stmt));
}

std::span<const AttributeSymbol* const> Compilation::getAttributes(const Expression& expr) const {
    return getAttributes(static_cast<const void*>(&expr));
}

std::span<const AttributeSymbol* const> Compilation::getAttributes(
    const PortConnection& conn) const {
    return getAttributes(static_cast<const void*>(&conn));
}

std::span<const AttributeSymbol* const> Compilation::getAttributes(const void* ptr) const {
    auto it = attributeMap.find(ptr);
    if (it == attributeMap.end())
        return {};

    return it->second;
}

void Compilation::noteEnumDeclaration(const EnumDeclaration& declaration) {
#if SLANG_ASSERT_ENABLED
    // Each enum should be declared by exactly one of the scopes that can see it; otherwise
    // something walked into syntax that another scope (or a binding) is responsible for.
    for (auto scope = declaration.scope.asSymbol().getParentScope(); scope;
         scope = scope->asSymbol().getParentScope()) {
        SLANG_ASSERT(!getEnumDeclaration(declaration.syntax, *scope));
    }
#endif

    enumDeclarations.emplace(std::tuple{&declaration.syntax, &declaration.scope}, &declaration);
}

const EnumDeclaration* Compilation::getEnumDeclaration(const SyntaxNode& syntax,
                                                       const Scope& scope) const {
    auto it = enumDeclarations.find(std::tuple{&syntax, &scope});
    return it == enumDeclarations.end() ? nullptr : it->second;
}

void Compilation::noteBindDirective(const BindDirectiveSyntax& syntax, const Scope& scope) {
    SLANG_ASSERT(!isFrozen());

    if (!scope.isUninstantiated()) {
        bindDirectives.emplace_back(&syntax, &scope);
        noteCannotCache(scope);
    }
}

void Compilation::noteInstanceWithDefBind(const Symbol& instance) {
    SLANG_ASSERT(!isFrozen());

    auto& def = instance.as<InstanceBodySymbol>().getDefinition();
    instancesWithDefBinds[&def].push_back(&instance);
}

void Compilation::noteDPIExportDirective(const DPIExportSyntax& syntax, const Scope& scope) {
    SLANG_ASSERT(!isFrozen());

    dpiExportDirectives.emplace_back(&syntax, &scope);
}

void Compilation::addOutOfBlockDecl(const Scope& scope, const ScopedNameSyntax& name,
                                    const SyntaxNode& syntax, SymbolIndex index) {
    SLANG_ASSERT(!isFrozen());

    std::string_view className = name.left->getLastToken().valueText();
    std::string_view declName = name.right->getLastToken().valueText();
    auto [it, inserted] = outOfBlockDecls.emplace(std::make_tuple(className, declName, &scope),
                                                  std::make_tuple(&syntax, &name, index, false));

    if (!inserted && !className.empty() && !declName.empty()) {
        std::string combined = fmt::format("{}::{}", className, declName);
        auto range = std::get<1>(it->second)->sourceRange();

        auto& diag = scope.addDiag(diag::Redefinition, name.sourceRange());
        diag << combined;
        diag.addNote(diag::NotePreviousDefinition, range);
    }
}

std::tuple<const SyntaxNode*, SymbolIndex, bool*> Compilation::findOutOfBlockDecl(
    const Scope& scope, std::string_view className, std::string_view declName) const {

    auto it = outOfBlockDecls.find({className, declName, &scope});
    if (it != outOfBlockDecls.end()) {
        auto& [syntax, name, index, used] = it->second;
        return {syntax, index, &used};
    }

    return {nullptr, SymbolIndex(), nullptr};
}

void Compilation::addExternInterfaceMethod(const SubroutineSymbol& method) {
    SLANG_ASSERT(!isFrozen());
    externInterfaceMethods.push_back(&method);
}

void Compilation::noteDefaultClocking(const Scope& scope, const Symbol& clocking,
                                      SourceRange range) {
    SLANG_ASSERT(!isFrozen());

    if (scope.isUninstantiated())
        return;

    // The LRM is not clear about this, but this Accellera issue states
    // that default clocking declarations inside child scopes actually
    // belong to the parent instance body. Only VCS implements this correctly,
    // other tools treat it the way you'd naturally expect.
    // https://accellera.mantishub.io/view.php?id=3515

    auto inst = scope.getContainingInstanceOrChecker();
    if (inst) {
        auto [it, inserted] = defaultClockingMap.emplace(inst, &clocking);
        if (!inserted) {
            auto& diag = scope.addDiag(diag::MultipleDefaultClocking, range);
            diag.addNote(diag::NotePreviousDefinition, it->second->location);
        }
    }
}

void Compilation::noteDefaultClocking(const ASTContext& context,
                                      const DefaultClockingReferenceSyntax& syntax) {
    SLANG_ASSERT(!isFrozen());

    auto name = syntax.name.valueText();
    auto range = syntax.name.range();
    auto sym = Lookup::unqualifiedAt(*context.scope, name, context.getLocation(), range);
    if (!sym)
        return;

    if (sym->kind != SymbolKind::ClockingBlock) {
        auto& diag = context.addDiag(diag::NotAClockingBlock, range);
        diag << name;
        diag.addNote(diag::NoteDeclarationHere, sym->location);
        return;
    }

    noteDefaultClocking(*context.scope, *sym, range);
}

const Symbol* Compilation::getDefaultClocking(const Scope& scope) const {
    auto lookupSym = scope.getContainingInstanceOrChecker();
    if (auto it = defaultClockingMap.find(lookupSym); it != defaultClockingMap.end())
        return it->second;

    // If we're in a checker we can inherit from the containing instance.
    if (lookupSym && lookupSym->kind == SymbolKind::CheckerInstanceBody) {
        if (auto parent = lookupSym->getParentScope())
            return getDefaultClocking(*parent);
    }

    // Nested module and interface declarations inherit from the
    // scope in which they are declared [14.12].
    if (lookupSym && lookupSym->kind == SymbolKind::InstanceBody) {
        auto parent = lookupSym->as<InstanceBodySymbol>().getDefinition().getParentScope();
        if (parent && parent->asSymbol().kind != SymbolKind::CompilationUnit &&
            parent->asSymbol().kind != SymbolKind::Root) {
            return getDefaultClocking(*parent);
        }
    }

    return nullptr;
}

void Compilation::noteGlobalClocking(const Scope& scope, const Symbol& clocking,
                                     SourceRange range) {
    SLANG_ASSERT(!isFrozen());

    auto [it, inserted] = globalClockingMap.emplace(&scope, &clocking);
    if (!inserted) {
        auto& diag = scope.addDiag(diag::MultipleGlobalClocking, range);
        diag.addNote(diag::NotePreviousDefinition, it->second->location);
    }
}

const Symbol* Compilation::getGlobalClockingAndNoteUse(const Scope& scope) {
    SLANG_ASSERT(!isFrozen());

    size_t upwardCount = 0;
    auto curr = &scope;
    do {
        if (auto it = globalClockingMap.find(curr); it != globalClockingMap.end()) {
            auto found = it->second;
            if (upwardCount > 0) {
                auto ref = emplace<HierarchicalReference>();
                ref->target = found;
                ref->upwardCount = upwardCount;
                noteUpwardReference(scope, *ref);
            }

            return found;
        }

        curr = curr->asSymbol().getHierarchicalParent();
        upwardCount++;
    } while (curr);

    return nullptr;
}

void Compilation::noteDefaultDisable(const Scope& scope, const Expression& expr) {
    SLANG_ASSERT(!isFrozen());

    auto [it, inserted] = defaultDisableMap.emplace(&scope, &expr);
    if (!inserted) {
        auto& diag = scope.addDiag(diag::MultipleDefaultDisable, expr.sourceRange);
        diag.addNote(diag::NotePreviousDefinition, it->second->sourceRange);
    }
}

void Compilation::noteNameConflict(const Symbol& symbol) {
    SLANG_ASSERT(!isFrozen());
    nameConflicts.push_back(&symbol);
}

void Compilation::noteNetAlias(const Scope& scope, const Symbol& firstSym, AliasBitRange firstRange,
                               const Expression& firstExpr, const Symbol& secondSym,
                               AliasBitRange secondRange, const Expression& secondExpr) {
    SLANG_ASSERT(!isFrozen());
    SLANG_ASSERT(firstRange.second - firstRange.first == secondRange.second - secondRange.first);

    auto overlaps = [](AliasBitRange a, AliasBitRange b) {
        return a.first <= b.second && b.first <= a.second;
    };

    const Symbol* a = &firstSym;
    const Symbol* b = &secondSym;
    const Expression* firstExprPtr = &firstExpr;
    const Expression* secondExprPtr = &secondExpr;
    if (b->isDeclaredBefore(*a).value_or(false)) {
        std::swap(a, b);
        std::swap(firstRange, secondRange);
        std::swap(firstExprPtr, secondExprPtr);
    }

    bool errored = false;
    auto& imap = netAliases[a];
    const auto end = imap.end();
    for (auto it = imap.find(firstRange); it != end; ++it) {
        auto curr = *it;
        if (curr->sym == b && overlaps(curr->range, secondRange)) {
            errored = true;
            if (curr->sym == a) {
                scope.addDiag(diag::NetAliasSelf, firstExprPtr->sourceRange)
                    << secondExprPtr->sourceRange;
            }
            else {
                auto& diag = scope.addDiag(diag::MultipleNetAlias, firstExprPtr->sourceRange);
                diag.addNote(diag::NoteAliasedTo, secondExprPtr->sourceRange);
                diag.addNote(diag::NoteAliasDeclaration, curr->firstExpr->sourceRange);
                diag.addNote(diag::NoteAliasedTo, curr->secondExpr->sourceRange);
            }
            break;
        }
    }

    auto newAlias = emplace<NetAlias>(b, secondRange, firstExprPtr, secondExprPtr);
    imap.insert(firstRange, newAlias, netAliasAllocator);

    if (!errored && a == b && overlaps(firstRange, secondRange)) {
        scope.addDiag(diag::NetAliasSelf, firstExprPtr->sourceRange) << secondExprPtr->sourceRange;
    }
}

void Compilation::noteUpwardReference(const Scope& initialScope, const HierarchicalReference& ref) {
    SLANG_ASSERT(!isFrozen());
    SLANG_ASSERT(ref.isUpward());

    size_t count = ref.upwardCount;
    if (count == 0) {
        // If the name targets the root scope the count doesn't mean
        // anything, we should walk all the way up.
        count = SIZE_MAX;
    }

    auto currScope = &initialScope;
    for (size_t i = 0; i < count; i++) {
        auto& sym = currScope->asSymbol();
        if (sym.kind == SymbolKind::Root)
            break;

        if (sym.kind == SymbolKind::InstanceBody) {
            auto& entry = getOrAddSideEffects(sym);
            entry.upwardNames.push_back(&ref);
        }

        currScope = sym.getHierarchicalParent();
        SLANG_ASSERT(currScope);
    }
}

bool Compilation::hasUpwardReferences(const InstanceBodySymbol& body) const {
    auto it = instanceSideEffectMap.find(&body);
    return it != instanceSideEffectMap.end() && !it->second->upwardNames.empty();
}

void Compilation::noteHierarchicalAssignment(const HierarchicalReference& ref) {
    SLANG_ASSERT(!isFrozen());
    hierarchicalAssignments.push_back(&ref);
}

const InstanceSymbol& Compilation::getOrAddVirtualIface(const InstanceSymbol& symbol) {
    bool valid = true;
    SmallSet<const InstanceSymbol*, 2> visited;
    InstanceCacheKey key(symbol, valid, visited);

    auto [it, inserted] = virtualIfaceCache.try_emplace(std::move(key), &symbol);
    if (inserted)
        virtualIfaceInstances.push_back(it->second);

    return *it->second;
}

void Compilation::noteDefaultIface(const InstanceSymbol& iface, const InstanceSymbol& owner) {
    SLANG_ASSERT(!isFrozen());
    defaultIfaceOwners.emplace(&iface, &owner);
}

const InstanceSymbol* Compilation::getDefaultIfaceOwner(const InstanceSymbol& iface) const {
    auto it = defaultIfaceOwners.find(&iface);
    return it == defaultIfaceOwners.end() ? nullptr : it->second;
}

void Compilation::noteNestedConfigRule(const Scope& scope, const ConfigRule& rule) {
    // Walk up until we find an instance that already knows about a rule beneath it,
    // since everything above that one will know too.
    for (auto body = scope.getContainingInstance(); body;) {
        if (!nestedConfigRules.emplace(body, &rule).second)
            break;

        auto parentScope = body->parentInstance ? body->parentInstance->getParentScope() : nullptr;
        body = parentScope ? parentScope->getContainingInstance() : nullptr;
    }
}

void Compilation::noteConfiguredVirtualIfaceAssignment(const InstanceBodySymbol& iface,
                                                       const Scope& scope, SourceRange range) {
    SLANG_ASSERT(!isFrozen());
    configuredVirtualIfaceAssignments.push_back({&iface, &scope, range});
}

const Expression* Compilation::getDefaultDisable(const Scope& scope) const {
    auto curr = &scope;
    while (true) {
        if (auto it = defaultDisableMap.find(curr); it != defaultDisableMap.end())
            return it->second;

        curr = curr->asSymbol().getParentScope();
        if (!curr || curr->asSymbol().kind == SymbolKind::CompilationUnit)
            return nullptr;
    }
}

void Compilation::noteExternDefinition(const Scope& scope, const SyntaxNode& syntax) {
    SLANG_ASSERT(!isFrozen());

    auto nameToken = getExternNameToken(syntax);
    auto name = nameToken.valueText();
    if (name.empty())
        return;

    auto targetScope = scope.asSymbol().kind == SymbolKind::CompilationUnit ? root.get() : &scope;
    auto [it, inserted] = externDefMap.emplace(std::tuple(name, targetScope), &syntax);
    if (!inserted) {
        if (syntax.kind != it->second->kind) {
            auto& diag = scope.addDiag(diag::Redefinition, nameToken.location());
            diag << name;
            diag.addNote(diag::NotePreviousDefinition, getExternNameToken(*it->second).location());
        }
        else if (syntax.kind == SyntaxKind::ExternModuleDecl) {
            checkExternModMatch(scope, *syntax.as<ExternModuleDeclSyntax>().header,
                                *it->second->as<ExternModuleDeclSyntax>().header,
                                diag::ExternDeclMismatchPrev);
        }
        else {
            checkExternUdpMatch(scope, *syntax.as<ExternUdpDeclSyntax>().portList,
                                *it->second->as<ExternUdpDeclSyntax>().portList, name,
                                diag::ExternDeclMismatchPrev);
        }
    }
}

const SyntaxNode* Compilation::getExternDefinition(std::string_view name,
                                                   const Scope& scope) const {
    if (!externDefMap.empty()) {
        const Scope* searchScope = &scope;
        do {
            auto it = externDefMap.find(std::make_tuple(name, searchScope));
            if (it != externDefMap.end())
                return it->second;

            searchScope = searchScope->asSymbol().getParentScope();
        } while (searchScope);
    }

    return nullptr;
}

void Compilation::noteReference(const SyntaxNode& node, bool isLValue) {
    SLANG_ASSERT(!isFrozen());
    auto [it, inserted] = referenceStatusMap.emplace(&node, std::pair{!isLValue, isLValue});
    if (!inserted) {
        it->second.first |= !isLValue;
        it->second.second |= isLValue;
    }
}

void Compilation::noteReference(const Symbol& symbol, bool isLValue) {
    SLANG_ASSERT(!isFrozen());
    if (auto syntax = symbol.getSyntax())
        noteReference(*syntax, isLValue);
}

std::pair<bool, bool> Compilation::isReferenced(const SyntaxNode& node) const {
    auto it = referenceStatusMap.find(&node);
    if (it == referenceStatusMap.end())
        return {false, false};

    return it->second;
}

const NameSyntax& Compilation::parseName(std::string_view name) {
    Diagnostics localDiags;
    auto& result = tryParseName(name, localDiags);

    if (!localDiags.empty()) {
        localDiags.sort(*sourceManager);
        SLANG_THROW(std::runtime_error(DiagnosticEngine::reportAll(*sourceManager, localDiags)));
    }

    return result;
}

const NameSyntax& Compilation::tryParseName(std::string_view name, Diagnostics& localDiags) {
    SLANG_ASSERT(sourceManager);
    Preprocessor preprocessor(*sourceManager, *this, localDiags);
    preprocessor.pushSource(name);

    Parser parser(preprocessor);
    return parser.parseName();
}

CompilationUnitSymbol& Compilation::createScriptScope() {
    SLANG_ASSERT(!isFrozen());

    auto unit = emplace<CompilationUnitSymbol>(*this, getDefaultLibrary());
    root->addMember(*unit);
    return *unit;
}

void Compilation::elaborate() {
    SLANG_ASSERT(!isFrozen());

    // Make sure our root is created. It's possible that this results in a fatal
    // error if defparam resolution sees an infinitely recursive hierarchy,
    // in which case we should get out early.
    auto& rootSym = getRoot();
    if (sawFatalError)
        return;

    // Touch every symbol, scope, statement, and expression tree so that
    // we can be sure we have all the diagnostics.
    uint32_t errorLimit = options.errorLimit == 0 ? UINT32_MAX : options.errorLimit;
    DiagnosticVisitor elabVisitor(*this, numErrors, errorLimit);
    rootSym.visit(elabVisitor);

    if (!elabVisitor.finishedEarly())
        elabVisitor.finalize();

    if (elabVisitor.finishedEarly()) {
        sawFatalError = true;
        return;
    }

    // Note for the following checks here: anything that depends on a list
    // stored in the compilation object should think carefully about taking
    // a copy of that list first before iterating over it, because your check
    // might trigger additional action that ends up adding to that list,
    // causing undefined behavior.

    // Check all DPI methods for correctness.
    if (!dpiExportDirectives.empty() || !elabVisitor.dpiImports.empty())
        checkDPIMethods(elabVisitor.dpiImports);

    // Check extern interface methods for correctness.
    if (!externInterfaceMethods.empty()) {
        auto methods = externInterfaceMethods;
        for (auto method : methods)
            method->connectExternInterfacePrototype();
    }

    if (!elabVisitor.externIfaceProtos.empty())
        checkExternIfaceMethods(elabVisitor.externIfaceProtos);

    if (!elabVisitor.modportsWithExports.empty())
        checkModportExports(elabVisitor.modportsWithExports);

    // Double check any bind directives for correctness. These were already
    // resolved prior to full elaboration but their diagnostics were not
    // issued so we need to check again.
    for (auto [directive, scope] : bindDirectives) {
        ResolvedBind resolvedBind;
        resolveBindTargets(*directive, *scope, resolvedBind);
        checkBindTargetParams(*directive, *scope, resolvedBind);
    }

    // Report any lingering name conflicts.
    if (!nameConflicts.empty()) {
        auto conflicts = nameConflicts;
        for (auto symbol : conflicts) {
            auto scope = symbol->getParentScope();
            SLANG_ASSERT(scope);
            scope->handleNameConflict(*symbol);
        }
    }

    // Report on unused out-of-block definitions. These are always a real error.
    if (!outOfBlockDecls.empty()) {
        auto decls = outOfBlockDecls;
        for (auto& [key, val] : decls) {
            auto& [syntax, name, index, used] = val;
            if (!used) {
                auto& [className, declName, scope] = key;
                auto classRange = name->left->sourceRange();
                auto sym = Lookup::unqualifiedAt(*scope, className,
                                                 LookupLocation(scope, uint32_t(index)),
                                                 classRange);

                if (sym && !declName.empty() && !className.empty()) {
                    // If we're ignoring unused code, generic classes that were never
                    // specialized were never elaborated, so we can't know whether
                    // the definition matches a declaration.
                    if (sym->kind == SymbolKind::GenericClassDef &&
                        hasFlag(CompilationFlags::IgnoreUnusedCode) &&
                        sym->as<GenericClassDefSymbol>().numSpecializations() == 0) {
                        continue;
                    }

                    if (sym->kind == SymbolKind::ClassType ||
                        sym->kind == SymbolKind::GenericClassDef) {
                        auto& diag = scope->addDiag(diag::NoDeclInClass, name->sourceRange());
                        diag << declName << className;
                    }
                    else {
                        auto& diag = scope->addDiag(diag::NotAClass, classRange);
                        diag << className;
                    }
                }
            }
        }
    }

    // Report on unused config rules.
    if (!configBlocks.empty()) {
        for (auto& [name, confList] : configBlocks) {
            for (auto config : confList) {
                if (config->isUsed)
                    config->checkUnusedRules();
            }
        }
    }

    if (!hasFlag(CompilationFlags::AllowTopLevelIfacePorts)) {
        // Top level instances cannot have interface or ref ports.
        for (auto inst : getRoot().topInstances) {
            for (auto port : inst->body.getPortList()) {
                if (port->kind == SymbolKind::InterfacePort) {
                    // Interface ports without a name only occur after
                    // a parse error, which has already been reported.
                    if (port->name.empty())
                        continue;

                    inst->body.addDiag(diag::TopModuleIfacePort, port->location)
                        << inst->name << port->name;
                    break;
                }
                else {
                    ArgumentDirection dir;
                    if (port->kind == SymbolKind::MultiPort)
                        dir = port->as<MultiPortSymbol>().direction;
                    else
                        dir = port->as<PortSymbol>().direction;

                    if (dir == ArgumentDirection::Ref) {
                        if (port->name.empty()) {
                            inst->body.addDiag(diag::TopModuleUnnamedRefPort, port->location)
                                << inst->name;
                        }
                        else {
                            inst->body.addDiag(diag::TopModuleRefPort, port->location)
                                << inst->name << port->name;
                        }
                    }
                }
            }
        }
    }

    // Remove definitions from the "unused" set if they were referenced
    // in an interface port somewhere.
    std::vector<const DefinitionSymbol*> newUnreferencedDefs;
    newUnreferencedDefs.reserve(unreferencedDefs.size());
    for (auto def : unreferencedDefs) {
        if (elabVisitor.usedIfacePorts.find(def) == elabVisitor.usedIfacePorts.end())
            newUnreferencedDefs.push_back(def);
    }
    unreferencedDefs = std::move(newUnreferencedDefs);
}

size_t Compilation::getTotalBytesAllocated() const {
    return BumpAllocator::getTotalBytesAllocated() + symbolMapAllocator.getTotalBytesAllocated() +
           pointerMapAllocator.getTotalBytesAllocated() +
           constantAllocator.getTotalBytesAllocated() +
           genericClassAllocator.getTotalBytesAllocated() +
           assertionDetailsAllocator.getTotalBytesAllocated() +
           configBlockAllocator.getTotalBytesAllocated() +
           wildcardImportAllocator.getTotalBytesAllocated();
}

const Diagnostics& Compilation::getParseDiagnostics() {
    if (cachedParseDiagnostics)
        return *cachedParseDiagnostics;

    SLANG_ASSERT(!isFrozen());

    cachedParseDiagnostics.emplace();
    for (auto& tree : syntaxTrees)
        cachedParseDiagnostics->append_range(tree->diagnostics());

    if (sourceManager)
        cachedParseDiagnostics->sort(*sourceManager);
    return *cachedParseDiagnostics;
}

const Diagnostics& Compilation::getSemanticDiagnostics() {
    if (cachedSemanticDiagnostics)
        return *cachedSemanticDiagnostics;

    // Elaborate the design.
    elaborate();

    cachedSemanticDiagnostics.emplace(diagMap.coalesce(sourceManager));
    return *cachedSemanticDiagnostics;
}

Compilation::DiagnosticCapture::DiagnosticCapture(Compilation& compilation) :
    compilation(compilation), prevCapture(compilation.activeCapture) {
    compilation.activeCapture = &diagMap;
}

Compilation::DiagnosticCapture::~DiagnosticCapture() {
    if (active)
        compilation.activeCapture = prevCapture;
}

Diagnostics Compilation::DiagnosticCapture::finish() {
    SLANG_ASSERT(active);
    active = false;
    compilation.activeCapture = prevCapture;
    return diagMap.coalesce(compilation.sourceManager);
}

const Diagnostics& Compilation::getAllDiagnostics() {
    if (cachedAllDiagnostics)
        return *cachedAllDiagnostics;

    SLANG_ASSERT(!isFrozen());

    cachedAllDiagnostics.emplace();
    cachedAllDiagnostics->append_range(getParseDiagnostics());
    cachedAllDiagnostics->append_range(getSemanticDiagnostics());

    if (sourceManager)
        cachedAllDiagnostics->sort(*sourceManager);
    return *cachedAllDiagnostics;
}

void Compilation::addDiagnostics(const Diagnostics& diagnostics) {
    SLANG_ASSERT(!isFrozen());
    for (auto& diag : diagnostics)
        addDiag(diag);
}

static const flat_hash_set<DiagCode> BadLookupDiags = {
    diag::ScopeIndexOutOfRange,
    diag::InvalidScopeIndexExpression,
    diag::CouldNotResolveHierarchicalPath,
    diag::DotIntoInstArray,
};

std::optional<Compilation::ConstantCallResult> Compilation::findConstantCall(
    const ConstantCallKey& key) const {
    auto& cache = *constantCallCache;
    if (auto it = cache.map.find(key); it != cache.map.end())
        return it->second;
    return std::nullopt;
}

void Compilation::addConstantCall(const ConstantCallKey& key, const ConstantCallResult& result) {
    auto& cache = *constantCallCache;
    if (cache.map.size() < ConstantCallCache::MaxEntries)
        cache.map.try_emplace(ConstantCallCache::StoredKey(key), result);
}

ConstFunctionInfo& Compilation::getConstantFunctionInfo(const SubroutineSymbol& subroutine) {
    SLANG_ASSERT(!isFrozen());
    auto [it, inserted] = constantFunctionInfos.try_emplace(&subroutine, nullptr);
    if (inserted)
        it->second = emplace<ConstFunctionInfo>();
    return *it->second;
}

static bool shouldReportUninstantiatedDiag(const DiagCode& code) {
    switch (code.getSubsystem()) {
        case DiagSubsystem::Declarations:
            return true;
        case DiagSubsystem::Lookup:
            return !BadLookupDiags.contains(code);
        default:
            return false;
    }
}

Diagnostic& Compilation::addDiag(Diagnostic diag) {
    SLANG_ASSERT(!isFrozen());

    auto suppressDiag = [&]() -> Diagnostic& {
        tempDiag = std::move(diag);
        return tempDiag;
    };

    if (diagsDisabled)
        return suppressDiag();

    // If we're ignoring unused code, uninstantiated class specializations (such as
    // the invalid one created to force lookups in generic classes when a wildcard
    // import lookup forces elaboration) are never otherwise elaborated, so treat
    // them as uninstantiated here too.
    const bool ignoreUnused = hasFlag(CompilationFlags::IgnoreUnusedCode);
    auto isInstantiated = [ignoreUnused](const Symbol* symbol) {
        while (symbol) {
            if (symbol->kind == SymbolKind::GenerateBlock)
                return !symbol->as<GenerateBlockSymbol>().isUninstantiated;

            if (ignoreUnused && symbol->kind == SymbolKind::ClassType &&
                symbol->as<ClassType>().isUninstantiated) {
                return false;
            }

            auto scope = symbol->getParentScope();
            symbol = scope ? &scope->asSymbol() : nullptr;
        }
        return true;
    };

    // Filter out diagnostics that came from inside an uninstantiated generate block.
    SLANG_ASSERT(diag.symbol);
    SLANG_ASSERT(diag.location);

    if (!isInstantiated(diag.symbol)) {
        if (!hasFlag(CompilationFlags::ElaborateUninstantiated) ||
            !shouldReportUninstantiatedDiag(diag.code)) {
            return suppressDiag();
        }
    }

    const bool isError = diag.isError();

    bool isNew;
    if (activeCapture)
        return activeCapture->add(std::move(diag), isNew);

    auto& result = diagMap.add(std::move(diag), isNew);
    if (isNew && isError)
        numErrors++;

    return result;
}

AssertionInstanceDetails* Compilation::allocAssertionDetails() {
    SLANG_ASSERT(!isFrozen());
    return assertionDetailsAllocator.emplace();
}

ConfigBlockSymbol* Compilation::allocConfigBlock(std::string_view name, SourceLocation loc) {
    SLANG_ASSERT(!isFrozen());
    return configBlockAllocator.emplace(*this, name, loc);
}

Scope::WildcardImportData* Compilation::allocWildcardImportData() {
    SLANG_ASSERT(!isFrozen());
    return wildcardImportAllocator.emplace();
}

const ImplicitTypeSyntax& Compilation::createEmptyTypeSyntax(SourceLocation loc) {
    SLANG_ASSERT(!isFrozen());
    return *emplace<ImplicitTypeSyntax>(Token(), nullptr,
                                        Token(*this, TokenKind::Placeholder, {}, {}, loc));
}

void Compilation::forceElaborate(const Symbol& symbol) {
    SLANG_ASSERT(!isFrozen());
    DiagnosticVisitor visitor(*this, numErrors,
                              options.errorLimit == 0 ? UINT32_MAX : options.errorLimit);
    visitor.visitInstances = false;
    symbol.visit(visitor);

    // Make sure each generic class we found is touched at least
    // once so that all name lookups are performed.
    for (auto genericClass : visitor.genericClasses)
        genericClass->getInvalidSpecialization().visit(visitor);
}

const Type& Compilation::getType(SyntaxKind typeKind) const {
    auto it = knownTypes.find(typeKind);
    return it == knownTypes.end() ? *errorType : *it->second;
}

const Type& Compilation::getType(const DataTypeSyntax& node, const ASTContext& context,
                                 const Type* typedefTarget) {
    SLANG_ASSERT(!isFrozen());
    return Type::fromSyntax(*this, node, context, typedefTarget);
}

static const Type& createStructUnionType(Compilation& comp, const StructUnionTypeSyntax& syntax,
                                         const ASTContext& context) {
    if (syntax.kind == SyntaxKind::StructType) {
        return syntax.packed ? PackedStructType::fromSyntax(comp, syntax, context)
                             : UnpackedStructType::fromSyntax(context, syntax);
    }

    return (syntax.packed || syntax.taggedOrSoft.kind == TokenKind::SoftKeyword)
               ? PackedUnionType::fromSyntax(comp, syntax, context)
               : UnpackedUnionType::fromSyntax(context, syntax);
}

const Type& Compilation::getStructUnionType(const StructUnionTypeSyntax& syntax,
                                            const ASTContext& context) {
    SLANG_ASSERT(!isFrozen());

    // Every declarator of a declaration with an anonymous struct or union type
    // has the same type, so they get the same system-generated name [6.22.1, 20.6.1].
    // A typedef declares only one name, so there's no need to cache those.
    if (syntax.parent && syntax.parent->kind == SyntaxKind::TypedefDeclaration)
        return createStructUnionType(*this, syntax, context);

    auto key = std::make_tuple(static_cast<const SyntaxNode*>(&syntax), context.scope);
    if (auto it = structUnionTypeCache.find(key); it != structUnionTypeCache.end()) {
        // If the type is still being created, one of its members refers to another
        // declarator of the same declaration; create a separate type so that the
        // resulting cycle gets reported as usual.
        if (it->second)
            return *it->second;
        return createStructUnionType(*this, syntax, context);
    }

    structUnionTypeCache.emplace(key, nullptr);
    auto& result = createStructUnionType(*this, syntax, context);
    structUnionTypeCache[key] = &result;
    return result;
}

const Type& Compilation::getType(const Type& elementType,
                                 const SyntaxList<VariableDimensionSyntax>& dimensions,
                                 const ASTContext& context) {
    SLANG_ASSERT(!isFrozen());
    return Type::fromSyntax(*this, elementType, dimensions, context);
}

const Type& Compilation::getType(bitwidth_t width, bitmask<IntegralFlags> flags) {
    SLANG_ASSERT(width > 0 && width <= SVInt::MAX_BITS);
    uint32_t key = width;
    key |= uint32_t(flags.bits()) << SVInt::BITWIDTH_BITS;
    auto it = vectorTypeCache.find(key);
    if (it != vectorTypeCache.end())
        return *it->second;

    SLANG_ASSERT(!isFrozen());

    auto type = emplace<PackedArrayType>(getScalarType(flags), ConstantRange{int32_t(width - 1), 0},
                                         width);
    vectorTypeCache.emplace_hint(it, key, type);
    return *type;
}

const Type& Compilation::getScalarType(bitmask<IntegralFlags> flags) const {
    auto ptr = builtins::Builtins::Instance.scalarTypeTable[flags.bits() & 0x7];
    SLANG_ASSERT(ptr);
    return *ptr;
}

const NetType& Compilation::getNetType(TokenKind kind) const {
    auto it = knownNetTypes.find(kind);
    return it == knownNetTypes.end() ? *knownNetTypes.find(TokenKind::Unknown)->second
                                     : *it->second;
}

const Type& Compilation::getUnsignedIntType() {
    return getType(32, IntegralFlags::Unsigned | IntegralFlags::TwoState);
}

const Type& Compilation::getNullType() const {
    return getType(SyntaxKind::NullLiteralExpression);
}

const Type& Compilation::getUnboundedType() const {
    return getType(SyntaxKind::WildcardLiteralExpression);
}

const Type& Compilation::getTypeRefType() const {
    return getType(SyntaxKind::TypeReference);
}

void Compilation::parseParamOverrides(
    bool skipDefParams,
    flat_hash_map<std::string_view, HierarchyOverrideNode::ParamOverride>& results) {

    for (auto& opt : options.paramOverrides) {
        // Strings must be of the form <name>=<value>
        size_t index = opt.find('=');
        if (index != std::string::npos) {
            // We found the equals sign, so split out the name and parse that.
            Diagnostics localDiags;
            std::string_view optView = opt;
            std::string_view name = optView.substr(0, index);

            auto& nameSyntax = tryParseName(name, localDiags);
            if (localDiags.empty()) {
                if (nameSyntax.kind == SyntaxKind::IdentifierName) {
                    std::string_view value = optView.substr(index + 1);
                    if (!value.empty()) {
                        SLANG_ASSERT(sourceManager);
                        auto tree = SyntaxTree::fromText(value, *sourceManager, "<command-line>"sv);

                        auto& treeRoot = tree->root();
                        if (tree->diagnostics().empty() &&
                            ExpressionSyntax::isKind(treeRoot.kind)) {

                            paramOverrideTrees.push_back(std::move(tree));
                            results.emplace(name, HierarchyOverrideNode::ParamOverride{
                                                      ConstantValue{},
                                                      &treeRoot.as<ExpressionSyntax>(), nullptr});
                            continue;
                        }
                    }
                }
                else {
                    // Not a simple identifier, so treat this as a full defparam.
                    if (skipDefParams)
                        continue;

                    SLANG_ASSERT(sourceManager);
                    auto tree = SyntaxTree::fromText(fmt::format("defparam {};", opt),
                                                     *sourceManager, "<command-line>"sv);

                    if (tree->diagnostics().empty() && tree->root().kind == SyntaxKind::DefParam) {
                        addSyntaxTree(std::move(tree));
                        continue;
                    }
                }
            }
        }

        root->addDiag(diag::InvalidParamOverrideOpt, SourceLocation::NoLocation) << opt;
    }
}

// DPI methods with the same C identifier link to the same C symbol and so must
// have matching signatures, but methods in uninstantiated scopes never get linked
// and shouldn't participate. Lint mode treats every scope as uninstantiated, so
// we compare all of them in that case.
static bool isDPIInDesign(const Scope& scope) {
    return !scope.isUninstantiated() || scope.getCompilation().hasFlag(CompilationFlags::LintMode);
}

static bool checkSignaturesMatch(const SubroutineSymbol& a, const SubroutineSymbol& b) {
    if (a.subroutineKind != b.subroutineKind || a.flags != b.flags)
        return false;

    if (!a.getReturnType().isEquivalent(b.getReturnType()))
        return false;

    auto aargs = a.getArguments();
    auto bargs = b.getArguments();
    if (aargs.size() != bargs.size())
        return false;

    for (auto ai = aargs.begin(), bi = bargs.begin(); ai != aargs.end(); ai++, bi++) {
        auto aa = *ai;
        auto bb = *bi;
        if (!aa->getType().isEquivalent(bb->getType()))
            return false;
        if (aa->direction != bb->direction)
            return false;
    }

    return true;
}

void Compilation::checkDPIMethods(std::span<const SubroutineSymbol* const> dpiImports) {
    auto getCId = [&](const Scope& scope, Token cid, Token name) {
        std::string_view text = cid ? cid.valueText() : name.valueText();
        if (!text.empty()) {
            auto tail = text.substr(1);
            if (!isValidCIdChar(text[0]) || isDecimalDigit(text[0]) ||
                std::ranges::any_of(tail, [](char c) { return !isValidCIdChar(c); })) {
                scope.addDiag(diag::InvalidDPICIdentifier, cid ? cid.range() : name.range())
                    << text;
                return std::string_view();
            }
        }
        return text;
    };

    flat_hash_map<std::string_view, const SubroutineSymbol*> nameMap;
    for (auto sub : dpiImports) {
        auto syntax = sub->getSyntax();
        SLANG_ASSERT(syntax);

        auto scope = sub->getParentScope();
        SLANG_ASSERT(scope);

        auto& dis = syntax->as<DPIImportSyntax>();
        std::string_view cId = getCId(*scope, dis.c_identifier, dis.method->name->getLastToken());
        if (cId.empty() || !isDPIInDesign(*scope))
            continue;

        auto [it, inserted] = nameMap.emplace(cId, sub);
        if (!inserted) {
            if (!checkSignaturesMatch(*sub, *it->second)) {
                auto& diag = scope->addDiag(diag::DPISignatureMismatch, sub->location);
                diag << cId;
                diag.addNote(diag::NotePreviousDefinition, it->second->location);
            }
        }
    }

    flat_hash_map<std::tuple<std::string_view, const Scope*>, const DPIExportSyntax*>
        exportsByScope;
    flat_hash_map<const SubroutineSymbol*, const DPIExportSyntax*> previousExports;
    auto exports = dpiExportDirectives;
    for (auto [syntax, scope] : exports) {
        if (syntax->specString.valueText() == "DPI")
            scope->addDiag(diag::DPISpecDisallowed, syntax->specString.range());

        auto name = syntax->name.valueText();
        auto symbol = Lookup::unqualifiedAt(*scope, name, LookupLocation::max,
                                            syntax->name.range());
        if (!symbol)
            continue;

        if (symbol->kind != SymbolKind::Subroutine) {
            auto& diag = scope->addDiag(diag::NotASubroutine, syntax->name.range()) << name;
            diag.addNote(diag::NoteDeclarationHere, symbol->location);
            continue;
        }

        // The export directive counts as a use of the subroutine, since it can be
        // called from the C side; mark it referenced so it isn't flagged as unused.
        auto& sub = symbol->as<SubroutineSymbol>();
        noteReference(sub);

        // This check is a little verbose because we're avoiding issuing an error if the
        // functionOrTask keyword is invalid, i.e. not 'function' or 'task'.
        if ((sub.subroutineKind == SubroutineKind::Function &&
             syntax->functionOrTask.kind == TokenKind::TaskKeyword) ||
            (sub.subroutineKind == SubroutineKind::Task &&
             syntax->functionOrTask.kind == TokenKind::FunctionKeyword)) {
            auto& diag = scope->addDiag(diag::DPIExportKindMismatch,
                                        syntax->functionOrTask.range());
            diag.addNote(diag::NoteDeclarationHere, symbol->location);
            continue;
        }

        if (sub.getParentScope() != scope) {
            auto& diag = scope->addDiag(diag::DPIExportDifferentScope, syntax->name.range());
            diag.addNote(diag::NoteDeclarationHere, sub.location);
            continue;
        }

        if (sub.flags.has(MethodFlags::DPIImport)) {
            auto& diag = scope->addDiag(diag::DPIExportImportedFunc, syntax->name.range());
            diag.addNote(diag::NoteDeclarationHere, sub.location);
            continue;
        }

        auto& retType = sub.getReturnType();
        if (!retType.isValidForDPIReturn() && !retType.isError()) {
            auto& diag = scope->addDiag(diag::InvalidDPIReturnType, sub.location);
            diag << retType;
            diag.addNote(diag::NoteDeclarationHere, syntax->name.location());
            continue;
        }

        for (auto arg : sub.getArguments()) {
            if (arg->direction == ArgumentDirection::Ref)
                scope->addDiag(diag::DPIRefArg, arg->location);

            auto& type = arg->getType();
            if (!type.isValidForDPIArg() && !type.isError()) {
                auto& diag = scope->addDiag(diag::InvalidDPIArgType, arg->location);
                diag << type;
                diag.addNote(diag::NoteDeclarationHere, syntax->name.location());
                continue;
            }
        }

        {
            auto [it, inserted] = previousExports.emplace(&sub, syntax);
            if (!inserted) {
                auto& diag = scope->addDiag(diag::DPIExportDuplicate, syntax->name.range())
                             << sub.name;
                diag.addNote(diag::NotePreviousDefinition, it->second->name.location());
                continue;
            }
        }

        std::string_view cId = getCId(*scope, syntax->c_identifier, syntax->name);
        if (!cId.empty()) {
            // Exports in uninstantiated scopes aren't compared against other
            // DPI methods and aren't included in the list of resolved exports.
            bool shouldRecordResolved = isDPIInDesign(*scope);

            if (shouldRecordResolved) {
                auto [nameIt, nameInserted] = nameMap.emplace(cId, &sub);
                if (!nameInserted && !checkSignaturesMatch(sub, *nameIt->second)) {
                    auto& diag = scope->addDiag(diag::DPISignatureMismatch, syntax->name.range());
                    diag << cId;
                    diag.addNote(diag::NotePreviousDefinition, nameIt->second->location);
                }
            }

            auto [scopeIt, scopeInserted] = exportsByScope.emplace(std::make_tuple(cId, scope),
                                                                   syntax);
            if (!scopeInserted) {
                shouldRecordResolved = false;
                auto& diag = scope->addDiag(diag::DPIExportDuplicateCId, syntax->name.range());
                diag << cId;
                diag.addNote(diag::NotePreviousDefinition, scopeIt->second->name.location());
            }

            if (shouldRecordResolved)
                dpiExports.push_back(DPIExport{&sub, std::string(cId), syntax});
        }
    }
}

void Compilation::checkExternIfaceMethods(std::span<const MethodPrototypeSymbol* const> protos) {
    for (auto proto : protos) {
        if (!proto->getFirstExternImpl() && !proto->flags.has(MethodFlags::ForkJoin)) {
            auto scope = proto->getParentScope();
            SLANG_ASSERT(scope);

            // Prototypes declared in generate blocks are allowed [27.3] but can't
            // be exported through a modport, so they can never have an
            // implementation; don't complain about that.
            auto& parent = scope->asSymbol();
            if (parent.kind == SymbolKind::GenerateBlock)
                continue;

            // Prototypes declared implicitly by a modport export only need an
            // implementation in modules connected to that modport [25.7],
            // which checkModportExports handles.
            if (auto syntax = proto->getSyntax();
                syntax && syntax->kind == SyntaxKind::ModportSubroutinePort) {
                continue;
            }

            if (!parent.name.empty() && !proto->name.empty()) {
                auto& diag = scope->addDiag(diag::MissingExternImpl, proto->location);
                diag << SemanticFacts::getSubroutineKindStr(proto->subroutineKind);
                diag << parent.name << proto->name;
            }
        }
    }
}

void Compilation::checkModportExports(
    std::span<const std::pair<const InterfacePortSymbol*, const ModportSymbol*>> modports) {

    for (auto [port, modport] : modports) {
        auto def = port->getDeclaringDefinition();
        SLANG_ASSERT(def);

        for (auto& method : modport->membersOfType<MethodPrototypeSymbol>()) {
            if (method.flags.has(MethodFlags::ModportExport) && !method.name.empty() &&
                !def->name.empty()) {

                bool found = false;
                auto impl = method.getFirstExternImpl();
                while (impl) {
                    if (impl->impl->getDeclaringDefinition() == def) {
                        found = true;
                        break;
                    }
                    impl = impl->getNextImpl();
                }

                if (!found) {
                    auto& diag = port->getParentScope()->addDiag(diag::MissingExportImpl,
                                                                 port->location);
                    diag << method.name << def->name;
                    diag.addNote(diag::NoteDeclarationHere, method.location);
                }
            }
        }
    }
}

void Compilation::checkElemTimeScale(std::optional<TimeScale> timeScale, SourceRange sourceRange) {
    if (timeScale) {
        if (anyElemsWithTimescales)
            return;

        anyElemsWithTimescales = true;
        for (auto& def : definitionMemory) {
            auto& syntax = def->getSyntax()->as<ModuleDeclarationSyntax>();
            checkElemTimeScale(def->timeScale, syntax.header->name.range());
        }

        for (auto& [name, pkgs] : packageMap) {
            for (auto package : pkgs) {
                if (auto syntax = package->getSyntax()) {
                    checkElemTimeScale(package->timeScale,
                                       syntax->as<ModuleDeclarationSyntax>().header->name.range());
                }
            }
        }
    }
    else if (anyElemsWithTimescales) {
        root->addDiag(diag::MissingTimeScale, sourceRange);
    }
}

void Compilation::resolveBindTargets(const BindDirectiveSyntax& syntax, const Scope& scope,
                                     ResolvedBind& resolvedBind) {
    auto checkValidTarget = [&](const Symbol& symbol, const SyntaxNode& nameSyntax) {
        if (symbol.kind == SymbolKind::Instance) {
            auto defKind = symbol.as<InstanceSymbol>().getDefinition().definitionKind;
            if (defKind == DefinitionKind::Module || defKind == DefinitionKind::Interface)
                return true;
        }

        auto& diag = scope.addDiag(diag::InvalidBindTarget, nameSyntax.sourceRange());
        diag << symbol.name;
        diag.addNote(diag::NoteDeclarationHere, symbol.location);
        return false;
    };

    // If an instance list is given, then the target name must be a definition name.
    // Otherwise, the target name can be either an instance name or a definition name,
    // preferencing the instance if found. Instance names can be found by upward lookup.
    ASTContext context(scope, LookupLocation::max);
    bitmask<LookupFlags> flags = LookupFlags::ForceHierarchical |
                                 LookupFlags::DisallowWildcardImport | LookupFlags::NoSelectors |
                                 LookupFlags::AllowUpwardInstances;

    if (syntax.targetInstances) {
        if (syntax.target->kind != SyntaxKind::IdentifierName)
            return;

        Token name = syntax.target->as<IdentifierNameSyntax>().identifier;
        auto targetDef =
            getDefinition(name.valueText(), scope, name.range(), diag::UnknownModule).definition;
        if (!targetDef)
            return;

        for (auto inst : syntax.targetInstances->targets) {
            LookupResult result;
            Lookup::name(*inst, context, flags, result);
            result.reportDiags(context);

            if (result.found) {
                if (checkValidTarget(*result.found, *inst)) {
                    if (&result.found->as<InstanceSymbol>().getDefinition() != targetDef) {
                        auto& diag = scope.addDiag(diag::WrongBindTargetDef, inst->sourceRange());
                        diag << result.found->name << targetDef->name;
                        diag << syntax.target->sourceRange();
                        diag.addNote(diag::NoteDeclarationHere, result.found->location);
                    }
                    resolvedBind.instTargets.push_back(result.found);
                }
            }
        }
    }
    else {
        LookupResult result;
        Lookup::name(*syntax.target, context, flags, result);

        // A simple name that only matches a top-level instance names its definition
        // instead, which binds that instance along with any others of the same module.
        if (result.found && syntax.target->kind == SyntaxKind::IdentifierName) {
            auto parent = result.found->getParentScope();
            if (parent && parent->asSymbol().kind == SymbolKind::Root)
                result.clear();
        }

        if (result.found) {
            if (checkValidTarget(*result.found, *syntax.target))
                resolvedBind.instTargets.push_back(result.found);
        }
        else {
            // If we didn't find the name as an instance, try as a definition.
            if (syntax.target->kind == SyntaxKind::IdentifierName) {
                Token name = syntax.target->as<IdentifierNameSyntax>().identifier;
                auto def = getDefinition(name.valueText(), scope, name.range(), diag::UnknownModule)
                               .definition;
                if (!def)
                    return;

                if (def->kind == SymbolKind::Definition) {
                    // A bind target scope shall be a module or an interface [23.11].
                    auto& defSym = def->as<DefinitionSymbol>();
                    if (defSym.definitionKind != DefinitionKind::Module &&
                        defSym.definitionKind != DefinitionKind::Interface) {
                        auto& diag = scope.addDiag(diag::InvalidBindTarget, name.range());
                        diag << defSym.name;
                        diag.addNote(diag::NoteDeclarationHere, defSym.location);
                        return;
                    }
                    resolvedBind.defTarget = &defSym;
                }
            }
        }

        if (!resolvedBind.defTarget)
            result.reportDiags(context);
    }

    // Resolve the actual instantiation definition now, since it depends on the current
    // config mapping, not the mapping of the target scope(s).
    if (syntax.instantiation->kind == SyntaxKind::HierarchyInstantiation) {
        auto& his = syntax.instantiation->as<HierarchyInstantiationSyntax>();
        resolvedBind.instanceDef = tryGetDefinition(his.type.valueText(), scope);

        // If we did not directly resolve to a new config root, look for a config
        // in our parent scope. If there is one, pretend we've created a new
        // config root at the targeted bind instance, so that modules underneath
        // the bound instance get the correct config.
        if (!resolvedBind.instanceDef.configRoot) {
            if (auto inst = scope.getContainingInstance(); inst && inst->parentInstance)
                resolvedBind.resolvedConfig = inst->parentInstance->resolvedConfig;
        }

        // If the bind target is an interface, the instantiation must be
        // an interface or a checker [23.11]. Modules can't be instantiated
        // in interfaces at all, which is diagnosed elsewhere, so we only
        // need to check for programs here.
        auto instDef = resolvedBind.instanceDef.definition;
        if (instDef && instDef->kind == SymbolKind::Definition &&
            instDef->as<DefinitionSymbol>().definitionKind == DefinitionKind::Program) {
            const DefinitionSymbol* ifaceTarget = nullptr;
            if (resolvedBind.defTarget &&
                resolvedBind.defTarget->definitionKind == DefinitionKind::Interface) {
                ifaceTarget = resolvedBind.defTarget;
            }

            for (auto target : resolvedBind.instTargets) {
                auto& def = target->as<InstanceSymbol>().getDefinition();
                if (def.definitionKind == DefinitionKind::Interface)
                    ifaceTarget = &def;
            }

            if (ifaceTarget) {
                auto& diag = scope.addDiag(diag::BindIntoInterface, his.type.range());
                diag << ifaceTarget->name;
                diag.addNote(diag::NoteDeclarationHere, ifaceTarget->location);
            }
        }
    }
}

namespace {

// Finds each name written in a bind type parameter override and checks that any
// that refer to types resolve to matching types in both the target scope and the
// scope containing the bind directive.
struct BindTypeNameVisitor : public SyntaxVisitor<BindTypeNameVisitor> {
    BindTypeNameVisitor(const TypeParameterSymbol& typeParam, const ASTContext& targetContext,
                        const Scope& sourceScope) :
        typeParam(typeParam), targetContext(targetContext), sourceScope(sourceScope) {}

    void handle(const NameSyntax& syntax) {
        // Enum values declared inside the override shadow outer names.
        if (syntax.kind == SyntaxKind::IdentifierName &&
            enumValueNames.contains(syntax.as<IdentifierNameSyntax>().identifier.valueText())) {
            return;
        }

        constexpr auto flags = LookupFlags::Type | LookupFlags::NoUndeclaredError;

        LookupResult targetResult;
        Lookup::name(syntax, targetContext, flags | LookupFlags::DisallowWildcardImport,
                     targetResult);
        if (!targetResult.found || targetResult.hasError())
            return;

        if (!targetResult.found->isType()) {
            // Value names can still have type names nested in their selectors.
            for (auto& selector : targetResult.selectors) {
                if (auto elemSel = std::get_if<0>(&selector))
                    (*elemSel)->visit(*this);
            }
            return;
        }

        auto& targetType = targetResult.found->as<Type>();
        LookupResult sourceResult;
        Lookup::name(syntax, ASTContext(sourceScope, LookupLocation::max), flags, sourceResult);

        if (!sourceResult.found || !sourceResult.found->isType() || sourceResult.hasError()) {
            sourceScope.addDiag(diag::BindTypeParamNotFound, syntax.sourceRange())
                << typeParam.name << targetType;
        }
        else if (auto& sourceType = sourceResult.found->as<Type>();
                 !sourceType.isMatching(targetType)) {
            sourceScope.addDiag(diag::BindTypeParamMismatch, syntax.sourceRange())
                << typeParam.name << sourceType << targetType;
        }
    }

    void handle(const EnumTypeSyntax& syntax) {
        for (auto member : syntax.members)
            enumValueNames.emplace(member->name.valueText());
        visitDefault(syntax);
    }

    void handle(const AssignmentPatternItemSyntax& syntax) {
        // Avoid visiting the key which can name a struct member.
        syntax.expr->visit(*this);
    }

    const TypeParameterSymbol& typeParam;
    const ASTContext& targetContext;
    const Scope& sourceScope;
    flat_hash_set<std::string_view> enumValueNames;
};

} // namespace

void Compilation::checkBindTargetParams(const syntax::BindDirectiveSyntax& syntax,
                                        const Scope& scope, const ResolvedBind& resolvedBind) {
    // This method checks the following rule from the LRM:
    //    User-defined type names that are used to override type parameters must be
    //    visible and matching in both the scope containing the bind statement and in
    //    the target scope.
    auto doCheck = [&](const InstanceBodySymbol& container) {
        if (syntax.instantiation->kind == SyntaxKind::CheckerInstantiation)
            return;

        for (auto instSyntax : syntax.instantiation->as<HierarchyInstantiationSyntax>().instances) {
            if (!instSyntax->decl)
                continue;

            auto sym = container.find(instSyntax->decl->name.valueText());
            if (!sym || sym->kind != SymbolKind::Instance || sym->getSyntax() != instSyntax)
                continue;

            auto& inst = sym->as<InstanceSymbol>();
            for (auto param : inst.body.getParameters()) {
                if (param->symbol.kind == SymbolKind::TypeParameter) {
                    auto& typeParam = param->symbol.as<TypeParameterSymbol>();
                    if (!typeParam.isOverridden())
                        continue;

                    if (auto ts = typeParam.getDeclaredType()->getTypeSyntax()) {
                        ASTContext targetContext(*inst.getParentScope(),
                                                 LookupLocation::before(inst),
                                                 ASTFlags::BindInstantiation);
                        BindTypeNameVisitor visitor(typeParam, targetContext, scope);
                        ts->visit(visitor);
                    }
                }
            }
        }
    };

    for (auto target : resolvedBind.instTargets)
        doCheck(target->as<InstanceSymbol>().body);

    if (resolvedBind.defTarget) {
        auto it = instancesWithDefBinds.find(resolvedBind.defTarget);
        if (it != instancesWithDefBinds.end()) {
            for (auto target : it->second)
                doCheck(target->as<InstanceBodySymbol>());
        }
    }
}

void Compilation::checkVirtualIfaceInstance(const InstanceSymbol& instance) {
    auto body = instance.getCanonicalBody();
    if (!body)
        body = &instance.body;

    if (auto it = instanceSideEffectMap.find(body); it != instanceSideEffectMap.end()) {
        auto& upwardNames = it->second->upwardNames;
        if (!upwardNames.empty()) {
            auto& diag = body->addDiag(diag::VirtualIfaceHierRef, instance.location);

            // Some upward references have no expression (e.g. implicit references
            // to a global clocking block) or have an invalid expression with no
            // source range, so find the first one that can be pointed at.
            for (auto ref : upwardNames) {
                if (ref->expr && ref->expr->sourceRange.start()) {
                    diag.addNote(diag::NoteHierarchicalRef, ref->expr->sourceRange);
                    break;
                }
            }
        }
    }

    Diagnostic* portDiag = nullptr;
    for (auto port : body->getPortList()) {
        if (port->kind == SymbolKind::InterfacePort) {
            if (!portDiag)
                portDiag = &body->addDiag(diag::VirtualIfaceIfacePort, instance.location);
            portDiag->addNote(diag::NoteDeclarationHere, port->location);
        }
    }
}

void Compilation::checkConfiguredVirtualIfaceAssignments() {
    // A virtual interface type elaborates its interface from source, without
    // any config rules, so an interface instance can't be assigned to one if
    // a config rule changed an instance somewhere inside it.
    for (auto& assignment : configuredVirtualIfaceAssignments) {
        if (auto it = nestedConfigRules.find(assignment.iface); it != nestedConfigRules.end()) {
            auto& diag = assignment.scope->addDiag(diag::VirtualIfaceConfigRule, assignment.range);
            diag.addNote(diag::NoteConfigRule, it->second->syntax->sourceRange());
        }
    }
    configuredVirtualIfaceAssignments.clear();
}

Compilation::InstanceSideEffects& Compilation::getOrAddSideEffects(const Symbol& instanceBody) {
    auto& entry = instanceSideEffectMap[&instanceBody];
    if (!entry)
        entry = std::make_unique<InstanceSideEffects>();
    return *entry;
}

void Compilation::noteCannotCache(const Scope& scope) {
    auto currScope = &scope;
    do {
        auto& symbol = currScope->asSymbol();
        if (symbol.kind == SymbolKind::InstanceBody) {
            auto& entry = getOrAddSideEffects(symbol);
            if (entry.cannotCache)
                break;

            entry.cannotCache = true;
        }

        currScope = symbol.getHierarchicalParent();
    } while (currScope);
}

template<typename TDefList>
auto findDefByLib(TDefList& defList, const SourceLibrary& target)
    -> std::remove_reference_t<decltype(defList[0])> {
    for (auto def : defList) {
        if (def->getSourceLibrary() == &target)
            return def;
    }
    return nullptr;
}

std::pair<Compilation::DefinitionLookupResult, bool> Compilation::resolveConfigRule(
    const Scope& scope, const ConfigRule& rule) const {

    rule.isUsed = true;
    auto& id = rule.useCell;
    SLANG_ASSERT(!id.name.empty());

    // Figure out the target library.
    const SourceLibrary* overrideLib = defaultLibPtr;
    if (id.lib.empty()) {
        if (auto parentDef = scope.asSymbol().getDeclaringDefinition())
            overrideLib = &parentDef->sourceLibrary;
    }
    else {
        overrideLib = getSourceLibrary(id.lib);
        if (!overrideLib) {
            root->addDiag(diag::UnknownLibrary, id.sourceRange) << id.lib;
            return {{}, true};
        }
    }

    if (!id.targetConfig) {
        if (auto overrideDefIt = definitionMap.find({id.name, root.get()});
            overrideDefIt != definitionMap.end()) {
            // There are definitions with this name; find the one that
            // matches our target library.
            auto result = findDefByLib(overrideDefIt->second.first, *overrideLib);
            if (result)
                return {{result, nullptr, &rule}, true};
        }
    }

    // If we didn't find a target definition, try to look for a config.
    if (auto configIt = configBlocks.find(id.name); configIt != configBlocks.end()) {
        auto result = findDefByLib(configIt->second, *overrideLib);
        if (result) {
            result->isUsed = true;
            auto topCells = result->getTopCells();
            if (topCells.size() != 1) {
                auto syntax = result->getSyntax();
                SLANG_ASSERT(syntax);

                auto range = syntax->as<ConfigDeclarationSyntax>().topCells.sourceRange();
                auto& diag = scope.addDiag(diag::NestedConfigMultipleTops, range);
                diag << result->name;
                diag.addNote(diag::NoteConfigRule, rule.syntax->sourceRange());

                return {{}, true};
            }

            // Parameter overrides in this rule apply to the nested config's top cell,
            // unless the nested config has its own overrides for it.
            auto topRule = topCells[0].rule;
            if (rule.paramOverrides) {
                if (topRule && topRule->paramOverrides) {
                    scope.addDiag(diag::ConfigParamsIgnored, rule.paramOverrides->sourceRange())
                        << result->name;
                }
                else {
                    ConfigRule* merged;
                    if (topRule) {
                        topRule->isUsed = true;
                        merged = scope.getCompilation().emplace<ConfigRule>(*topRule);
                    }
                    else {
                        merged = scope.getCompilation().emplace<ConfigRule>(*rule.syntax);
                    }
                    merged->paramOverrides = rule.paramOverrides;
                    topRule = merged;
                }
            }

            return {{&topCells[0].definition, result, topRule}, true};
        }
    }

    // Otherwise we have an error.
    errorMissingDef(id.name, *root, id.sourceRange, diag::UnknownModule);
    return {{}, true};
}

std::pair<Compilation::DefinitionLookupResult, bool> Compilation::resolveConfigRules(
    std::string_view lookupName, const Scope& scope, const ResolvedConfig* parentConfig,
    const ConfigRule* rule, const std::vector<Symbol*>& defList) const {

    const ConfigBlockSymbol::CellOverride* cellOverride = nullptr;
    std::span<const SourceLibrary* const> liblist;
    if (parentConfig) {
        SLANG_ASSERT(!rule);
        liblist = parentConfig->liblist;

        auto& conf = parentConfig->useConfig;
        auto& overrides = conf.getCellOverrides();
        if (auto overrideIt = overrides.find(lookupName); overrideIt != overrides.end()) {
            cellOverride = &overrideIt->second;
            rule = cellOverride->defaultRule;
        }
    }

    if (rule) {
        if (auto& id = rule->useCell; !id.name.empty())
            return resolveConfigRule(scope, *rule);

        rule->isUsed = true;
        if (rule->liblist)
            liblist = *rule->liblist;
    }

    auto findDefWithOverride = [&](const SourceLibrary& targetLib)
        -> std::optional<std::pair<Compilation::DefinitionLookupResult, bool>> {
        // If we have a cell override that specifically targets
        // this lib then we should just return that directly.
        if (cellOverride) {
            if (auto it = cellOverride->specificLibRules.find(&targetLib);
                it != cellOverride->specificLibRules.end()) {
                auto& specificRule = *it->second;
                if (!specificRule.useCell.name.empty())
                    return resolveConfigRule(scope, specificRule);

                // The rule doesn't redirect to another cell (e.g. it only
                // has parameter overrides) so apply it to the def in this lib.
                specificRule.isUsed = true;
                if (auto def = findDefByLib(defList, targetLib)) {
                    return std::pair<Compilation::DefinitionLookupResult, bool>{
                        {def, nullptr, &specificRule}, false};
                }
                return std::nullopt;
            }
        }

        // Otherwise try to find the def in our list.
        if (auto def = findDefByLib(defList, targetLib)) {
            return std::pair<Compilation::DefinitionLookupResult, bool>{{def, nullptr, rule},
                                                                        false};
        }
        return std::nullopt;
    };

    if (!liblist.empty()) {
        // This search is O(n^2) but both lists should be small
        // (or even just one element each) in basically all cases.
        for (auto lib : liblist) {
            if (auto result = findDefWithOverride(*lib))
                return *result;
        }
    }
    else if (auto parentDef = scope.asSymbol().getDeclaringDefinition()) {
        // Fall back to picking based on the parent instance's library.
        if (auto result = findDefWithOverride(parentDef->sourceLibrary))
            return *result;
    }

    return {{}, false};
}

Diagnostic* Compilation::errorMissingDef(std::string_view name, const Scope& scope,
                                         SourceRange sourceRange, DiagCode code) const {
    if (hasFlag(CompilationFlags::IgnoreUnknownModules) || name.empty() ||
        (scope.isUninstantiated() && !hasFlag(CompilationFlags::ElaborateUninstantiated))) {
        return nullptr;
    }

    if (auto def = getExternDefinition(name, scope)) {
        auto& diag = scope.addDiag(diag::MissingExternModuleImpl, getExternNameToken(*def).range());
        if (def->kind == SyntaxKind::ExternModuleDecl)
            diag << def->as<ExternModuleDeclSyntax>().header->moduleKeyword.valueText();
        else
            diag << "primitive"sv;

        diag << name;
        diag.addNote(diag::NoteReferencedHere, sourceRange);
        return &diag;
    }

    auto& diag = scope.addDiag(code, sourceRange) << name;

    // Definitions with this name can exist and still not be found if
    // a config restricted the set of libraries that were searched.
    if (auto it = definitionMap.find({name, root.get()}); it != definitionMap.end()) {
        for (auto def : it->second.first) {
            if (auto lib = def->getSourceLibrary()) {
                auto& note = diag.addNote(diag::NoteDefInUnsearchedLib, def->location);
                note << name << lib->name;
            }
        }
    }

    return &diag;
}

} // namespace slang::ast
