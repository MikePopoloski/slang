//------------------------------------------------------------------------------
// IfacePaths.cpp
// Following hierarchical paths through interfaces
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "IfacePaths.h"

#include "slang/ast/SemanticFacts.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"

namespace slang::analysis {

using namespace ast;

void translatePortSelects(const InterfacePortSymbol& port, const Symbol& connected,
                          std::span<HierarchicalReference::Element> path) {
    auto dims = port.getDeclaredRange();
    if (!dims)
        return;

    auto elem = path.begin();
    auto symbol = &connected;
    for (auto& dim : *dims) {
        auto& array = symbol->as<InstanceArraySymbol>();
        const bool reversed = array.range.isDescending() != dim.isDescending();

        // There can be any number of range selects before the index, and each one
        // is relative to the range before it.
        auto last = int32_t(dim.width()) - 1;
        for (bool done = false; !done; elem++) {
            if (elem == path.end())
                return;

            if (auto index = std::get_if<int32_t>(&elem->selector)) {
                if (reversed)
                    *index = last - *index;
                done = true;
            }
            else if (auto range = std::get_if<std::pair<int32_t, int32_t>>(&elem->selector)) {
                if (reversed)
                    *range = {last - range->second, last - range->first};
                last = range->second - range->first;
            }
            else {
                return;
            }
        }
        symbol = array.elements[0];
    }
}

const Symbol* walkIfacePath(
    const Symbol& start, std::span<const HierarchicalReference::Element> path,
    function_ref<const InstanceBodySymbol*(const InstanceSymbol&)> enterInstance,
    function_ref<std::pair<const Symbol*, const ModportSymbol*>(const InterfacePortSymbol&)>
        getConnection) {
    const Symbol* symbol = &start;
    const ModportSymbol* modport = nullptr;
    std::optional<std::span<const Symbol* const>> instanceArrayElems;

    for (auto& elem : path) {
        while (symbol && symbol->kind == SymbolKind::InterfacePort)
            std::tie(symbol, modport) = getConnection(symbol->as<InterfacePortSymbol>());

        if (!symbol)
            return nullptr;

        // instanceArrayElems is valid when the prior entry in the path
        // did a range select of an interface instance array. We don't
        // have a way to represent that range as a symbol, so we track this
        // as a separate optional span of selected instances.
        if (!instanceArrayElems) {
            if (symbol->kind == SymbolKind::Instance) {
                // We should never see a module instance on this path unless there
                // is an error, because modules can't be instantiated in
                // interfaces.
                auto body = enterInstance(symbol->as<InstanceSymbol>());
                if (!body || body->getDefinition().definitionKind == DefinitionKind::Module)
                    return nullptr;

                symbol = body;

                // See lookupDownward in Lookup.cpp for the logic here.
                if (modport) {
                    symbol = body->find(modport->name);
                    modport = nullptr;
                    SLANG_ASSERT(symbol);
                }
            }
            else if (symbol->kind == SymbolKind::InstanceArray) {
                instanceArrayElems = symbol->as<InstanceArraySymbol>().elements;
            }
            else if (!symbol->isScope()) {
                return nullptr;
            }
        }

        // Selectors are positions within the array, not declared indices.
        if (auto index = std::get_if<int32_t>(&elem.selector)) {
            if (instanceArrayElems) {
                if (*index < 0 || size_t(*index) >= instanceArrayElems->size())
                    return nullptr;

                symbol = (*instanceArrayElems)[size_t(*index)];
            }
            else if (symbol->kind == SymbolKind::GenerateBlockArray) {
                auto& arr = symbol->as<GenerateBlockArraySymbol>();
                if (!arr.valid || *index < 0 || size_t(*index) >= arr.entries.size())
                    return nullptr;

                symbol = arr.entries[size_t(*index)];
            }
            else {
                return nullptr;
            }
        }
        else if (auto range = std::get_if<std::pair<int32_t, int32_t>>(&elem.selector)) {
            // Range selects only apply to instance arrays.
            if (!instanceArrayElems || range->first < 0 || range->second < range->first ||
                size_t(range->second) >= instanceArrayElems->size()) {
                return nullptr;
            }

            // Hold on to the narrowed elements for the next select.
            instanceArrayElems = instanceArrayElems->subspan(
                size_t(range->first), size_t(range->second - range->first) + 1);
            continue;
        }
        else {
            auto name = std::get<std::string_view>(elem.selector);
            auto next = symbol->as<Scope>().find(name);
            if (!next && symbol->kind == SymbolKind::Modport) {
                // See lookupDownward in Lookup.cpp for the logic here.
                next = symbol->getParentScope()->find(name);
                if (!next || SemanticFacts::isAllowedInModport(next->kind) ||
                    next->kind == SymbolKind::Modport) {
                    return nullptr;
                }
            }
            symbol = next;
        }

        // Otherwise we're done with the range select if we had one.
        instanceArrayElems.reset();
    }

    return symbol;
}

} // namespace slang::analysis
