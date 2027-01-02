//------------------------------------------------------------------------------
// IfacePaths.h
// Following hierarchical paths through interfaces
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <span>

#include "slang/ast/HierarchicalReference.h"
#include "slang/util/Function.h"

namespace slang::ast {

class InstanceBodySymbol;
class InstanceSymbol;
class InterfacePortSymbol;
class ModportSymbol;
class Symbol;

} // namespace slang::ast

namespace slang::analysis {

/// Converts the selects at the start of a path from elements of an interface port
/// array to elements of the array it's connected to. They're in the opposite order if
/// the two arrays are declared in different directions.
void translatePortSelects(const ast::InterfacePortSymbol& port, const ast::Symbol& connected,
                          std::span<ast::HierarchicalReference::Element> path);

/// Follows a path down from @a start through instances and interface ports, the
/// same way that name lookup does. Returns the symbol it leads to, or nullptr if
/// we can't follow it. The callbacks let you follow the path in a different
/// context from the one it was looked up in: @a enterInstance returns the body to
/// use for an instance, and @a getConnection returns what an interface port is
/// connected to.
const ast::Symbol* walkIfacePath(
    const ast::Symbol& start, std::span<const ast::HierarchicalReference::Element> path,
    function_ref<const ast::InstanceBodySymbol*(const ast::InstanceSymbol&)> enterInstance,
    function_ref<
        std::pair<const ast::Symbol*, const ast::ModportSymbol*>(const ast::InterfacePortSymbol&)>
        getConnection);

} // namespace slang::analysis
