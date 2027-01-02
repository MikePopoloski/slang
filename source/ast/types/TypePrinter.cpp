//------------------------------------------------------------------------------
// TypePrinter.cpp
// Type printing utilities
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/ast/types/TypePrinter.h"

#include "../../text/FormatBuffer.h"

#include "slang/ast/ASTVisitor.h"

namespace slang::ast {

static std::string getLexicalPath(const Scope* scope) {
    if (!scope || scope->asSymbol().kind == SymbolKind::CompilationUnit)
        return "";

    auto& sym = scope->asSymbol();
    std::string str = sym.getLexicalPath();

    if (sym.kind == SymbolKind::Package || sym.kind == SymbolKind::ClassType ||
        sym.kind == SymbolKind::CovergroupType) {
        str.append("::");
    }
    else {
        str.push_back('.');
    }

    return str;
}

TypePrinter::TypePrinter() : buffer(std::make_unique<FormatBuffer>()) {
}

TypePrinter::~TypePrinter() = default;

void TypePrinter::maybeAddQuote() {
    if (options.quoteChar)
        buffer->append(*options.quoteChar);
}

void TypePrinter::append(const Type& type) {
    maybeAddQuote();

    if (options.printAKA && type.kind == SymbolKind::TypeAlias) {
        if (!options.elideScopeNames)
            buffer->append(getLexicalPath(type.getParentScope()));
        buffer->append(type.name);
    }
    else {
        type.visit(*this, ""sv);
    }

    maybeAddQuote();

    if (options.printAKA && type.kind == SymbolKind::TypeAlias)
        printAKA(type);

    if (options.printIntegralRange) {
        auto& canon = type.getCanonicalType();
        switch (canon.kind) {
            case SymbolKind::EnumType:
            case SymbolKind::PackedStructType:
            case SymbolKind::PackedUnionType: {
                const auto& intType = canon.as<IntegralType>();
                auto range = intType.getBitVectorRange();
                auto arrKind = intType.isFourState ? "logic" : "bit";
                buffer->append(" (");
                maybeAddQuote();
                buffer->format("{}[{}:{}]", arrKind, range.left, range.right);
                maybeAddQuote();
                buffer->append(")");
            } break;
            default:
                break;
        }
    }
}

void TypePrinter::clear() {
    buffer->clear();
}

std::string TypePrinter::toString() const {
    return buffer->str();
}

void TypePrinter::visit(const ScalarType& type, std::string_view) {
    buffer->append(type.name);
    if (type.isSigned)
        buffer->append(" signed");
}

void TypePrinter::visit(const PredefinedIntegerType& type, std::string_view) {
    buffer->append(type.name);
    if (type.isSigned != PredefinedIntegerType::isDefaultSigned(type.integerKind))
        buffer->append(type.isSigned ? " signed" : " unsigned");
}

void TypePrinter::visit(const FloatingType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const EnumType& type, std::string_view overrideName) {
    if (options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        printScope(type.getParentScope());

        if (!type.name.empty())
            buffer->append(type.name);
        else if (!overrideName.empty())
            buffer->append(overrideName);
        else {
            buffer->append("enum{");

            const size_t startSize = buffer->size();
            bool first = true;
            for (const auto& member : type.values()) {
                const size_t entryStart = buffer->size();
                if (!first)
                    buffer->append(", ");

                buffer->append(member.name);
                if (buffer->size() - startSize > options.friendlyMemberCharLimit) {
                    buffer->resize(entryStart);
                    if (!first)
                        buffer->append(", ");
                    buffer->append("...");
                    break;
                }
                first = false;
            }
            buffer->append("}");
        }
    }
    else {
        if (options.enumsAsLinks) {
            buffer->format("{} ", uintptr_t(&type));
        }
        else {
            buffer->append("enum");
            if (options.fullEnumType) {
                buffer->append(" ");
                buffer->append(type.baseType.toString());
            }
            buffer->append("{");

            bool first = true;
            for (const auto& member : type.values()) {
                if (!first)
                    buffer->append(",");

                auto& value = member.getValue().integer();
                buffer->format("{}={}", member.name,
                               value.toString(LiteralBase::Decimal, /* includeBase */ true));
                first = false;
            }
            buffer->append("}");
        }

        if (options.skipScopedTypeNames) {
            // Nothing to do here.
        }
        else if (!overrideName.empty()) {
            buffer->append(overrideName);
        }
        else {
            printScope(type.getParentScope());
            if (type.name.empty())
                buffer->format("e${}", type.systemId);
            else
                buffer->append(type.name);
        }
    }
}

void TypePrinter::visit(const PackedArrayType& type, std::string_view) {
    SmallVector<ConstantRange, 8> dims;
    const PackedArrayType* curr = &type;
    while (true) {
        dims.push_back(curr->range);
        if (!curr->elementType.isPackedArray())
            break;

        curr = &curr->elementType.getCanonicalType().as<PackedArrayType>();
    }

    curr->elementType.visit(*this, ""sv);
    for (auto& range : dims)
        buffer->format("[{}:{}]", range.left, range.right);
}

void TypePrinter::visit(const PackedStructType& type, std::string_view overrideName) {
    if (options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        printScope(type.getParentScope());

        if (overrideName.empty()) {
            buffer->append("struct packed");
            if (type.isSigned)
                buffer->append(" signed");
            appendFriendlyMembers(type);
        }
        else
            buffer->append(overrideName);
    }
    else {
        buffer->append("struct packed");
        if (type.isSigned)
            buffer->append(" signed");

        appendMembers(type);

        if (options.skipScopedTypeNames)
            ;
        else if (!overrideName.empty())
            buffer->append(overrideName);
        else {
            printScope(type.getParentScope());
            buffer->format("s${}", type.systemId);
        }
    }
}

void TypePrinter::visit(const PackedUnionType& type, std::string_view overrideName) {
    if (options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        printScope(type.getParentScope());

        if (overrideName.empty()) {
            buffer->append("union packed");
            if (type.isSigned)
                buffer->append(" signed");
            appendFriendlyMembers(type);
        }
        else
            buffer->append(overrideName);
    }
    else {
        buffer->append("union packed");
        if (type.isSigned)
            buffer->append(" signed");

        if (type.isTagged)
            buffer->append(" tagged");

        appendMembers(type);

        if (options.skipScopedTypeNames)
            ;
        else if (!overrideName.empty())
            buffer->append(overrideName);
        else {
            printScope(type.getParentScope());
            buffer->format("u${}", type.systemId);
        }
    }
}

void TypePrinter::visit(const FixedSizeUnpackedArrayType& type, std::string_view) {
    printUnpackedArray(type);
}

void TypePrinter::visit(const DynamicArrayType& type, std::string_view) {
    printUnpackedArray(type);
}

static bool isPackedOpenArray(const Type& type) {
    auto& ct = type.getCanonicalType();
    return ct.kind == SymbolKind::DPIOpenArrayType && ct.as<DPIOpenArrayType>().isPacked;
}

void TypePrinter::visit(const DPIOpenArrayType& type, std::string_view) {
    // A packed open array is a packed dimension on its element type.
    if (type.isPacked) {
        type.elementType.visit(*this, ""sv);
        buffer->append("[]");
        return;
    }
    printUnpackedArray(type);
}

void TypePrinter::visit(const AssociativeArrayType& type, std::string_view) {
    printUnpackedArray(type);
}

void TypePrinter::visit(const QueueType& type, std::string_view) {
    printUnpackedArray(type);
}

void TypePrinter::visit(const UnpackedStructType& type, std::string_view overrideName) {
    if (options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        printScope(type.getParentScope());

        if (overrideName.empty()) {
            buffer->append("struct");
            appendFriendlyMembers(type);
        }
        else
            buffer->append(overrideName);
    }
    else {
        buffer->append("struct");
        appendMembers(type);

        if (options.skipScopedTypeNames)
            ;
        else if (!overrideName.empty())
            buffer->append(overrideName);
        else {
            printScope(type.getParentScope());
            buffer->format("s${}", type.systemId);
        }
    }
}

void TypePrinter::visit(const UnpackedUnionType& type, std::string_view overrideName) {
    if (options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        printScope(type.getParentScope());

        if (overrideName.empty()) {
            buffer->append("union");
            appendFriendlyMembers(type);
        }
        else
            buffer->append(overrideName);
    }
    else {
        buffer->append("union");
        if (type.isTagged)
            buffer->append(" tagged");

        appendMembers(type);

        if (options.skipScopedTypeNames)
            ;
        else if (!overrideName.empty())
            buffer->append(overrideName);
        else {
            printScope(type.getParentScope());
            buffer->format("u${}", type.systemId);
        }
    }
}

void TypePrinter::visit(const VoidType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const NullType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const CHandleType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const StringType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const EventType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const UnboundedType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const TypeRefType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const UntypedType& type, std::string_view) {
    // Interconnect nets can have packed dimensions. They're still untyped,
    // and the dimensions print like those of other types.
    buffer->append(type.name);
    for (auto& dim : type.packedDims)
        buffer->format("[{}:{}]", dim.left, dim.right);
}

void TypePrinter::visit(const SequenceType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const PropertyType& type, std::string_view) {
    buffer->append(type.name);
}

void TypePrinter::visit(const ClassType& type, std::string_view) {
    if (options.classesAsLinks)
        buffer->format("{} ", uintptr_t(&type));
    else
        printScope(type.getParentScope());
    buffer->append(type.name);
    if (type.genericClass)
        appendParameters(type.genericParameters, false);
}

void TypePrinter::visit(const CovergroupType& type, std::string_view) {
    if (options.classesAsLinks)
        buffer->format("{} ", uintptr_t(&type));
    if (type.name.empty())
        buffer->append("<unnamed covergroup>");
    else
        buffer->append(type.name);
}

void TypePrinter::visit(const VirtualInterfaceType& type, std::string_view) {
    if (options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        if (!type.isRealIface)
            buffer->append("virtual ");
        buffer->append("interface ");
    }

    buffer->append(type.iface.getDefinition().name);

    SmallVector<const Symbol*> paramSymbols;
    for (auto param : type.iface.body.getParameters()) {
        if (!param->isLocalParam())
            paramSymbols.push_back(&param->symbol);
    }

    if (!paramSymbols.empty())
        appendParameters(paramSymbols, true);

    if (type.modport)
        buffer->format(".{}", type.modport->name);
}

void TypePrinter::visit(const TypeAliasType& type, std::string_view overrideName) {
    std::string downstreamOverrideName;
    if (!overrideName.empty()) {
        downstreamOverrideName = overrideName;
    }
    else if (options.elideScopeNames ||
             options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
        downstreamOverrideName = type.name;
    }
    else {
        std::string path = getLexicalPath(type.getParentScope());
        path.append(type.name);
        downstreamOverrideName = path;
    }

    if (options.skipTypeDefs) {
        if (options.typedefsAsLinks)
            buffer->format("{} ", uintptr_t(&type));
        buffer->append(downstreamOverrideName);
    }
    else {
        type.targetType.getType().visit(*this, downstreamOverrideName);
    }
}

void TypePrinter::visit(const ErrorType&, std::string_view) {
    buffer->append("<error>");
}

void TypePrinter::appendFriendlyMembers(const Scope& scope) {
    buffer->append("{");
    const size_t startSize = buffer->size();
    bool first = true;

    for (auto& field : scope.membersOfType<FieldSymbol>()) {
        const size_t entryStart = buffer->size();
        if (!first)
            buffer->append(", ");

        field.getType().visit(*this, ""sv);
        buffer->format(" {}", field.name);

        if (buffer->size() - startSize > options.friendlyMemberCharLimit) {
            buffer->resize(entryStart);
            if (!first)
                buffer->append(", ");
            buffer->append("...");
            break;
        }
        first = false;
    }
    buffer->append("}");
}

void TypePrinter::appendMembers(const Scope& scope) {
    buffer->append("{");
    for (auto& field : scope.membersOfType<FieldSymbol>()) {
        append(field.getType());
        buffer->format(" {};", field.name);
    }
    buffer->append("}");
}

void TypePrinter::appendParameters(std::span<const Symbol* const> parameters, bool includeNames) {
    buffer->append("#(");
    if (parameters.empty()) {
        buffer->append(")");
        return;
    }

    auto guard = ScopeGuard([savedFlag = std::exchange(options.quoteChar, std::nullopt), this] {
        options.quoteChar = savedFlag;
    });

    for (auto param : parameters) {
        if (includeNames)
            buffer->format("{}=", param->name);

        if (param->kind == SymbolKind::TypeParameter)
            append(param->as<TypeParameterSymbol>().targetType.getType());
        else
            buffer->append(param->as<ParameterSymbol>().getValue().toString());
        buffer->append(",");
    }

    buffer->pop_back();
    buffer->append(")");
}

void TypePrinter::printUnpackedArray(const Type& type) {
    const Type* elemType = &type;
    do {
        elemType = elemType->getArrayElementType();
    } while ((elemType->isUnpackedArray() ||
              elemType->getCanonicalType().kind == SymbolKind::DPIOpenArrayType) &&
             !isPackedOpenArray(*elemType));

    elemType->visit(*this, ""sv);
    buffer->append("$");
    printUnpackedArrayDim(type.getCanonicalType());
}

void TypePrinter::printUnpackedArrayDim(const Type& type) {
    switch (type.kind) {
        case SymbolKind::FixedSizeUnpackedArrayType: {
            auto& at = type.as<FixedSizeUnpackedArrayType>();
            if (!at.range.isDescending() && at.range.left == 0 &&
                options.anonymousTypeStyle == TypePrintingOptions::FriendlyName) {
                buffer->format("[{}]", at.range.right + 1);
            }
            else {
                buffer->format("[{}:{}]", at.range.left, at.range.right);
            }
            break;
        }
        case SymbolKind::DPIOpenArrayType:
            // Packed open array dimensions are printed with the element type.
            if (type.as<DPIOpenArrayType>().isPacked)
                return;
            buffer->append("[]");
            break;
        case SymbolKind::DynamicArrayType:
            buffer->append("[]");
            break;
        case SymbolKind::AssociativeArrayType: {
            auto& at = type.as<AssociativeArrayType>();
            if (!at.indexType) {
                buffer->append("[*]");
            }
            else {
                buffer->append("[");
                at.indexType->visit(*this, ""sv);
                buffer->append("]");
            }
            break;
        }
        case SymbolKind::QueueType: {
            auto& at = type.as<QueueType>();
            if (at.maxBound)
                buffer->format("[$:{}]", at.maxBound);
            else
                buffer->append("[$]");
            break;
        }
        default:
            return;
    }

    // We can only reach this if we know we have an array type.
    printUnpackedArrayDim(type.getArrayElementType()->getCanonicalType());
}

void TypePrinter::printScope(const Scope* scope) {
    if (options.elideScopeNames)
        return;

    buffer->append(getLexicalPath(scope));
}

void TypePrinter::printAKA(const Type& type) {
    // Only print the AKA if the target type has a real name.
    // The typedefs can chain, so we want to walk down the chain
    // and take the last named type we see.
    const Type* target = &type;
    while (target->isAlias()) {
        const Type& newTarget = target->as<TypeAliasType>().targetType.getType();
        if (newTarget.name.empty() && !newTarget.isArray() && !newTarget.isVirtualInterface())
            break;

        target = &newTarget;
    }

    if (target != &type && target->name != type.name) {
        buffer->append(" (aka ");
        maybeAddQuote();
        target->visit(*this, ""sv);
        maybeAddQuote();
        buffer->append(")");
    }
}

TypeArgFormatter::TypeArgFormatter() {
    printer.options.quoteChar = '\'';
    printer.options.elideScopeNames = true;
    printer.options.printAKA = true;
    printer.options.anonymousTypeStyle = TypePrintingOptions::FriendlyName;
}

void TypeArgFormatter::startMessage(const Diagnostic& diag) {
    seenTypes.clear();
    typesToDisambiguate.clear();

    SmallMap<std::string_view, const Type*, 4> typeNames;
    for (auto& arg : diag.args) {
        if (auto customArg = std::get_if<Diagnostic::CustomArgType>(&arg)) {
            if (auto typePtr = std::any_cast<const Type*>(&customArg->second)) {
                auto& type = **typePtr;
                if (type.isAlias()) {
                    auto [it, inserted] = typeNames.emplace(type.name, &type);
                    if (!inserted) {
                        typesToDisambiguate.insert(&type);
                        typesToDisambiguate.insert(it->second);
                    }
                }
            }
        }
    }
}

std::string TypeArgFormatter::format(const std::any& arg) {
    const Type& type = *std::any_cast<const Type*>(arg);
    bool unique = seenTypes.insert(&type).second;
    printer.options.printAKA = unique;
    printer.options.elideScopeNames = !type.isAlias() || !typesToDisambiguate.count(&type);

    printer.clear();
    printer.append(type);
    return printer.toString();
}

} // namespace slang::ast
