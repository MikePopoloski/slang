//------------------------------------------------------------------------------
// pyslang.h
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <fmt/format.h>
#include <iterator>
#include <nanobind/make_iterator.h>
#include <nanobind/nanobind.h>
#include <nanobind/operators.h>
#include <nanobind/stl/detail/nb_dict.h>
#include <nanobind/stl/detail/nb_list.h>
#include <nanobind/stl/detail/nb_set.h>
#include <nanobind/stl/filesystem.h>
#include <nanobind/stl/function.h>
#include <nanobind/stl/optional.h>
#include <nanobind/stl/pair.h>
#include <nanobind/stl/shared_ptr.h>
#include <nanobind/stl/string.h>
#include <nanobind/stl/string_view.h>
#include <nanobind/stl/unique_ptr.h>
#include <nanobind/stl/variant.h>
#include <nanobind/stl/vector.h>
#include <nanobind/trampoline.h>
#include <optional>
#include <span>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <vector>

#include "slang/ast/ASTVisitor.h"
#include "slang/syntax/SyntaxNode.h"
#include "slang/util/BumpAllocator.h"
#include "slang/util/Enum.h"
#include "slang/util/Hash.h"
#include "slang/util/ScopeGuard.h"

#define STRINGIFY(x) #x
#define MACRO_STRINGIFY(x) STRINGIFY(x)

namespace nb = nanobind;
using namespace nanobind::literals;

using namespace slang;
using namespace slang::parsing;
using namespace slang::syntax;
using namespace slang::ast;

// Python keywords, which can't be used as attribute names. Soft keywords like
// "match" are fine and aren't included.
inline constexpr std::string_view pythonKeywords[] = {
    "False", "None",     "True",  "and",    "as",   "assert", "async",  "await",    "break",
    "class", "continue", "def",   "del",    "elif", "else",   "except", "finally",  "for",
    "from",  "global",   "if",    "import", "in",   "is",     "lambda", "nonlocal", "not",
    "or",    "pass",     "raise", "return", "try",  "while",  "with",   "yield",
};

// Converts an enum member name into a valid Python identifier.
inline std::string sanitizeName(const std::string& name) {
    // Keywords get a trailing underscore, e.g. "None" -> "None_".
    for (std::string_view keyword : pythonKeywords) {
        if (name == keyword)
            return name + "_";
    }

    // A leading '$' becomes "s_" ("$bits" -> "s_bits") and any other '$'
    // becomes '_' ("a$b" -> "a_b").
    std::string result;
    result.reserve(name.size() + 1);
    for (size_t i = 0; i < name.size(); i++) {
        if (name[i] != '$')
            result.push_back(name[i]);
        else if (i == 0)
            result.append("s_");
        else
            result.push_back('_');
    }
    return result;
}

#define EXPOSE_ENUM(handle, name)                                              \
    do {                                                                       \
        nb::enum_<name> e(handle, #name);                                      \
        for (auto member : name##_traits::values) {                            \
            std::string nameStr = sanitizeName(std::string(toString(member))); \
            e.value(nameStr.c_str(), member);                                  \
        }                                                                      \
    } while (0)

// Shorthands for common return value policies.
static constexpr auto byref = nb::rv_policy::reference;
static constexpr auto byrefint = nb::rv_policy::reference_internal;

// nanobind only supports a single base class per bound type, so symbols that
// also derive from Scope or ParameterSymbolBase are bound with Symbol (or Type)
// as their base, and the helpers below copy the secondary base's methods onto
// them. These must be kept in sync with the Scope and ParameterSymbolBase bindings.
//
// This means `isinstance(x, Scope)` is False for these classes in Python.
// They're still accepted wherever a Scope is expected via an implicit conversion,
// and `Scope(symbol)` can be called to convert one explicitly.
template<typename Derived, typename... Extra>
void addScopeMethods(nb::class_<Derived, Extra...>& cls) {
    cls.def_prop_ro("compilation",
                    [](const Derived& self) -> decltype(auto) {
                        return self.Scope::getCompilation();
                    })
        .def_prop_ro("defaultNetType",
                     [](const Derived& self) -> decltype(auto) {
                         return self.Scope::getDefaultNetType();
                     })
        .def_prop_ro("timeScale",
                     [](const Derived& self) -> decltype(auto) {
                         return self.Scope::getTimeScale();
                     })
        .def_prop_ro("isProceduralContext",
                     [](const Derived& self) -> decltype(auto) {
                         return self.Scope::isProceduralContext();
                     })
        .def_prop_ro("containingInstance",
                     [](const Derived& self) -> decltype(auto) {
                         return self.Scope::getContainingInstance();
                     })
        .def_prop_ro("compilationUnit",
                     [](const Derived& self) -> decltype(auto) {
                         return self.Scope::getCompilationUnit();
                     })
        .def_prop_ro("isUninstantiated",
                     [](const Derived& self) -> decltype(auto) {
                         return self.Scope::isUninstantiated();
                     })
        .def(
            "find", [](const Derived& self, std::string_view arg) { return self.Scope::find(arg); },
            byrefint)
        .def(
            "lookupName",
            [](const Derived& self, std::string_view arg, LookupLocation location,
               bitmask<LookupFlags> flags) { return self.Scope::lookupName(arg, location, flags); },
            "name"_a, "location"_a = LookupLocation::max, "flags"_a = LookupFlags::None, byrefint)
        .def("__getitem__",
             [](const Derived& self, size_t idx) {
                 auto members = self.Scope::members();
                 members.advance(ptrdiff_t(idx));
                 if (members.begin() == members.end())
                     throw nb::index_error();

                 return nb::cast(&members.front(), byrefint, nb::cast(&self));
             })
        .def("__len__",
             [](const Derived& self) {
                 auto members = self.Scope::members();
                 return std::distance(members.begin(), members.end());
             })
        .def(
            "__iter__",
            [](const Derived& self) {
                auto members = self.Scope::members();
                // The default policy would try to copy each symbol,
                // so return references instead.
                return nb::make_iterator<nb::rv_policy::reference>(nb::type<Derived>(),
                                                                   "ScopeIterator", members.begin(),
                                                                   members.end());
            },
            nb::keep_alive<0, 1>());
}

// Binds a class that also derives from Scope, including the Scope methods.
template<typename Derived, typename Base>
nb::class_<Derived, Base> scopeClass(nb::handle scope, const char* name) {
    nb::class_<Derived, Base> cls(scope, name);
    addScopeMethods(cls);
    return cls;
}

// Adds the ParameterSymbolBase methods to the given class.
template<typename Derived, typename... Extra>
void addParameterBaseMethods(nb::class_<Derived, Extra...>& cls) {
    cls.def_prop_ro("isLocalParam",
                    [](const Derived& self) -> decltype(auto) {
                        return self.ParameterSymbolBase::isLocalParam();
                    })
        .def_prop_ro("isPortParam",
                     [](const Derived& self) -> decltype(auto) {
                         return self.ParameterSymbolBase::isPortParam();
                     })
        .def_prop_ro("isBodyParam", [](const Derived& self) -> decltype(auto) {
            return self.ParameterSymbolBase::isBodyParam();
        });
}

// Binds a class that also derives from ParameterSymbolBase, including its methods.
template<typename Derived, typename Base>
nb::class_<Derived, Base> paramClass(nb::handle scope, const char* name) {
    nb::class_<Derived, Base> cls(scope, name);
    addParameterBaseMethods(cls);
    return cls;
}

namespace nanobind {
namespace detail {

// Returns the PEP 3118 buffer format character for an arithmetic type,
// based on its size and signedness.
template<typename T>
constexpr char buffer_format_char() {
    using U = std::remove_cv_t<T>;
    if constexpr (std::is_same_v<U, bool>) {
        return '?';
    }
    else if constexpr (std::is_floating_point_v<U>) {
        if constexpr (sizeof(U) == 4)
            return 'f';
        else if constexpr (sizeof(U) == 8)
            return 'd';
        else
            return 'g';
    }
    else if constexpr (std::is_integral_v<U>) {
        constexpr bool s = std::is_signed_v<U>;
        if constexpr (sizeof(U) == 1)
            return s ? 'b' : 'B';
        else if constexpr (sizeof(U) == 2)
            return s ? 'h' : 'H';
        else if constexpr (sizeof(U) == 4)
            return s ? 'i' : 'I';
        else if constexpr (sizeof(U) == 8)
            return s ? 'q' : 'Q';
        else
            return '\0';
    }
    else {
        return '\0';
    }
}

// Returns {true, a span referencing the data contained by src} without copying
// or converting the data if possible. Otherwise returns {false, an empty span}.
template<typename T>
    requires std::is_arithmetic_v<T>
std::tuple<bool, std::span<T>> loadSpanFromBuffer(handle src) {
    Py_buffer view;
    int flags = PyBUF_STRIDES | PyBUF_FORMAT;
    if (!std::is_const<T>::value)
        flags |= PyBUF_WRITABLE;
    if (PyObject_GetBuffer(src.ptr(), &view, flags) == 0) {
        auto cleanup = ScopeGuard([&view] { PyBuffer_Release(&view); });
        if (view.ndim == 1 && view.strides[0] == sizeof(T) && view.format &&
            view.format[0] == buffer_format_char<std::remove_cv_t<T>>()) {
            return {true, std::span<T>(static_cast<T*>(view.buf), view.shape[0])};
        }
    }
    else {
        // Clear the buffer error (failure is reported in the return value).
        PyErr_Clear();
    }
    return {false, std::span<T>()};
}
// If T is not a numeric type, the buffer interface cannot be used.
template<typename T>
    requires(!std::is_arithmetic_v<T>)
constexpr std::tuple<bool, std::span<T>> loadSpanFromBuffer(handle) {
    return {false, std::span<T>()};
}

template<typename T>
struct is_span : std::false_type {};
template<typename T>
struct is_span<std::span<T>> : std::true_type {};

// Convert between std::span and a Python buffer or sequence.
template<typename T>
struct type_caster<std::span<T>> {
    using value_type = std::remove_cv_t<T>;
    static_assert(!is_span<value_type>::value, "Nested spans are not supported.");

    using ListCaster = list_caster<std::vector<value_type>, value_type>;

    static constexpr auto Name = const_name("span[") + make_caster<T>::Name + const_name("]");

    // The span points into either the source Python buffer or `listCaster`,
    // both of which live for the duration of the call.
    template<typename T_>
    using Cast = std::span<T>;
    template<typename T_>
    static constexpr bool can_cast() {
        return true;
    }

    bool from_python(handle src, uint32_t flags, cleanup_list* cleanup) noexcept {
        // Attempt to reference a buffer, including np.ndarray and array.arrays.
        bool loaded;
        std::tie(loaded, value) = loadSpanFromBuffer<T>(src);
        if (loaded)
            return true;

        // Otherwise try to convert a sequence. The resulting vector is a copy,
        // so this is only allowed for spans of const elements.
        if constexpr (std::is_const_v<T>) {
            if (listCaster.from_python(src, flags, cleanup)) {
                std::vector<value_type>& v = listCaster.value;
                value = std::span<T>(v.data(), v.size());
                return true;
            }
        }

        return false; // Python type cannot be loaded into a span.
    }

    // Elements are always converted as lvalues, since the span doesn't own them;
    // otherwise nanobind would move out of each one.
    static handle from_cpp(std::span<T> src, rv_policy policy, cleanup_list* cleanup) noexcept {
        object result = steal(PyList_New(Py_ssize_t(src.size())));
        if (!result.is_valid())
            return {};

        Py_ssize_t index = 0;
        for (T& value : src) {
            handle h = make_caster<T>::from_cpp(value, policy, cleanup);
            if (!h.is_valid())
                return {};

            NB_LIST_SET_ITEM(result.ptr(), index++, h.ptr());
        }

        return result.release();
    }

    explicit operator std::span<T>() { return value; }

private:
    ListCaster listCaster;
    std::span<T> value;
};

// Convert between flat_hash_map and python dict.
template<typename Key, typename Value, typename Hash, typename Equal, typename Alloc>
struct type_caster<flat_hash_map<Key, Value, Hash, Equal, Alloc>>
    : dict_caster<flat_hash_map<Key, Value, Hash, Equal, Alloc>, Key, Value> {};

// Convert between flat_hash_set and python set.
template<typename Key, typename Hash, typename Equal, typename Alloc>
struct type_caster<flat_hash_set<Key, Hash, Equal, Alloc>>
    : set_caster<flat_hash_set<Key, Hash, Equal, Alloc>, Key> {};

template<typename Type>
struct type_caster<not_null<Type>> {
    using Caster = make_caster<Type>;

    static constexpr auto Name = Caster::Name;
    template<typename T_>
    using Cast = not_null<Type>;
    template<typename T_>
    static constexpr bool can_cast() {
        return true;
    }

    bool from_python(handle src, uint32_t flags, cleanup_list* cleanup) noexcept {
        return caster.from_python(src, flags, cleanup);
    }

    static handle from_cpp(const not_null<Type>& src, rv_policy policy,
                           cleanup_list* cleanup) noexcept {
        return Caster::from_cpp(src.get(), policy, cleanup);
    }

    explicit operator not_null<Type>() { return not_null<Type>(caster.operator cast_t<Type>()); }

private:
    Caster caster;
};

template<typename Type>
struct type_caster<bitmask<Type>> {
    using Caster = make_caster<Type>;

    static constexpr auto Name = Caster::Name;
    template<typename T_>
    using Cast = bitmask<Type>;
    template<typename T_>
    static constexpr bool can_cast() {
        return true;
    }

    bool from_python(handle src, uint32_t flags, cleanup_list* cleanup) noexcept {
        return caster.from_python(src, flags, cleanup);
    }

    static handle from_cpp(const bitmask<Type>& src, rv_policy policy,
                           cleanup_list* cleanup) noexcept {
        Type tmp = static_cast<Type>(src.bits());
        return Caster::from_cpp(tmp, policy, cleanup);
    }

    explicit operator bitmask<Type>() { return bitmask<Type>(caster.operator cast_t<Type>()); }

private:
    Caster caster;
};

// Common base for SyntaxList<T>/SeparatedSyntaxList<T>/TokenList type casters.
// Derived must provide:
//   static constexpr auto Name = const_name("...");
//   static bool loadElement(handle item, std::vector<Element>& storage);
//   static void appendCast(list& result, const ListType& src);
template<typename Derived, typename ListType, typename Element>
struct syntax_list_caster_base {
    using Value = ListType;
    template<typename T_>
    using Cast = movable_cast_t<T_>;
    template<typename T_>
    static constexpr bool can_cast() {
        return true;
    }

    bool from_python(handle src, uint32_t, cleanup_list*) noexcept {
        if (!PySequence_Check(src.ptr()))
            return false;

        Py_ssize_t n = PySequence_Size(src.ptr());
        if (n < 0) {
            PyErr_Clear();
            return false;
        }

        std::vector<Element> vec;
        vec.reserve(static_cast<size_t>(n));
        for (Py_ssize_t i = 0; i < n; ++i) {
            object item = steal(PySequence_GetItem(src.ptr(), i));
            if (!item.is_valid()) {
                PyErr_Clear();
                return false;
            }
            if (!Derived::loadElement(item, vec))
                return false;
        }

        value = ListType(alloc, vec);
        return true;
    }

    static handle from_cpp(const ListType& src, rv_policy, cleanup_list*) noexcept {
        list result;
        Derived::appendCast(result, src);
        return result.release();
    }

    static handle from_cpp(const ListType* src, rv_policy policy, cleanup_list* cleanup) noexcept {
        if (!src)
            return none().release();
        return from_cpp(*src, policy, cleanup);
    }

    explicit operator ListType*() { return &value; }
    explicit operator ListType&() { return value; }
    explicit operator ListType&&() { return static_cast<ListType&&>(value); }

protected:
    // Storage for the list, which needs to live for the duration of the call.
    slang::BumpAllocator alloc;
    ListType value{};
};

template<typename T>
struct type_caster<SyntaxList<T>>
    : syntax_list_caster_base<type_caster<SyntaxList<T>>, SyntaxList<T>, T*> {
    static constexpr auto Name = const_name("SyntaxList");

    static bool loadElement(handle item, std::vector<T*>& storage) {
        T* out = nullptr;
        if (!try_cast<T*>(item, out))
            return false;
        storage.push_back(out);
        return true;
    }

    static void appendCast(list& result, const SyntaxList<T>& src) {
        for (T* item : src) {
            result.append(
                steal(type_caster<SyntaxNode>::from_cpp(item, rv_policy::reference, nullptr)));
        }
    }
};

template<typename T>
struct type_caster<SeparatedSyntaxList<T>>
    : syntax_list_caster_base<type_caster<SeparatedSyntaxList<T>>, SeparatedSyntaxList<T>,
                              TokenOrSyntax> {
    static constexpr auto Name = const_name("SeparatedSyntaxList");

    static bool loadElement(handle item, std::vector<TokenOrSyntax>& storage) {
        if (isinstance<Token>(item)) {
            Token tok;
            if (!try_cast<Token>(item, tok))
                return false;
            storage.push_back(tok);
            return true;
        }

        T* out = nullptr;
        if (!try_cast<T*>(item, out))
            return false;
        storage.push_back(out);
        return true;
    }

    static void appendCast(list& result, const SeparatedSyntaxList<T>& src) {
        for (size_t i = 0, count = src.getChildCount(); i < count; ++i) {
            auto ele = src.getChild(i);
            if (ele.isToken()) {
                result.append(
                    steal(type_caster<Token>::from_cpp(ele.token(), rv_policy::copy, nullptr)));
            }
            else if (ele.node()) {
                result.append(steal(
                    type_caster<SyntaxNode>::from_cpp(ele.node(), rv_policy::reference, nullptr)));
            }
        }
    }
};

template<>
struct type_caster<TokenList> : syntax_list_caster_base<type_caster<TokenList>, TokenList, Token> {
    static constexpr auto Name = const_name("TokenList");

    static bool loadElement(handle item, std::vector<Token>& storage) {
        if (!isinstance<Token>(item))
            return false;
        Token tok;
        if (!try_cast<Token>(item, tok))
            return false;
        storage.push_back(tok);
        return true;
    }

    static void appendCast(list& result, const TokenList& src) {
        for (auto t : src) {
            result.append(steal(type_caster<Token>::from_cpp(t, rv_policy::copy, nullptr)));
        }
    }
};

// nanobind fails the conversion if a type_hook returns a type that isn't
// registered, so fall back to the given base type in that case.
inline const std::type_info* registeredOr(const std::type_info* concrete,
                                          const std::type_info* fallback) noexcept {
    if (concrete && NB_CALL(nb_type_lookup)(NB_CTX, concrete))
        return concrete;
    return fallback;
}

// Downcast SyntaxNode -> concrete syntax type using its runtime `kind`.
template<typename T>
struct type_hook<T, std::enable_if_t<std::is_base_of_v<SyntaxNode, T>, int>> {
    static const std::type_info* get(const T* src) {
        if (!src)
            return &typeid(T);
        return registeredOr(typeFromSyntaxKind(src->kind), &typeid(SyntaxNode));
    }
};

template<typename T>
using CanDowncast =
    std::enable_if_t<std::is_base_of_v<Symbol, T> || std::is_base_of_v<Statement, T> ||
                         std::is_base_of_v<Expression, T> || std::is_base_of_v<TimingControl, T> ||
                         std::is_base_of_v<Constraint, T> || std::is_base_of_v<AssertionExpr, T> ||
                         std::is_base_of_v<BinsSelectExpr, T> || std::is_base_of_v<Pattern, T>,
                     int>;

// Downcast Symbol/Statement/Expression/etc. via the slang visitor mechanism.
template<typename T>
struct type_hook<T, CanDowncast<T>> {
    struct DowncastVisitor {
        template<typename U>
        const std::type_info* visit(const U&) {
            return &typeid(U);
        }
    };

    static const std::type_info* get(const T* src) {
        if (!src)
            return &typeid(T);
        DowncastVisitor visitor;
        return registeredOr(src->visit(visitor), &typeid(T));
    }
};

template<>
struct type_hook<RandSequenceStatement::ProdBase> {
    static const std::type_info* get(const RandSequenceStatement::ProdBase* src) {
        if (!src)
            return &typeid(RandSequenceStatement::ProdBase);

        const std::type_info* type = &typeid(RandSequenceStatement::ProdBase);
        switch (src->kind) {
#define CASE(x, y)                                \
    case RandSequenceStatement::ProdKind::x:      \
        type = &typeid(RandSequenceStatement::y); \
        break

            CASE(Item, ProdItem);
            CASE(CodeBlock, CodeBlockProd);
            CASE(IfElse, IfElseProd);
            CASE(Repeat, RepeatProd);
            CASE(Case, CaseProd);
#undef CASE
        }

        // ProdBase is the only base of each of these, so no pointer adjustment is needed.
        return registeredOr(type, &typeid(RandSequenceStatement::ProdBase));
    }
};

// ParameterSymbolBase can't be downcast here, since it isn't at offset zero in
// the concrete symbol and a type_hook can't adjust the pointer. Bindings should
// return the parameter's `symbol` member instead, which can be downcast.
template<>
struct type_hook<ParameterSymbolBase> {
    static const std::type_info* get(const ParameterSymbolBase*) {
        return &typeid(ParameterSymbolBase);
    }
};

} // namespace detail
} // namespace nanobind
