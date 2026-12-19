// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "TidyConfigParser.h"

#include "TidyFactory.h"
#include "fmt/format.h"
#include <algorithm>
#include <cctype>
#include <toml++/toml.h>

#include "slang/util/OS.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"

namespace fs = std::filesystem;

namespace {

template<typename T>
struct is_vector : std::false_type {};

template<typename T>
struct is_vector<std::vector<T>> : std::true_type {};

template<typename T>
inline constexpr bool is_vector_v = is_vector<T>::value;

template<typename TNode>
std::string formatMessage(const TNode& node, std::string_view kind, std::string_view msg) {
    auto& source = node.source();
    return fmt::format("{}:{}:{}: {}: {}", source.path ? *source.path : std::string("<unknown>"),
                       source.begin.line, source.begin.column, kind, msg);
}

std::string_view trim(std::string_view str) {
    while (!str.empty() && std::isspace(static_cast<unsigned char>(str.front())))
        str.remove_prefix(1);
    while (!str.empty() && std::isspace(static_cast<unsigned char>(str.back())))
        str.remove_suffix(1);
    return str;
}

std::string toLower(std::string_view str) {
    std::string result(str);
    std::transform(result.begin(), result.end(), result.begin(),
                   [](unsigned char c) { return static_cast<char>(std::tolower(c)); });
    return result;
}

} // namespace

TidyConfigParser::TidyConfigParser(const fs::path& path) {
    slang::SmallVector<char> contents;
    if (auto ec = slang::OS::readFile(path, contents)) {
        errors.push_back(fmt::format("{}: error: cannot read the config file: {}",
                                     slang::getU8Str(path), ec.message()));
        return;
    }
    // readFile adds a null terminator
    std::string_view text(contents.data(), contents.size());
    if (!text.empty() && text.back() == '\0')
        text.remove_suffix(1);
    parse(text, slang::getU8Str(path));
}

TidyConfigParser::TidyConfigParser(std::string_view config, std::string_view sourceName) {
    parse(config, sourceName);
}

template<typename TNode>
void TidyConfigParser::addError(const TNode& node, std::string_view msg) {
    errors.push_back(formatMessage(node, "error", msg));
}

template<typename TNode>
void TidyConfigParser::addWarning(const TNode& node, std::string_view msg) {
    warnings.push_back(formatMessage(node, "warning", msg));
}

void TidyConfigParser::parse(std::string_view contents, std::string_view sourceName) {
    toml::table root;
#if TOML_EXCEPTIONS
    try {
        root = toml::parse(contents, sourceName);
    }
    catch (const toml::parse_error& e) {
        addError(e, e.description());
        return;
    }
#else
    auto parsed = toml::parse(contents, sourceName);
    if (!parsed) {
        addError(parsed.error(), parsed.error().description());
        return;
    }
    root = std::move(parsed).table();
#endif

    for (auto&& [key, node] : root) {
        if (key != "checks" && key != "config")
            addError(key,
                     fmt::format("unknown key '{}', expected 'checks' or 'config'", key.str()));
    }

    if (auto checksNode = root.get("checks")) {
        auto checks = checksNode->as_array();
        if (auto str = checksNode->as_string()) {
            // A single string is accepted as an array of one rule, as in [config].
            applyCheckRule(*checksNode, str->get());
        }
        else if (!checks) {
            addError(*checksNode, "'checks' must be a string or an array of strings");
        }
        else {
            for (auto&& rule : *checks) {
                if (auto str = rule.as_string())
                    applyCheckRule(rule, str->get());
                else
                    addError(rule, "'checks' must be a string or an array of strings");
            }
        }
    }

    if (auto configNode = root.get("config")) {
        auto table = configNode->as_table();
        if (!table) {
            addError(*configNode, "'config' must be a table");
            return;
        }
        for (auto&& [key, value] : *table) {
            if (key == "checks") {
                addError(key, "'checks' is inside [config]: move it above the [config] header, "
                              "keys after a table header belong to that table");
                continue;
            }
            setCheckConfig(std::string(key.str()), value);
        }
    }
}

template<typename TNode>
void TidyConfigParser::applyCheckRule(const TNode& node, std::string_view fullRule) {
    auto rule = trim(fullRule);

    std::optional<slang::DiagnosticSeverity> severity;
    if (auto eq = rule.find('='); eq != std::string_view::npos) {
        auto severityStr = trim(rule.substr(eq + 1));
        if (severityStr.empty()) {
            addError(node, fmt::format("missing severity after '=' in '{}', expected ignored, "
                                       "note, warning, error or fatal",
                                       fullRule));
            return;
        }
        severity = parseSeverity(severityStr);
        if (!severity) {
            addError(node, fmt::format("invalid severity '{}' in '{}', expected ignored, note, "
                                       "warning, error or fatal",
                                       severityStr, fullRule));
            return;
        }
        rule = trim(rule.substr(0, eq));
    }

    auto status = TidyConfig::CheckStatus::ENABLED;
    if (!rule.empty() && rule.front() == '-') {
        status = TidyConfig::CheckStatus::DISABLED;
        rule.remove_prefix(1);
    }

    if (rule == "*") {
        if (severity) {
            addError(node, fmt::format("'{}': a severity can only be set on a group or a check, "
                                       "e.g. 'synthesis-*=error'",
                                       fullRule));
            return;
        }
        config.toggleAl(status);
        return;
    }

    auto hyphen = rule.find('-');
    if (rule.empty() || hyphen == std::string_view::npos || hyphen == 0) {
        addError(node, fmt::format("invalid rule '{}', expected '*', '<group>-*' or "
                                   "'<group>-<check>', optionally prefixed by '-' and followed "
                                   "by '=<severity>'",
                                   fullRule));
        return;
    }

    auto groupName = std::string(rule.substr(0, hyphen));
    auto checkName = std::string(rule.substr(hyphen + 1));
    auto kind = slang::tidyKindFromStr(groupName);
    if (!kind) {
        addError(node, fmt::format("group '{}' does not exist", groupName));
        return;
    }

    if (checkName == "*") {
        config.toggleGroup(*kind, status, severity);
        return;
    }

    if (checkName.empty()) {
        addWarning(node, fmt::format("empty check name in group {0}, you can toggle the whole "
                                     "group with {0}-*",
                                     groupName));
        return;
    }

    auto name = resolveCheckName(checkName);
    if (name.empty() || !config.toggleCheck(*kind, name, status, severity)) {
        addWarning(node,
                   fmt::format("check name {} does not exist in group {}", checkName, groupName));
        return;
    }

    if (isDeprecatedCheckName(checkName, name)) {
        addWarning(node, fmt::format("check name {0}-{1} is deprecated, use {0}-{2} instead",
                                     groupName, checkName, unformatCheckName(name)));
    }
}

template<typename TNode>
void TidyConfigParser::setCheckConfig(const std::string& name, const TNode& node) {
    // Regexes are validated before they are stored, so an invalid one is reported here
    // rather than thrown when the patterns are compiled.
    auto isRegex = name.ends_with("RegexString");
    auto checkRegex = [&](const auto& strNode, const std::string& str) {
        if (!isRegex)
            return true;
        boost::regex re(str, boost::regex::no_except);
        if (re.status() != 0) {
            addError(strNode, fmt::format("invalid regex '{}' for '{}'", str, name));
            return false;
        }
        return true;
    };

    bool found = config.visitConfig(name, [&](auto& value) {
        using T = std::remove_cvref_t<decltype(value)>;
        if constexpr (std::is_same_v<T, bool>) {
            if (auto b = node.as_boolean())
                value = b->get();
            else
                addError(node, fmt::format("'{}' must be a boolean (true or false)", name));
        }
        else if constexpr (std::is_same_v<T, std::string>) {
            if (auto str = node.as_string()) {
                if (checkRegex(node, str->get()))
                    value = str->get();
            }
            else {
                addError(node, fmt::format("'{}' must be a string", name));
            }
        }
        else if constexpr (is_vector_v<T>) {
            // A single string is accepted as a list of one element.
            if (auto str = node.as_string()) {
                value = {str->get()};
                return;
            }
            auto arr = node.as_array();
            if (!arr) {
                addError(node, fmt::format("'{}' must be a string or an array of strings", name));
                return;
            }
            T result;
            for (auto&& elem : *arr) {
                if (auto str = elem.as_string()) {
                    result.push_back(str->get());
                }
                else {
                    addError(elem,
                             fmt::format("'{}' must be a string or an array of strings", name));
                    return;
                }
            }
            value = std::move(result);
        }
        else {
            static_assert(!sizeof(T), "unhandled check config type");
        }
    });

    if (!found)
        addWarning(node, fmt::format("unknown config '{}'", name));
}

std::optional<slang::DiagnosticSeverity> TidyConfigParser::parseSeverity(std::string_view name) {
    using slang::DiagnosticSeverity;
    if (name == "ignored")
        return DiagnosticSeverity::Ignored;
    if (name == "note")
        return DiagnosticSeverity::Note;
    if (name == "warning")
        return DiagnosticSeverity::Warning;
    if (name == "error")
        return DiagnosticSeverity::Error;
    if (name == "fatal")
        return DiagnosticSeverity::Fatal;
    return std::nullopt;
}

std::string_view TidyConfigParser::severityName(slang::DiagnosticSeverity severity) {
    using slang::DiagnosticSeverity;
    switch (severity) {
        case DiagnosticSeverity::Ignored:
            return "ignored";
        case DiagnosticSeverity::Note:
            return "note";
        case DiagnosticSeverity::Warning:
            return "warning";
        case DiagnosticSeverity::Error:
            return "error";
        case DiagnosticSeverity::Fatal:
            return "fatal";
    }
    SLANG_UNREACHABLE;
}

bool TidyConfigParser::isLegacyConfigFile(const fs::path& path) {
    return path.extension() != ".toml";
}

std::optional<fs::path> TidyConfigParser::findConfigFile(const fs::path& dir) {
    std::error_code ec;
    auto current = fs::absolute(dir, ec);
    if (ec)
        current = dir;

    while (true) {
        for (auto name : {ConfigFileName, LegacyConfigFileName}) {
            auto candidate = current / name;
            if (fs::is_regular_file(candidate, ec))
                return candidate;
        }
        auto parent = current.parent_path();
        if (parent == current || parent.empty())
            return std::nullopt;
        current = parent;
    }
}

std::optional<fs::path> TidyConfigParser::ignoredLegacyConfigFile(const fs::path& configFile) {
    if (configFile.filename() != ConfigFileName)
        return std::nullopt;
    auto legacy = configFile.parent_path() / LegacyConfigFileName;
    std::error_code ec;
    if (fs::is_regular_file(legacy, ec))
        return legacy;
    return std::nullopt;
}

fs::path TidyConfigParser::convertedConfigFile(const fs::path& legacyFile) {
    // .slang-tidy has no extension, so it becomes .slang-tidy.toml.
    return fs::path(legacyFile).replace_extension(".toml");
}

bool TidyConfigParser::isDeprecatedCheckName(std::string_view checkName,
                                             const std::string& registeredName) {
    // Older versions only accepted acronyms spelled letter by letter, with a word for each
    // capital letter: AlwaysFFBlocking was always-f-f-blocking.
    std::string letterByLetter;
    for (char ch : registeredName) {
        if (std::isupper(static_cast<unsigned char>(ch))) {
            if (!letterByLetter.empty())
                letterByLetter += '-';
            letterByLetter += static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
        }
        else {
            letterByLetter += ch;
        }
    }
    auto lower = toLower(checkName);
    return lower == letterByLetter && lower != unformatCheckName(registeredName);
}

std::string TidyConfigParser::resolveCheckName(const std::string& checkName) {
    auto normalize = [](const std::string& name) {
        std::string result;
        for (char ch : name) {
            if (ch != '-')
                result += static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
        }
        return result;
    };

    auto key = normalize(checkName);
    for (const auto& name : Registry::getRegisteredChecks()) {
        if (normalize(name) == key)
            return name;
    }
    return "";
}

std::string TidyConfigParser::unformatCheckName(const std::string& name) {
    std::string result;

    for (size_t i = 0; i < name.size(); i++) {
        char ch = name[i];
        if (std::isupper(static_cast<unsigned char>(ch))) {
            // Start a new word at each capital letter, except inside an acronym:
            // AlwaysFFBlocking is always-ff-blocking and OnlyANSIPortDecl is
            // only-ansi-port-decl.
            bool prevUpper = i > 0 && std::isupper(static_cast<unsigned char>(name[i - 1]));
            bool nextLower = i + 1 < name.size() &&
                             std::islower(static_cast<unsigned char>(name[i + 1]));
            if (!result.empty() && (!prevUpper || nextLower))
                result += '-';
            result += static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
        }
        else {
            result += ch;
        }
    }

    return result;
}
