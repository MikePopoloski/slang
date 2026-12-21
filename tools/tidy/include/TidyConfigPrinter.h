//------------------------------------------------------------------------------
//! @file TidyConfigPrinter.h
//! @brief Configuration file printing
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "TidyConfigParser.h"
#include <algorithm>
#include <fmt/format.h>
#include <string>
#include <string_view>
#include <vector>

struct TidyConfigPrinter {

    static std::string toLower(const std::string_view input) {
        std::string result(input);
        std::transform(result.begin(), result.end(), result.begin(),
                       [](unsigned char c) { return std::tolower(c); });
        return result;
    }

    /// Formats str as a TOML string. Strings with backslashes, such as regexes, are printed as
    /// literal strings ('...') when possible so they appear as written, without escapes.
    static std::string tomlString(std::string_view str) {
        bool literal = str.find('\\') != std::string_view::npos &&
                       std::none_of(str.begin(), str.end(), [](unsigned char c) {
                           return c == '\'' || c < 0x20 || c == 0x7f;
                       });
        if (literal)
            return fmt::format("'{}'", str);

        std::string result = "\"";
        for (unsigned char c : str) {
            switch (c) {
                case '"':
                    result += "\\\"";
                    break;
                case '\\':
                    result += "\\\\";
                    break;
                case '\n':
                    result += "\\n";
                    break;
                case '\t':
                    result += "\\t";
                    break;
                case '\r':
                    result += "\\r";
                    break;
                default:
                    if (c < 0x20 || c == 0x7f)
                        result += fmt::format("\\u{:04X}", c);
                    else
                        result += static_cast<char>(c);
            }
        }
        return result + "\"";
    }

    static std::string tomlValue(const std::string& value) { return tomlString(value); }

    static std::string tomlValue(bool value) { return value ? "true" : "false"; }

    static std::string tomlValue(const std::vector<std::string>& value) {
        std::vector<std::string> items;
        for (auto& item : value)
            items.push_back(tomlString(item));
        return fmt::format("[{}]", fmt::join(items, ", "));
    }

    /// Prints tidyConfig as a TOML config file. The checks array holds the rules that were
    /// applied to tidyConfig, in order, so a converted config keeps its meaning: a config that
    /// starts with "-*" still disables the checks added in later versions. The check configs set
    /// by the config file are printed as values and the others as comments with their default.
    static std::string dumpConfig(TidyConfig const& tidyConfig) {
        std::string result = "# Rules applied in order on top of the default checks, see "
                             "slang-tidy --print-descriptions\n";
        const auto& rules = tidyConfig.getCheckRules();
        if (rules.empty()) {
            result += "checks = []\n";
        }
        else {
            result += "checks = [\n";
            for (const auto& rule : rules)
                result += fmt::format("    {},\n", tomlString(rule));
            result += "]\n";
        }

        result += "\n# The values commented out are the defaults\n[config]\n";
        tidyConfig.forEachCheckConfig([&](std::string_view name, const auto& value) {
            result += fmt::format("{}{} = {}\n", tidyConfig.isCheckConfigSet(name) ? "" : "# ",
                                  name, tomlValue(value));
        });

        return result;
    }
};
