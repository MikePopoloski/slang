//------------------------------------------------------------------------------
//! @file TidyConfigParser.h
//! @brief Parser of the TOML config file for the slang-tidy tool
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "TidyConfig.h"
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "slang/diagnostics/Diagnostics.h"

/// Parses a slang-tidy TOML configuration:
///
///     checks = ["-*", "synthesis-*", "style-always-ff-blocking=error"]
///
///     [config]
///     clkName = "clk_i"
///     inputPortSuffix = ["_i"]
///
/// The rules in `checks` are applied in order on top of the default configuration and the
/// values in `[config]` replace the defaults. Errors and warnings are collected rather than
/// printed, each prefixed with its location in the file.
class TidyConfigParser {
public:
    /// The name of the config file slang-tidy looks for.
    static constexpr std::string_view ConfigFileName = ".slang-tidy.toml";

    /// The name of the config file in the legacy format.
    static constexpr std::string_view LegacyConfigFileName = ".slang-tidy";

    /// Parses the config file at path.
    explicit TidyConfigParser(const std::filesystem::path& path);

    /// Parses config, the contents of a config file. sourceName is used in messages.
    explicit TidyConfigParser(std::string_view config, std::string_view sourceName = "raw-string");

    /// Parses config, the contents of a config file.
    explicit TidyConfigParser(const std::string& config) :
        TidyConfigParser(std::string_view(config)) {}

    [[nodiscard]] const TidyConfig& getConfig() const { return config; }

    /// The errors found while parsing. The config is not usable when there are any.
    [[nodiscard]] const std::vector<std::string>& getErrors() const { return errors; }

    /// The warnings found while parsing.
    [[nodiscard]] const std::vector<std::string>& getWarnings() const { return warnings; }

    /// Translate from config file name format (lower case with hyphens) to the registered name
    /// format (camel case).
    static std::string unformatCheckName(const std::string& name);

    /// The name format of the checks provided by the user is this-is-my-check but the registered
    /// names in the TidyFactory are ThisIsMyCheck. This function returns the registered name the
    /// one provided by the user refers to, or an empty string if there's none. Names are compared
    /// ignoring case and hyphens, so acronyms can be written either as one word
    /// (always-ff-blocking) or, as in older versions, letter by letter (always-f-f-blocking).
    /// The latter is deprecated, see isDeprecatedCheckName.
    static std::string resolveCheckName(const std::string& checkName);

    /// Returns the severity called name (ignored, note, warning, error or fatal), if any.
    static std::optional<slang::DiagnosticSeverity> parseSeverity(std::string_view name);

    /// Returns the name of a severity as written in the config file.
    static std::string_view severityName(slang::DiagnosticSeverity severity);

    /// Returns whether path is in the legacy config format: any file whose name doesn't end in
    /// .toml.
    static bool isLegacyConfigFile(const std::filesystem::path& path);

    /// Returns the legacy config file that is ignored because configFile, a .slang-tidy.toml,
    /// is next to it, if there is one.
    static std::optional<std::filesystem::path> ignoredLegacyConfigFile(
        const std::filesystem::path& configFile);

    /// Returns where the TOML conversion of legacyFile should be written: .slang-tidy becomes
    /// .slang-tidy.toml and any other file gets the .toml extension.
    static std::filesystem::path convertedConfigFile(const std::filesystem::path& legacyFile);

    /// Returns whether checkName, a spelling of the check registered as registeredName, is the
    /// deprecated one that spells acronyms letter by letter (always-f-f-blocking).
    static bool isDeprecatedCheckName(std::string_view checkName,
                                      const std::string& registeredName);

    /// Searches for a config file from dir up to the root. In each directory .slang-tidy.toml
    /// is preferred over the legacy .slang-tidy.
    static std::optional<std::filesystem::path> findConfigFile(const std::filesystem::path& dir);

private:
    TidyConfig config;
    std::vector<std::string> errors;
    std::vector<std::string> warnings;

    void parse(std::string_view config, std::string_view sourceName);

    template<typename TNode>
    void addError(const TNode& node, std::string_view msg);

    template<typename TNode>
    void addWarning(const TNode& node, std::string_view msg);

    /// Applies a rule of the checks array, e.g. "-*", "style-*=error" or "style-no-case-x".
    template<typename TNode>
    void applyCheckRule(const TNode& node, std::string_view rule);

    /// Sets the check config called name to the value of node.
    template<typename TNode>
    void setCheckConfig(const std::string& name, const TNode& node);
};
