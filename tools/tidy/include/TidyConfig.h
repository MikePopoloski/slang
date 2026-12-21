//------------------------------------------------------------------------------
//! @file TidyConfig.h
//! @brief Configuration of the tidy tool
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "TidyKind.h"
#include <algorithm>
#include <boost_regex.hpp>
#include <filesystem>
#include <fmt/format.h>
#include <fmt/ranges.h>
#include <slang/util/TypeTraits.h>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "slang/diagnostics/Diagnostics.h"

class TidyConfig {
    friend class TidyConfigParser;
    friend class LegacyTidyConfigParser;

public:
    /// Configuration values across all checks.
    struct CheckConfigs {
        std::string clkName;
        std::string clkNameRegexString;
        boost::regex clkNameRegexPattern;
        std::string resetName;
        bool resetIsActiveHigh;
        std::vector<std::string> inputPortSuffix;
        std::vector<std::string> outputPortSuffix;
        std::vector<std::string> inoutPortSuffix;
        std::string moduleInstantiationPrefix;
        std::vector<std::string> inputPortPrefix;
        std::vector<std::string> outputPortPrefix;
        std::vector<std::string> inoutPortPrefix;
        bool allowNestedAnon;
        std::string covergroupRegexString;
        boost::regex covergroupRegexPattern;
        std::string coverpointRegexString;
        boost::regex coverpointRegexPattern;
        std::string crossRegexString;
        boost::regex crossRegexPattern;
        std::string enumRegexString;
        boost::regex enumRegexPattern;
        std::string structRegexString;
        boost::regex structRegexPattern;
        std::string unionRegexString;
        boost::regex unionRegexPattern;
        std::string typedefRegexString;
        boost::regex typedefRegexPattern;
    };

    /// Default TidyConfig constructor which will set the default check's configuration values
    TidyConfig();

    /// Returns whether a check is enabled or not
    [[nodiscard]] bool isCheckEnabled(slang::TidyKind kind, const std::string& checkName) const;

    /// Returns the user-specified severity of the check
    [[nodiscard]] auto getCheckSeverity(slang::TidyKind kind, const std::string& checkName) const
        -> std::optional<slang::DiagnosticSeverity>;

    /// Returns the check config object
    inline const CheckConfigs& getCheckConfigs() const { return checkConfigs; }

    /// Returns the check config object
    inline CheckConfigs& getCheckConfigs() { return checkConfigs; }

    // Returns a vector containing the file names that won't be checked by slang-tidy
    inline const std::vector<std::string>& getSkipFiles() const { return skipFiles; }

    // Returns a vector containing the paths names that won't be checked by slang-tidy
    inline const std::vector<std::string>& getSkipPaths() const { return skipPaths; }

    // Adds a new file into the list of skipped files
    void addSkipFile(const std::string& path);
    void addSkipFile(const std::vector<std::string>& paths);

    // Adds a new path into the list of skipped paths
    void addSkipPath(const std::string& path);
    void addSkipPath(const std::vector<std::string>& paths);

    // Returns true if the given file is located within one of the skipped paths
    bool isInSkippedPath(const std::filesystem::path& file) const;

    // Converts a user provided skip path into the canonical form used for matching
    static std::filesystem::path canonicalizeSkipPath(const std::string& path);

    /// Calls visit(name, value) for each check config, in the order they are documented.
    template<typename Visitor>
    void forEachCheckConfig(Visitor&& visit) const {
        forEachCheckConfigImpl(*this, visit);
    }

    /// The rules that enabled or disabled checks on top of the defaults, in the order they were
    /// applied and in the form of the checks array of the config file, e.g. "-*" or
    /// "style-no-case-x=error".
    [[nodiscard]] const std::vector<std::string>& getCheckRules() const { return checkRules; }

    /// Returns whether the check config called name was set by the config file, as opposed to
    /// keeping its default value.
    [[nodiscard]] bool isCheckConfigSet(std::string_view name) const {
        return std::ranges::find(setCheckConfigs, name) != setCheckConfigs.end();
    }

private:
    /// Possible status of the checks.
    enum class CheckStatus { ENABLED, DISABLED };

    /// Configuration for each check.
    struct CheckOptions {

        // Whether the check is enabled or disabled.
        CheckStatus status{CheckStatus::ENABLED};

        // Whether there is a user-specified severity.
        std::optional<slang::DiagnosticSeverity> severity;
    };

    CheckConfigs checkConfigs;

    std::unordered_map<slang::TidyKind, std::unordered_map<std::string, CheckOptions>> checkKinds;

    // List of files that won't be checked by slang-tidy
    std::vector<std::string> skipFiles;

    // List of paths that won't be checked by slang-tidy
    std::vector<std::string> skipPaths;

    // The rules applied by toggleAl, toggleGroup and toggleCheck, see getCheckRules
    std::vector<std::string> checkRules;

    // The names of the check configs set with visitConfig
    std::vector<std::string> setCheckConfigs;

    /// Records a rule of the checks array, see getCheckRules
    void addCheckRule(std::string_view target, CheckStatus status,
                      std::optional<slang::DiagnosticSeverity> severity);

    /// Enables or disables all the implemented checks based on status, and clears their
    /// severities
    void toggleAl(CheckStatus status);

    /// Enables or disables all the checks implemented in the TidyKind provided based on status
    void toggleGroup(slang::TidyKind kind, CheckStatus status,
                     std::optional<slang::DiagnosticSeverity> severity);

    /// Disables or enables a particular check implemented in the TidyKind provided based on status.
    /// It will return false if the check do not exist.
    [[nodiscard]] bool toggleCheck(slang::TidyKind kind, const std::string& checkName,
                                   CheckStatus status,
                                   std::optional<slang::DiagnosticSeverity> severity);

    /// Calls visit(value) with the check config called configName. Returns false if there is no
    /// config with that name.
    template<typename Visitor>
    bool visitConfig(std::string_view configName, Visitor&& visit) {
        bool found = false;
        forEachCheckConfigImpl(*this, [&](std::string_view name, auto& value) {
            if (!found && name == configName) {
                found = true;
                visit(value);
            }
        });
        if (found) {
            compileRegexPatterns();
            if (!isCheckConfigSet(configName))
                setCheckConfigs.emplace_back(configName);
        }
        return found;
    }

    /// Compiles the regex patterns from their strings.
    void compileRegexPatterns();

    template<typename Self, typename Visitor>
    static void forEachCheckConfigImpl(Self& self, Visitor&& visit) {
        auto& c = self.checkConfigs;
        visit("clkName", c.clkName);
        visit("resetName", c.resetName);
        visit("clkNameRegexString", c.clkNameRegexString);
        visit("resetIsActiveHigh", c.resetIsActiveHigh);
        visit("inputPortSuffix", c.inputPortSuffix);
        visit("outputPortSuffix", c.outputPortSuffix);
        visit("inoutPortSuffix", c.inoutPortSuffix);
        visit("moduleInstantiationPrefix", c.moduleInstantiationPrefix);
        visit("inputPortPrefix", c.inputPortPrefix);
        visit("outputPortPrefix", c.outputPortPrefix);
        visit("inoutPortPrefix", c.inoutPortPrefix);
        visit("allowNestedAnon", c.allowNestedAnon);
        visit("covergroupRegexString", c.covergroupRegexString);
        visit("coverpointRegexString", c.coverpointRegexString);
        visit("crossRegexString", c.crossRegexString);
        visit("enumRegexString", c.enumRegexString);
        visit("structRegexString", c.structRegexString);
        visit("unionRegexString", c.unionRegexString);
        visit("typedefRegexString", c.typedefRegexString);
    }
};
