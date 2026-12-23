// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "TidyConfig.h"

#include "TidyConfigParser.h"
#include "TidyFactory.h"
#include <cctype>
#include <filesystem>

namespace fs = std::filesystem;

TidyConfig::TidyConfig() {
    checkConfigs.clkName = "clk_i";
    checkConfigs.clkNameRegexString = "clk\\S*|clock\\S*";
    checkConfigs.resetName = "rst_ni";
    checkConfigs.resetIsActiveHigh = false;
    checkConfigs.inputPortSuffix = {"_i"};
    checkConfigs.outputPortSuffix = {"_o"};
    checkConfigs.inoutPortSuffix = {"_io"};
    checkConfigs.moduleInstantiationPrefix = "i_";
    checkConfigs.inputPortPrefix = {""};
    checkConfigs.outputPortPrefix = {""};
    checkConfigs.inoutPortPrefix = {""};
    checkConfigs.allowNestedAnon = false;
    checkConfigs.covergroupRegexString = "^cg_\\S*";
    checkConfigs.coverpointRegexString = "^cp_\\S*";
    checkConfigs.crossRegexString = "^cross_\\S*";
    checkConfigs.enumRegexString = "[a-z_0-9]+_e";
    checkConfigs.structRegexString = "[a-z_0-9]+_t";
    checkConfigs.unionRegexString = "[a-z_0-9]+_t";
    checkConfigs.typedefRegexString = "[a-z_0-9]+_t";
    compileRegexPatterns();

    auto styleChecks = std::unordered_map<std::string, CheckOptions>();
    styleChecks.emplace("AlwaysCombNonBlocking", CheckOptions());
    styleChecks.emplace("AlwaysFFBlocking", CheckOptions());
    styleChecks.emplace("EnforcePortPrefix", CheckOptions());
    styleChecks.emplace("EnforcePortSuffix", CheckOptions());
    styleChecks.emplace("NoOldAlwaysSyntax", CheckOptions());
    styleChecks.emplace("EnforceModuleInstantiationPrefix", CheckOptions());
    styleChecks.emplace("OnlyANSIPortDecl", CheckOptions());
    styleChecks.emplace("NoDotStarInPortConnection", CheckOptions());
    styleChecks.emplace("NoImplicitPortNameInPortConnection", CheckOptions());
    styleChecks.emplace("AlwaysCombBlockNamed", CheckOptions());
    styleChecks.emplace("GenerateNamed", CheckOptions());
    styleChecks.emplace("NoDotVarInPortConnection", CheckOptions());
    styleChecks.emplace("NoLegacyGenerate", CheckOptions());
    styleChecks.emplace("NoCaseX", CheckOptions());
    styleChecks.emplace("NoDefParam", CheckOptions());
    styleChecks.emplace("TypedefEnums", CheckOptions());
    styleChecks.emplace("TypedefStructUnion", CheckOptions());
    styleChecks.emplace("CovergroupName", CheckOptions{CheckStatus::DISABLED});
    styleChecks.emplace("CoverpointName", CheckOptions{CheckStatus::DISABLED});
    styleChecks.emplace("CrossName", CheckOptions{CheckStatus::DISABLED});
    styleChecks.emplace("EnumName", CheckOptions());
    styleChecks.emplace("StructName", CheckOptions());
    styleChecks.emplace("UnionName", CheckOptions());
    styleChecks.emplace("TypedefName", CheckOptions());
    checkKinds.insert({slang::TidyKind::Style, styleChecks});

    auto synthesisChecks = std::unordered_map<std::string, CheckOptions>();
    synthesisChecks.emplace("NoLatchesOnDesign", CheckOptions());
    synthesisChecks.emplace("OnlyAssignedOnReset", CheckOptions());
    synthesisChecks.emplace("RegisterHasNoReset", CheckOptions());
    synthesisChecks.emplace("XilinxDoNotCareValues", CheckOptions());
    synthesisChecks.emplace("CastSignedIndex", CheckOptions());
    synthesisChecks.emplace("AlwaysFFAssignmentOutsideConditional", CheckOptions());
    synthesisChecks.emplace("UnusedSensitiveSignal", CheckOptions());
    synthesisChecks.emplace("UndrivenRange", CheckOptions());
    synthesisChecks.emplace("LoopBeforeResetCheck", CheckOptions());
    synthesisChecks.emplace("StructFieldsInSameProcess", CheckOptions());
    checkKinds.insert({slang::TidyKind::Synthesis, synthesisChecks});

    auto assertionChecks = std::unordered_map<std::string, CheckOptions>();
    assertionChecks.emplace("ConcurrentAssertHasFailAction", CheckOptions());
    assertionChecks.emplace("RoseFellOnMultiBitExpression", CheckOptions());
    assertionChecks.emplace("UnboundedDelayInConsequent", CheckOptions());
    checkKinds.insert({slang::TidyKind::Assertion, assertionChecks});

    auto constraintChecks = std::unordered_map<std::string, CheckOptions>();
    constraintChecks.emplace("ConditionalOperatorPrecedence", CheckOptions());
    constraintChecks.emplace("ArraySumOverflow", CheckOptions());
    constraintChecks.emplace("RandDynamicArrayHasSizeConstraint", CheckOptions());
    constraintChecks.emplace("NoRandomSystemFunctionInConstraint", CheckOptions());
    constraintChecks.emplace("DistItemsOverlap", CheckOptions());
    constraintChecks.emplace("NoVoidCastOfRandomize", CheckOptions());
    constraintChecks.emplace("NoRandomizeInConstructor", CheckOptions());
    checkKinds.insert({slang::TidyKind::Constraint, constraintChecks});

    auto uvmChecks = std::unordered_map<std::string, CheckOptions>();
    uvmChecks.emplace("UserClassDerivesFromUVMBase", CheckOptions{CheckStatus::DISABLED});
    checkKinds.insert({slang::TidyKind::UVM, uvmChecks});

    auto dpiChecks = std::unordered_map<std::string, CheckOptions>();
    dpiChecks.emplace("NoFourStateDpiArgs", CheckOptions{CheckStatus::DISABLED});
    dpiChecks.emplace("NoFourStateDpiReturn", CheckOptions{CheckStatus::DISABLED});
    dpiChecks.emplace("DpiCallInClockedBlock", CheckOptions{CheckStatus::DISABLED});
    dpiChecks.emplace("DpiFourStateToTwoStateArg", CheckOptions{CheckStatus::DISABLED});
    checkKinds.insert({slang::TidyKind::DPI, dpiChecks});

    auto coverageChecks = std::unordered_map<std::string, CheckOptions>();
    coverageChecks.emplace("CovergroupNotConstructed", CheckOptions());
    coverageChecks.emplace("CovergroupNeverSampled", CheckOptions());
    checkKinds.insert({slang::TidyKind::Coverage, coverageChecks});
}

void TidyConfig::compileRegexPatterns() {
    auto& c = checkConfigs;
    c.clkNameRegexPattern = boost::regex(c.clkNameRegexString);
    c.covergroupRegexPattern = boost::regex(c.covergroupRegexString);
    c.coverpointRegexPattern = boost::regex(c.coverpointRegexString);
    c.crossRegexPattern = boost::regex(c.crossRegexString);
    c.enumRegexPattern = boost::regex(c.enumRegexString);
    c.structRegexPattern = boost::regex(c.structRegexString);
    c.unionRegexPattern = boost::regex(c.unionRegexString);
    c.typedefRegexPattern = boost::regex(c.typedefRegexString);
}

void TidyConfig::addSkipFile(const std::string& path) {
    skipFiles.push_back(fs::path(path).filename().string());
}

void TidyConfig::addSkipFile(const std::vector<std::string>& paths) {
    for (const auto& path : paths)
        skipFiles.push_back(fs::path(path).filename().string());
}

fs::path TidyConfig::canonicalizeSkipPath(const std::string& path) {
    std::error_code ec;
    auto result = fs::weakly_canonical(fs::path(path), ec);
    if (ec)
        result = fs::path(path).lexically_normal();

    // Drop any trailing separator so that "dir" and "dir/" are treated the same.
    if (!result.has_filename() && result.has_relative_path())
        result = result.parent_path();
    return result;
}

void TidyConfig::addSkipPath(const std::string& path) {
    skipPaths.push_back(canonicalizeSkipPath(path).string());
}

void TidyConfig::addSkipPath(const std::vector<std::string>& paths) {
    for (const auto& path : paths)
        addSkipPath(path);
}

bool TidyConfig::isInSkippedPath(const fs::path& file) const {
    if (skipPaths.empty())
        return false;

    std::error_code ec;
    auto canonicalFile = fs::weakly_canonical(file, ec);
    if (ec)
        canonicalFile = file.lexically_normal();

    for (const auto& skipPath : skipPaths) {
        // The file is skipped if the skip path is a component-wise prefix of its path.
        fs::path dir(skipPath);
        auto [dirIt, fileIt] = std::mismatch(dir.begin(), dir.end(), canonicalFile.begin(),
                                             canonicalFile.end());
        if (dirIt == dir.end() && fileIt != canonicalFile.end())
            return true;
    }
    return false;
}

static std::string groupName(slang::TidyKind kind) {
    std::string result(toString(kind));
    for (auto& ch : result)
        ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    return result;
}

void TidyConfig::addCheckRule(std::string_view target, CheckStatus status,
                              std::optional<slang::DiagnosticSeverity> severity) {
    auto rule = fmt::format("{}{}", status == CheckStatus::DISABLED ? "-" : "", target);
    if (severity)
        rule += fmt::format("={}", TidyConfigParser::severityName(*severity));
    checkRules.push_back(std::move(rule));
}

void TidyConfig::toggleAl(CheckStatus status) {
    for (auto& checkKind : checkKinds) {
        for (auto& check : checkKind.second) {
            check.second.status = status;
            check.second.severity = std::nullopt;
        }
    }
    addCheckRule("*", status, std::nullopt);
}

void TidyConfig::toggleGroup(slang::TidyKind kind, CheckStatus status,
                             std::optional<slang::DiagnosticSeverity> severity) {
    for (auto& check : checkKinds.at(kind)) {
        check.second.status = status;
        check.second.severity = severity;
    }
    addCheckRule(fmt::format("{}-*", groupName(kind)), status, severity);
}

bool TidyConfig::toggleCheck(slang::TidyKind kind, const std::string& checkName, CheckStatus status,
                             std::optional<slang::DiagnosticSeverity> severity) {
    auto registeredChecks = Registry::getRegisteredChecks();
    if (std::find(registeredChecks.begin(), registeredChecks.end(), checkName) ==
        registeredChecks.end()) {
        return false;
    }

    auto& checkNames = checkKinds.at(kind);
    // Check that checker name is presence at target group
    if (checkNames.count(checkName)) {
        checkNames.at(checkName).status = status;
        checkNames.at(checkName).severity = severity;
        addCheckRule(fmt::format("{}-{}", groupName(kind),
                                 TidyConfigParser::unformatCheckName(checkName)),
                     status, severity);
        return true;
    }

    return false;
}

bool TidyConfig::isCheckEnabled(slang::TidyKind kind, const std::string& checkName) const {
    return checkKinds.at(kind).at(checkName).status == CheckStatus::ENABLED;
}

auto TidyConfig::getCheckSeverity(slang::TidyKind kind, const std::string& checkName) const
    -> std::optional<slang::DiagnosticSeverity> {
    return checkKinds.at(kind).at(checkName).severity;
}
