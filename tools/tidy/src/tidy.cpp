//------------------------------------------------------------------------------
//! @file tidy.h
//! @brief A SystemVerilog linting tool
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------

#include "LegacyTidyConfigParser.h"
#include "TidyConfigParser.h"
#include "TidyConfigPrinter.h"
#include "TidyFactory.h"
#include "TidyKind.h"
#include "fmt/color.h"
#include "fmt/format.h"
#include <algorithm>
#include <cctype>
#include <filesystem>
#include <string_view>
#include <unordered_set>

#include "slang/analysis/AnalysisManager.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/driver/Driver.h"
#include "slang/util/VersionInfo.h"

using namespace slang;

/// Loads the config file at path into tidyConfig, in the TOML or the legacy format depending on
/// its name. Returns false if the config file has errors.
static bool loadConfigFile(const std::filesystem::path& path, bool searched, TidyConfig& tidyConfig,
                           bool superQuiet);

int main(int argc, char** argv) {
    OS::setupConsole();

    driver::Driver driver;
    driver.addStandardArgs();

    std::optional<bool> showHelp;
    std::optional<bool> showVersion;
    driver.cmdLine.add("-h,--help", showHelp, "Display available options");
    driver.cmdLine.add("--version", showVersion, "Display version information and exit");

    std::optional<bool> printDescriptions;
    std::optional<bool> printShortDescriptions;
    driver.cmdLine.add("--print-descriptions", printDescriptions,
                       "Displays the description of each check and exits");
    driver.cmdLine.add("--print-short-descriptions", printShortDescriptions,
                       "Displays the short description of each check and exits");

    std::optional<std::string> tidyConfigFile;
    driver.cmdLine.add("--config-file", tidyConfigFile,
                       "Path to where the tidy config file is located");

    std::optional<bool> dumpConfig;
    driver.cmdLine.add("--dump-config", dumpConfig,
                       "Dump the configuration options to stdout and exit");

    std::vector<std::string> skippedFiles;
    driver.cmdLine.add("--skip-file", skippedFiles, "Files to be skipped by slang-tidy");

    std::vector<std::string> skippedPaths;
    driver.cmdLine.add("--skip-path", skippedPaths, "Paths to be skipped by slang-tidy");

    std::optional<bool> quietArg;
    driver.cmdLine.add("-q,--quiet", quietArg,
                       "slang-tidy will only print errors. Options that make slang-tidy print "
                       "information will not be affected by this.");
    std::optional<bool> superQuietArg;
    driver.cmdLine.add("--super-quiet", superQuietArg,
                       "slang-tidy will not print anything. Options that make slang-tidy print "
                       "information will not be affected by this.");

    std::optional<std::string> infoCode;
    driver.cmdLine.add("--code", infoCode, "print information about the error or warning.");

    if (!driver.parseCommandLine(argc, argv))
        return 1;

    bool superQuiet = superQuietArg.value_or(false);
    // slang-tidy on superQuiet mode, also implies being in quiet mode
    bool quiet = quietArg.value_or(false) || superQuiet;

    if (showHelp) {
        OS::print(fmt::format("{}", driver.cmdLine.getHelpText("slang SystemVerilog linter")));
        return 0;
    }

    if (showVersion) {
        OS::print(fmt::format("slang-tidy version {}\n", VersionInfo::getVersionString()));
        return 0;
    }

    if (infoCode) {
        // Create a sourceManage placeholder
        auto sm = SourceManager();
        Registry::setSourceManager(&sm);

        // Get the ID and kind from the check code string
        auto hyphenPos = infoCode->find('-');
        if (hyphenPos == std::string::npos || hyphenPos == 0) {
            OS::printE("Check code has not the correct format. Format should be ABCD-<id>\n");
            return 1;
        }

        auto kindStr = infoCode->substr(0, hyphenPos);
        // Parse the ID and kind
        auto kind = tidyKindFromStr(kindStr);
        if (!kind) {
            OS::printE(fmt::format("Check kind {} does not exist\n", kindStr));
            return 1;
        }

        auto id = strToUInt(infoCode->substr(hyphenPos + 1));
        if (!id.has_value()) {
            OS::printE("Check code has not the correct format. Format should be ABCD-<id>\n");
            return 1;
        }

        for (const auto& checkName : Registry::getRegisteredChecks()) {
            const auto check = Registry::create(checkName);
            if (check->diagCode().getCode() == *id && check->getKind() == kind) {
                OS::print(fmt::format(fmt::emphasis::bold, "[{}]\n", check->name()));
                OS::print(fmt::format("{}", check->description()));
                return 0;
            }
        }

        OS::printE(fmt::format("Check code {} does not exist\n", *infoCode));
        return 1;
    }

    // Print (short)descriptions of the checks
    if (printDescriptions || printShortDescriptions) {
        // Create a sourceManage placeholder
        auto sm = SourceManager();
        Registry::setSourceManager(&sm);

        bool first = true;
        for (const auto& checkName : Registry::getRegisteredChecks()) {
            const auto check = Registry::create(checkName);
            if (first)
                first = false;
            else
                OS::print("\n");
            OS::print(fmt::format(fmt::emphasis::bold, "[{}]\n\n", check->name()));
            OS::print(fmt::format("Config key: {}-{}\n\n",
                                  TidyConfigPrinter::toLower(toString(check->getKind())),
                                  TidyConfigParser::unformatCheckName(check->name())));
            if (printDescriptions)
                OS::print(fmt::format("{}\n", check->description()));
            else
                OS::print(fmt::format("{}\n\n", check->shortDescription()));
        }
        return 0;
    }

    // Create the config class and populate it with the config file if provided, or else with
    // the first one found from the current directory up to the root.
    TidyConfig tidyConfig;
    std::optional<std::filesystem::path> configPath;
    if (tidyConfigFile) {
        configPath = std::filesystem::path(tidyConfigFile.value());
        if (!exists(*configPath)) {
            if (!superQuiet)
                OS::printE(fmt::format("the path provided for the config file does not exist {}",
                                       tidyConfigFile.value()));
            // Exit with error if the config file cannot be found
            return 1;
        }
    }
    else {
        configPath = TidyConfigParser::findConfigFile(std::filesystem::current_path());
    }

    if (configPath && !loadConfigFile(*configPath, !tidyConfigFile, tidyConfig, superQuiet))
        return 1;

    // Print the configuration file for the currently enabled checks.
    if (dumpConfig) {
        Registry::setConfig(tidyConfig);
        OS::print(TidyConfigPrinter::dumpConfig(tidyConfig));
        return 0;
    }

    // Add skipped files provided by the cmd args
    tidyConfig.addSkipFile(skippedFiles);

    // Add skipped paths provided by the cmd args
    tidyConfig.addSkipPath(skippedPaths);

    if (!driver.processOptions())
        return 1;

    // Also add skipped files and paths to the diagnostic engine's ignore patterns
    // so that warnings are suppressed for these locations
    for (const auto& file : skippedFiles) {
        // For skip-file, suppress warnings from the exact file
        if (auto ec = driver.diagEngine.addIgnorePaths(file)) {
            if (!superQuiet) {
                OS::printE(fmt::format("Warning: Failed to add ignore path for '{}': {}\n", file,
                                       ec.message()));
            }
        }
    }

    for (const auto& path : skippedPaths) {
        // For skip-path, suppress warnings from all files under the given directory
        auto pattern = (TidyConfig::canonicalizeSkipPath(path) / "...").string();
        if (auto ec = driver.diagEngine.addIgnorePaths(pattern)) {
            if (!superQuiet) {
                OS::printE(fmt::format("Warning: Failed to add ignore path for '{}': {}\n", path,
                                       ec.message()));
            }
        }
    }

    std::unique_ptr<ast::Compilation> compilation;
    std::unique_ptr<analysis::AnalysisManager> analysisManager;
    bool compilationOk;
    SLANG_TRY {
        compilationOk = driver.parseAllSources();
        compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        analysisManager = driver.runAnalysis(*compilation);
        compilationOk &= driver.reportDiagnostics(true);
    }
    SLANG_CATCH(const std::exception& e) {
        SLANG_REPORT_EXCEPTION(e, "internal compiler error: {}\n");
        return 1;
    }

    if (!compilationOk) {
        OS::printE("slang-tidy: errors found during compilation\n");
        return 1;
    }

    // Set the config to the Registry
    Registry::setConfig(tidyConfig);
    // Set the sourceManager to the Registry so checks can access it
    Registry::setSourceManager(compilation->getSourceManager());

    int retCode = 0;

    // Check all enabled checks
    auto& tdc = *driver.textDiagClient;
    for (const auto& checkName : Registry::getEnabledChecks()) {
        tdc.clear();
        driver.diagEngine.clearIncludeStack();

        const auto check = Registry::create(checkName);

        if (!quiet)
            OS::print(fmt::format("[{}]", check->name()));

        driver.diagEngine.setMessage(check->diagCode(), check->diagMessage());
        driver.diagEngine.setSeverity(check->diagCode(), check->diagSeverity());

        auto checkOk = check->check(compilation->getRoot(), *analysisManager);
        if (!checkOk) {
            // Any errors are propagated to the return code, regardless of verbosity.
            if (check->diagSeverity() == DiagnosticSeverity::Error ||
                check->diagSeverity() == DiagnosticSeverity::Fatal) {
                retCode = 1;
            }

            if (!quiet) {
                if (check->diagSeverity() == DiagnosticSeverity::Ignored) {
                    // Skip.
                }
                else if (check->diagSeverity() == DiagnosticSeverity::Note) {
                    OS::print(TextEmphasis::Bold |
                                  fg(tdc.getSeverityColor(DiagnosticSeverity::Note)),
                              " NOTE\n");
                }
                else if (check->diagSeverity() == DiagnosticSeverity::Warning) {
                    OS::print(TextEmphasis::Bold |
                                  fg(tdc.getSeverityColor(DiagnosticSeverity::Warning)),
                              " WARN\n");
                }
                else if (check->diagSeverity() == DiagnosticSeverity::Error ||
                         check->diagSeverity() == DiagnosticSeverity::Fatal) {
                    OS::print(TextEmphasis::Bold |
                                  fg(tdc.getSeverityColor(DiagnosticSeverity::Error)),
                              " FAIL\n");
                }
                else {
                    SLANG_UNREACHABLE;
                }
            }

            if (!superQuiet) {
                for (const auto& diag : check->getDiagnostics()) {
                    driver.diagEngine.issue(diag);
                }
                OS::print(fmt::format("{}\n", tdc.getString()));
            }
        }
        else {
            if (!quiet)
                OS::print(TextEmphasis::Bold | fg(TerminalColor::Green), " PASS\n");
        }
    }

    return retCode;
}

/// Quotes str for the shell when it has characters the shell would interpret.
static std::string shellQuote(const std::string& str) {
    auto isPlain = [](char c) {
        return std::isalnum(static_cast<unsigned char>(c)) ||
               std::string_view("_-./+:=,@%").find(c) != std::string_view::npos;
    };
    if (!str.empty() && std::ranges::all_of(str, isPlain))
        return str;
#if defined(_WIN32)
    return fmt::format("\"{}\"", str);
#else
    std::string result = "'";
    for (char c : str) {
        if (c == '\'')
            result += "'\\''";
        else
            result += c;
    }
    return result + "'";
#endif
}

/// Loads the config file at path into tidyConfig. searched tells whether the file was found by
/// searching from the current directory rather than given with --config-file.
static bool loadConfigFile(const std::filesystem::path& path, bool searched, TidyConfig& tidyConfig,
                           bool superQuiet) {
    if (TidyConfigParser::isLegacyConfigFile(path)) {
        if (!superQuiet) {
            auto tomlPath = TidyConfigParser::convertedConfigFile(path);
            OS::printE(fmt::format(
                "warning: {} uses the legacy slang-tidy config format, which is deprecated and "
                "will be removed in a future release. Convert it to TOML with:\n"
                "    slang-tidy --config-file {} --dump-config > {}\n",
                getU8Str(path), shellQuote(getU8Str(path)), shellQuote(getU8Str(tomlPath))));
        }
        tidyConfig = LegacyTidyConfigParser(path).getConfig();
        return true;
    }

    // A failed conversion can leave an empty .slang-tidy.toml next to the legacy file, which
    // the search would silently pick instead.
    if (auto legacy = searched ? TidyConfigParser::ignoredLegacyConfigFile(path) : std::nullopt;
        legacy && !superQuiet) {
        OS::printE(fmt::format("warning: {} is ignored because {} is used instead; delete it "
                               "once it has been converted\n",
                               getU8Str(*legacy), getU8Str(path)));
    }

    TidyConfigParser parser(path);
    if (!superQuiet) {
        for (const auto& warning : parser.getWarnings())
            OS::printE(fmt::format("{}\n", warning));
    }
    for (const auto& error : parser.getErrors())
        OS::printE(fmt::format("{}\n", error));
    if (!parser.getErrors().empty())
        return false;

    tidyConfig = parser.getConfig();
    return true;
}
