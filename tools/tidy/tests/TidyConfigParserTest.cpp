// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include "TidyConfigParser.h"
#include "TidyFactory.h"
#include <filesystem>
#include <random>

#include "slang/diagnostics/Diagnostics.h"
#include "slang/util/OS.h"
#include "slang/util/String.h"

using slang::DiagnosticSeverity;
using slang::TidyKind;

namespace {

/// Parses a config that must have no errors nor warnings.
TidyConfig parse(std::string_view config) {
    TidyConfigParser parser(config);
    CHECK(parser.getErrors().empty());
    CHECK(parser.getWarnings().empty());
    for (auto& msg : parser.getErrors())
        UNSCOPED_INFO(msg);
    for (auto& msg : parser.getWarnings())
        UNSCOPED_INFO(msg);
    return parser.getConfig();
}

/// Parses a config that must have exactly one error, and returns it.
std::string parseError(std::string_view config) {
    TidyConfigParser parser(config);
    REQUIRE(parser.getErrors().size() == 1);
    return parser.getErrors().front();
}

/// Parses a config that must have no errors and exactly one warning, and returns it.
std::string parseWarning(std::string_view config) {
    TidyConfigParser parser(config);
    CHECK(parser.getErrors().empty());
    REQUIRE(parser.getWarnings().size() == 1);
    return parser.getWarnings().front();
}

bool contains(const std::string& str, std::string_view sub) {
    return str.find(sub) != std::string::npos;
}

} // namespace

TEST_CASE("TidyParser: empty config keeps the defaults") {
    auto config = parse("");
    CHECK(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "CovergroupName"));
    CHECK(config.getCheckConfigs().clkName == "clk_i");
}

TEST_CASE("TidyParser: Enable all") {
    auto config = parse(R"(checks = ["*"])");
    CHECK(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK(config.isCheckEnabled(TidyKind::Style, "CovergroupName"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: Disable all") {
    auto config = parse(R"(checks = ["-*"])");
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: Enable specific check") {
    auto config = parse(R"(checks = ["-*", "style-enforce-port-suffix"])");
    CHECK(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "NoCaseX"));
}

TEST_CASE("TidyParser: Disable specific check") {
    auto config = parse(R"(checks = ["-style-enforce-port-suffix"])");
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
}

TEST_CASE("TidyParser: Disable specific group") {
    auto config = parse(R"(checks = ["-synthesis-*"])");
    CHECK(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: Enable specific group") {
    auto config = parse(R"(
checks = [
    "-*",
    "synthesis-*",
]
)");
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: Enable some checks") {
    auto config = parse(R"(
checks = [
    "-*",
    "synthesis-only-assigned-on-reset",
    "style-enforce-port-suffix",
]
)");
    CHECK(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: Disable some checks") {
    auto config = parse(R"(
checks = ["-synthesis-only-assigned-on-reset", "-style-enforce-port-suffix"]
)");
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: rules are applied in order") {
    auto config = parse(R"(
checks = [
    "-*",
    "synthesis-*",
    "-synthesis-register-has-no-reset",
]
)");
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));

    config = parse(R"(
checks = [
    "-synthesis-register-has-no-reset",
    "-*",
    "synthesis-*",
]
)");
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
}

TEST_CASE("TidyParser: Set check config") {
    auto config = parse(R"(
[config]
clkName = "clk"
clkNameRegexString = 'clock\S.*'
resetIsActiveHigh = true
inputPortSuffix = ["_p"]
covergroupRegexString = '^covergroup_\S*'
coverpointRegexString = '^coverpoint_\S*'
crossRegexString = '^cross_coverpoint_\S*'
enumRegexString = '[a-z_0-9]+_e'
structRegexString = '[a-z_0-9]+_s'
unionRegexString = '[a-z_0-9]+_u'
typedefRegexString = '[a-z_0-9]+_t'
moduleInstantiationPrefix = "asdf"
allowNestedAnon = true
)");
    auto& cfg = config.getCheckConfigs();
    CHECK(cfg.clkName == "clk");
    CHECK(cfg.resetName == "rst_ni");
    CHECK(cfg.clkNameRegexString == "clock\\S.*");
    CHECK(boost::regex_match("clock_main", cfg.clkNameRegexPattern));
    CHECK(cfg.resetIsActiveHigh);
    CHECK(cfg.inputPortSuffix == std::vector<std::string>{"_p"});
    CHECK(cfg.covergroupRegexString == "^covergroup_\\S*");
    CHECK(cfg.coverpointRegexString == "^coverpoint_\\S*");
    CHECK(cfg.crossRegexString == "^cross_coverpoint_\\S*");
    CHECK(cfg.enumRegexString == "[a-z_0-9]+_e");
    CHECK(cfg.structRegexString == "[a-z_0-9]+_s");
    CHECK(boost::regex_match("abc_s", cfg.structRegexPattern));
    CHECK(cfg.unionRegexString == "[a-z_0-9]+_u");
    CHECK(cfg.typedefRegexString == "[a-z_0-9]+_t");
    CHECK(cfg.moduleInstantiationPrefix == "asdf");
    CHECK(cfg.allowNestedAnon);
}

TEST_CASE("TidyParser: regexes in basic strings need escaped backslashes") {
    auto config = parse(R"(
[config]
clkNameRegexString = "clock\\S.*"
)");
    CHECK(config.getCheckConfigs().clkNameRegexString == "clock\\S.*");

    auto error = parseError(R"(
[config]
clkNameRegexString = "clock\S.*"
)");
    CHECK(error.starts_with("raw-string:3:"));
    CHECK(contains(error, "escape sequence"));
}

TEST_CASE("TidyParser: invalid regex") {
    auto error = parseError(R"(
[config]
enumRegexString = '[a-z'
)");
    CHECK(error.starts_with("raw-string:3:"));
    CHECK(contains(error, "invalid regex '[a-z' for 'enumRegexString'"));
}

TEST_CASE("TidyParser: Checks and config in the same file") {
    auto config = parse(R"(
# Checks have to come before any table
checks = [
    "-synthesis-only-assigned-on-reset",
    "-style-enforce-port-suffix",
]

[config]
clkName = "clk"
resetIsActiveHigh = false
inputPortSuffix = "_p"
)");
    CHECK(config.getCheckConfigs().clkName == "clk");
    CHECK(config.getCheckConfigs().resetName == "rst_ni");
    CHECK_FALSE(config.getCheckConfigs().resetIsActiveHigh);
    CHECK(config.getCheckConfigs().inputPortSuffix == std::vector<std::string>{"_p"});
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: checks after the config table") {
    auto error = parseError(R"(
[config]
clkName = "clk"
checks = ["-*"]
)");
    CHECK(error.starts_with("raw-string:4:"));
    CHECK(contains(error, "'checks' is inside [config]"));
}

TEST_CASE("TidyParser: Parse array") {
    auto config = parse(R"(
[config]
inputPortSuffix = ["_a", "_b", "_c"]
inoutPortSuffix = ["_a"]
outputPortSuffix = []
)");
    CHECK(config.getCheckConfigs().inputPortSuffix == std::vector<std::string>{"_a", "_b", "_c"});
    CHECK(config.getCheckConfigs().inoutPortSuffix == std::vector<std::string>{"_a"});
    CHECK(config.getCheckConfigs().outputPortSuffix.empty());
}

TEST_CASE("TidyParser: config values must have the right type") {
    CHECK(contains(parseError("[config]\nresetIsActiveHigh = 1"),
                   "'resetIsActiveHigh' must be a boolean"));
    CHECK(contains(parseError("[config]\nresetIsActiveHigh = \"true\""),
                   "'resetIsActiveHigh' must be a boolean"));
    CHECK(contains(parseError("[config]\nclkName = 3"), "'clkName' must be a string"));
    CHECK(contains(parseError("[config]\nclkName = [\"clk\"]"), "'clkName' must be a string"));
    CHECK(contains(parseError("[config]\ninputPortSuffix = true"),
                   "'inputPortSuffix' must be a string or an array of strings"));

    auto error = parseError("[config]\ninputPortSuffix = [\"_i\", 2]");
    CHECK(error.starts_with("raw-string:2:26:"));
    CHECK(contains(error, "'inputPortSuffix' must be a string or an array of strings"));

    CHECK(contains(parseError("checks = [\"-*\", 1]"),
                   "'checks' must be a string or an array of strings"));
    CHECK(contains(parseError("config = 1"), "'config' must be a table"));
}

TEST_CASE("TidyParser: unknown keys") {
    auto error = parseError("[configs]\nclkName = \"clk\"");
    CHECK(error == "raw-string:1:2: error: unknown key 'configs', expected 'checks' or 'config'");

    auto warning = parseWarning("[config]\nclockName = \"clk\"");
    CHECK(warning == "raw-string:2:13: warning: unknown config 'clockName'");
}

TEST_CASE("TidyParser: syntax errors have a location") {
    auto error = parseError(R"(
checks = [
    "-*"
    "style-*",
]
)");
    CHECK(error.starts_with("raw-string:4:"));
    CHECK(contains(error, ": error: "));

    TidyConfigParser parser(std::string_view("checks = [\"-*\""), "my/config.toml");
    REQUIRE(parser.getErrors().size() == 1);
    CHECK(parser.getErrors().front().starts_with("my/config.toml:1:"));
}

TEST_CASE("TidyParser: existing check in the wrong group") {
    auto warning = parseWarning(R"(checks = ["-synthesis-enforce-port-suffix"])");
    CHECK(contains(warning, "check name enforce-port-suffix does not exist in group synthesis"));
}

TEST_CASE("TidyParser: invalid rules") {
    CHECK(contains(parseError(R"(checks = ["foo-*"])"), "group 'foo' does not exist"));
    CHECK(contains(parseError(R"(checks = ["style"])"), "invalid rule 'style'"));
    CHECK(contains(parseError(R"(checks = ["-"])"), "invalid rule '-'"));
    CHECK(contains(parseError(R"(checks = ["*=error"])"),
                   "a severity can only be set on a group or a check"));
    CHECK(contains(parseError(R"(checks = ["style-no-case-x=bad"])"),
                   "invalid severity 'bad' in 'style-no-case-x=bad'"));
    // The legacy format read an empty severity as none; TOML rejects it.
    CHECK(contains(parseError(R"(checks = ["style-*="])"),
                   "missing severity after '=' in 'style-*='"));
    CHECK(contains(parseError(R"(checks = ["style-no-case-x = "])"), "missing severity after '='"));
    CHECK(contains(parseWarning(R"(checks = ["style-"])"), "empty check name in group style"));
    CHECK(contains(parseWarning(R"(checks = ["style-not-a-check"])"),
                   "check name not-a-check does not exist in group style"));
}

TEST_CASE("TidyParser: single check error severity") {
    auto config = parse(R"(checks = ["synthesis-only-assigned-on-reset=error"])");
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "OnlyAssignedOnReset"));
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "OnlyAssignedOnReset") ==
          DiagnosticSeverity::Error);
    CHECK_FALSE(config.getCheckSeverity(TidyKind::Synthesis, "RegisterHasNoReset"));
}

TEST_CASE("TidyParser: single group error severity") {
    auto config = parse(R"(checks = ["-*", "synthesis-*=error"])");
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "OnlyAssignedOnReset") ==
          DiagnosticSeverity::Error);
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "RegisterHasNoReset") ==
          DiagnosticSeverity::Error);
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
}

TEST_CASE("TidyParser: single check various severities") {
    auto config = parse(R"(
checks = [
    "synthesis-undriven-range=ignored",
    "synthesis-always-ff-assignment-outside-conditional = note",
    "synthesis-unused-sensitive-signal=warning",
    "style-no-legacy-generate=error",
    "style-no-dot-var-in-port-connection=fatal",
]
)");
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "UndrivenRange") ==
          DiagnosticSeverity::Ignored);
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "AlwaysFFAssignmentOutsideConditional") ==
          DiagnosticSeverity::Note);
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "UnusedSensitiveSignal") ==
          DiagnosticSeverity::Warning);
    CHECK(config.getCheckSeverity(TidyKind::Style, "NoLegacyGenerate") ==
          DiagnosticSeverity::Error);
    CHECK(config.getCheckSeverity(TidyKind::Style, "NoDotVarInPortConnection") ==
          DiagnosticSeverity::Fatal);
}

TEST_CASE("TidyParser: check names with acronyms") {
    auto config = parse(R"(
checks = [
    "-*",
    "style-always-ff-blocking=error",
    "synthesis-always-ff-assignment-outside-conditional",
    "style-only-ansi-port-decl",
]
)");
    CHECK(config.isCheckEnabled(TidyKind::Style, "AlwaysFFBlocking"));
    CHECK(config.getCheckSeverity(TidyKind::Style, "AlwaysFFBlocking") ==
          DiagnosticSeverity::Error);
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "AlwaysFFAssignmentOutsideConditional"));
    CHECK(config.isCheckEnabled(TidyKind::Style, "OnlyANSIPortDecl"));
}

TEST_CASE("TidyParser: deprecated check names with split acronyms") {
    // Names generated before acronyms were kept together are still accepted
    TidyConfigParser parser(std::string_view(R"(
checks = [
    "-*",
    "style-always-f-f-blocking",
    "style-only-a-n-s-i-port-decl",
]
)"));
    auto config = parser.getConfig();
    CHECK(parser.getErrors().empty());
    CHECK(config.isCheckEnabled(TidyKind::Style, "AlwaysFFBlocking"));
    CHECK(config.isCheckEnabled(TidyKind::Style, "OnlyANSIPortDecl"));
    REQUIRE(parser.getWarnings().size() == 2);
    CHECK(parser.getWarnings()[0].starts_with("raw-string:4:5: warning: "));
    CHECK(contains(parser.getWarnings()[0], "use style-always-ff-blocking instead"));
    CHECK(contains(parser.getWarnings()[1], "use style-only-ansi-port-decl instead"));
}

TEST_CASE("TidyParser: check names without hyphens are not deprecated") {
    auto config = parse(R"(checks = ["-*", "style-nocasex", "style-AlwaysFFBlocking"])");
    CHECK(config.isCheckEnabled(TidyKind::Style, "NoCaseX"));
    CHECK(config.isCheckEnabled(TidyKind::Style, "AlwaysFFBlocking"));

    CHECK(TidyConfigParser::isDeprecatedCheckName("always-f-f-blocking", "AlwaysFFBlocking"));
    CHECK(TidyConfigParser::isDeprecatedCheckName("Always-F-F-Blocking", "AlwaysFFBlocking"));
    CHECK_FALSE(TidyConfigParser::isDeprecatedCheckName("always-ff-blocking", "AlwaysFFBlocking"));
    CHECK_FALSE(TidyConfigParser::isDeprecatedCheckName("alwaysffblocking", "AlwaysFFBlocking"));
    CHECK_FALSE(TidyConfigParser::isDeprecatedCheckName("no-case-x", "NoCaseX"));
    CHECK_FALSE(TidyConfigParser::isDeprecatedCheckName("nocasex", "NoCaseX"));
}

TEST_CASE("TidyParser: checks can be a single string") {
    auto config = parse(R"(checks = "-*")");
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Synthesis, "NoLatchesOnDesign"));
    CHECK(config.getCheckRules() == std::vector<std::string>{"-*"});

    CHECK(
        contains(parseError(R"(checks = 1)"), "'checks' must be a string or an array of strings"));
}

TEST_CASE("TidyParser: toggling all checks clears their severities") {
    auto config = parse(R"(checks = ["style-no-case-x=error", "synthesis-*=fatal", "-*", "*"])");
    CHECK(config.isCheckEnabled(TidyKind::Style, "NoCaseX"));
    CHECK_FALSE(config.getCheckSeverity(TidyKind::Style, "NoCaseX"));
    CHECK_FALSE(config.getCheckSeverity(TidyKind::Synthesis, "NoLatchesOnDesign"));
}

TEST_CASE("TidyParser: the applied rules are recorded in canonical form") {
    TidyConfigParser parser(std::string_view(R"(checks = [
    "-*",
    " synth-* = error ",
    "style-always-f-f-blocking",
    "style-NoCaseX=warning",
    "-dpi-*",
    "style-not-a-check",
]

[config]
clkName = "clk"
inputPortSuffix = "_i"
)"));
    CHECK(parser.getErrors().empty());
    CHECK(parser.getConfig().getCheckRules() ==
          std::vector<std::string>{"-*", "synthesis-*=error", "style-always-ff-blocking",
                                   "style-no-case-x=warning", "-dpi-*"});
    CHECK(parser.getConfig().isCheckConfigSet("clkName"));
    CHECK(parser.getConfig().isCheckConfigSet("inputPortSuffix"));
    CHECK_FALSE(parser.getConfig().isCheckConfigSet("resetName"));
}

TEST_CASE("TidyParser: check names are printed with acronyms kept together") {
    CHECK(TidyConfigParser::unformatCheckName("AlwaysFFBlocking") == "always-ff-blocking");
    CHECK(TidyConfigParser::unformatCheckName("OnlyANSIPortDecl") == "only-ansi-port-decl");
    CHECK(TidyConfigParser::unformatCheckName("EnforcePortSuffix") == "enforce-port-suffix");
    CHECK(TidyConfigParser::unformatCheckName("NoCaseX") == "no-case-x");
}

TEST_CASE("TidyParser: comments") {
    auto config = parse(R"(# Project slang-tidy configuration

checks = [
    # Style checks the design doesn't follow
    "-style-generate-named", # legacy code
    "-style-no-legacy-generate",
    # "synthesis-no-latches-on-design=error",

    "synthesis-register-has-no-reset=error", # catches missing resets
] # End of checks

[config]
# Clock and reset
clkName = "clk_i" # main clock

# resetName = "rst_x"
resetIsActiveHigh = true
# Trailing comment)");

    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "GenerateNamed"));
    CHECK_FALSE(config.isCheckEnabled(TidyKind::Style, "NoLegacyGenerate"));
    CHECK(config.isCheckEnabled(TidyKind::Synthesis, "NoLatchesOnDesign"));
    CHECK_FALSE(config.getCheckSeverity(TidyKind::Synthesis, "NoLatchesOnDesign"));
    CHECK(config.getCheckSeverity(TidyKind::Synthesis, "RegisterHasNoReset") ==
          DiagnosticSeverity::Error);
    CHECK(config.getCheckConfigs().clkName == "clk_i");
    CHECK(config.getCheckConfigs().resetName == "rst_ni");
    CHECK(config.getCheckConfigs().resetIsActiveHigh);
}

TEST_CASE("TidyParser: parse a file") {
    auto dir = fs::temp_directory_path() /
               fmt::format("slang-tidy-parse-{}", std::random_device{}());
    fs::create_directories(dir);
    auto path = dir / ".slang-tidy.toml";
    OS::writeFile(path, "checks = [\"-*\", \"style-no-case-x\"]\n[config]\nclkName = \"ck\"\n");

    TidyConfigParser parser(path);
    CHECK(parser.getErrors().empty());
    CHECK(parser.getConfig().isCheckEnabled(TidyKind::Style, "NoCaseX"));
    CHECK_FALSE(parser.getConfig().isCheckEnabled(TidyKind::Style, "EnforcePortSuffix"));
    CHECK(parser.getConfig().getCheckConfigs().clkName == "ck");

    OS::writeFile(path, "[config]\nclkName = 1\n");
    TidyConfigParser bad(path);
    REQUIRE(bad.getErrors().size() == 1);
    CHECK(bad.getErrors().front().starts_with(getU8Str(path) + ":2:"));

    TidyConfigParser missing(dir / "missing.toml");
    REQUIRE(missing.getErrors().size() == 1);
    CHECK(contains(missing.getErrors().front(), "cannot read the config file"));

    fs::remove_all(dir);
}

TEST_CASE("TidyParser: legacy config files are recognised by name") {
    CHECK(TidyConfigParser::isLegacyConfigFile(".slang-tidy"));
    CHECK(TidyConfigParser::isLegacyConfigFile("dir/.slang-tidy"));
    CHECK(TidyConfigParser::isLegacyConfigFile("my-tidy-config"));
    CHECK_FALSE(TidyConfigParser::isLegacyConfigFile(".slang-tidy.toml"));
    CHECK_FALSE(TidyConfigParser::isLegacyConfigFile("dir/lint.toml"));
}

TEST_CASE("TidyParser: config file search") {
    auto root = fs::temp_directory_path() /
                fmt::format("slang-tidy-search-{}", std::random_device{}());
    auto mid = root / "a";
    auto leaf = mid / "b";
    fs::create_directories(leaf);

    // The legacy file is found when it's the only one
    OS::writeFile(root / ".slang-tidy", "");
    CHECK(TidyConfigParser::findConfigFile(leaf) == root / ".slang-tidy");

    // A TOML file is preferred to a legacy one in the same directory
    OS::writeFile(root / ".slang-tidy.toml", "");
    CHECK(TidyConfigParser::findConfigFile(leaf) == root / ".slang-tidy.toml");

    // The nearest directory with a config file wins, whatever its format
    OS::writeFile(mid / ".slang-tidy", "");
    CHECK(TidyConfigParser::findConfigFile(leaf) == mid / ".slang-tidy");
    CHECK(TidyConfigParser::findConfigFile(mid) == mid / ".slang-tidy");
    CHECK(TidyConfigParser::findConfigFile(root) == root / ".slang-tidy.toml");

    // Directories with the config file's name are ignored
    fs::create_directories(leaf / ".slang-tidy.toml");
    CHECK(TidyConfigParser::findConfigFile(leaf) == mid / ".slang-tidy");

    fs::remove_all(root);
}

TEST_CASE("TidyParser: a legacy file next to the TOML one is ignored") {
    auto dir = fs::temp_directory_path() /
               fmt::format("slang-tidy-ignored-{}", std::random_device{}());
    fs::create_directories(dir);

    CHECK_FALSE(TidyConfigParser::ignoredLegacyConfigFile(dir / ".slang-tidy.toml"));
    OS::writeFile(dir / ".slang-tidy", "");
    CHECK(TidyConfigParser::ignoredLegacyConfigFile(dir / ".slang-tidy.toml") ==
          dir / ".slang-tidy");
    // Only the file that the search would find instead is reported
    CHECK_FALSE(TidyConfigParser::ignoredLegacyConfigFile(dir / "lint.toml"));

    fs::remove_all(dir);
}

TEST_CASE("TidyParser: where a converted legacy file goes") {
    CHECK(TidyConfigParser::convertedConfigFile(".slang-tidy") == ".slang-tidy.toml");
    CHECK(TidyConfigParser::convertedConfigFile(fs::path("rtl") / ".slang-tidy") ==
          fs::path("rtl") / ".slang-tidy.toml");
    CHECK(TidyConfigParser::convertedConfigFile(fs::path("cfg") / "lint.cfg") ==
          fs::path("cfg") / "lint.toml");
    CHECK(TidyConfigParser::convertedConfigFile("tidy") == "tidy.toml");
}

TEST_CASE("TidyConfig: skip paths match by directory prefix") {
    TidyConfig config;
    config.addSkipPath("rtl/vendor");
    config.addSkipPath("other/dir/");

    CHECK(config.isInSkippedPath("rtl/vendor/a.sv"));
    CHECK(config.isInSkippedPath("rtl/vendor/sub/a.sv"));
    CHECK(config.isInSkippedPath("other/dir/a.sv"));
    CHECK(config.isInSkippedPath("rtl/./vendor/../vendor/a.sv"));

    CHECK_FALSE(config.isInSkippedPath("rtl/a.sv"));
    CHECK_FALSE(config.isInSkippedPath("rtl2/vendor/a.sv"));
    CHECK_FALSE(config.isInSkippedPath("rtl/vendor2/a.sv"));
    CHECK_FALSE(config.isInSkippedPath("other/a.sv"));
    CHECK_FALSE(config.isInSkippedPath("rtl/vendor"));
}
