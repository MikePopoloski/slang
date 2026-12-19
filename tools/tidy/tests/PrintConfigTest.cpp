// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "LegacyTidyConfigParser.h"
#include "Test.h"
#include "TidyConfigParser.h"
#include "TidyConfigPrinter.h"
#include "TidyFactory.h"

namespace {

TidyConfig parseToml(const std::string& config) {
    TidyConfigParser parser(config);
    CHECK(parser.getErrors().empty());
    CHECK(parser.getWarnings().empty());
    for (auto& msg : parser.getErrors())
        UNSCOPED_INFO(msg);
    return parser.getConfig();
}

/// Checks that both configs enable the same checks with the same severities and have the same
/// check configs.
void checkSameConfig(const TidyConfig& a, const TidyConfig& b) {
    for (const auto& checkName : Registry::getRegisteredChecks()) {
        auto kind = Registry::create(checkName)->getKind();
        INFO(checkName);
        CHECK(a.isCheckEnabled(kind, checkName) == b.isCheckEnabled(kind, checkName));
        CHECK(a.getCheckSeverity(kind, checkName) == b.getCheckSeverity(kind, checkName));
    }
    CHECK(TidyConfigPrinter::dumpConfig(a) == TidyConfigPrinter::dumpConfig(b));
}

} // namespace

TEST_CASE("Round trip default config") {
    TidyConfig config;
    auto dump = TidyConfigPrinter::dumpConfig(config);
    CHECK(dump.find("checks = []\n") != std::string::npos);
    // Values that aren't set are printed as comments with their default
    CHECK(dump.find("# clkNameRegexString = 'clk\\S*|clock\\S*'\n") != std::string::npos);
    CHECK(dump.find("# resetIsActiveHigh = false\n") != std::string::npos);
    CHECK(dump.find("# inputPortSuffix = [\"_i\"]\n") != std::string::npos);

    auto reparsed = parseToml(dump);
    checkSameConfig(config, reparsed);
    CHECK(reparsed.getCheckRules().empty());
    CHECK_FALSE(reparsed.isCheckConfigSet("clkName"));
}

TEST_CASE("Round trip config") {
    auto config = parseToml(R"(
checks = [
    "-style-enforce-port-suffix",
    "style-covergroup-name",
    "synthesis-*=error",
    "-synthesis-undriven-range",
    "dpi-no-four-state-dpi-args=warning",
]

[config]
clkName = "clk"
clkNameRegexString = "it's\\s+a\t\"regex\""
resetIsActiveHigh = true
inputPortSuffix = ["_i", "_ni"]
outputPortSuffix = []
)");
    auto dump = TidyConfigPrinter::dumpConfig(config);
    // The rules are printed as they were applied
    CHECK(dump.find(R"(checks = [
    "-style-enforce-port-suffix",
    "style-covergroup-name",
    "synthesis-*=error",
    "-synthesis-undriven-range",
    "dpi-no-four-state-dpi-args=warning",
]
)") != std::string::npos);
    CHECK(dump.find("\nclkName = \"clk\"\n") != std::string::npos);
    CHECK(dump.find(R"(clkNameRegexString = "it's\\s+a\t\"regex\"")") != std::string::npos);
    CHECK(dump.find("\ninputPortSuffix = [\"_i\", \"_ni\"]\n") != std::string::npos);
    CHECK(dump.find("\noutputPortSuffix = []\n") != std::string::npos);
    CHECK(dump.find("\n# resetName = \"rst_ni\"\n") != std::string::npos);

    auto reparsed = parseToml(dump);
    CHECK(reparsed.getCheckConfigs().clkNameRegexString == "it's\\s+a\t\"regex\"");
    CHECK(reparsed.getCheckRules() == config.getCheckRules());
    checkSameConfig(config, reparsed);
}

TEST_CASE("Convert a legacy config to TOML") {
    auto legacy = LegacyTidyConfigParser(std::string(R"(Checks:
    -style-generate-named,
    -style-enforce-port-suffix,
    synthesis-register-has-no-reset=error,
    style-always-f-f-blocking=error
CheckConfigs:
    clkNameRegexString: "src_clk\S.*|dst_clk\S.*|clk_i",
    resetIsActiveHigh: 1,
    inputPortSuffix: [_i, _ni],
    outputPortSuffix: _o
)"))
                      .getConfig();

    auto dump = TidyConfigPrinter::dumpConfig(legacy);
    CHECK(dump.find(R"(checks = [
    "-style-generate-named",
    "-style-enforce-port-suffix",
    "synthesis-register-has-no-reset=error",
    "style-always-ff-blocking=error",
]
)") != std::string::npos);
    CHECK(dump.find(R"(clkNameRegexString = 'src_clk\S.*|dst_clk\S.*|clk_i')") !=
          std::string::npos);
    CHECK(dump.find("\nresetIsActiveHigh = true\n") != std::string::npos);
    CHECK(dump.find("\noutputPortSuffix = [\"_o\"]\n") != std::string::npos);
    CHECK(dump.find("\n# clkName = \"clk_i\"\n") != std::string::npos);

    checkSameConfig(legacy, parseToml(dump));
}

TEST_CASE("Converting a legacy config keeps an allowlist") {
    // Checks added in later versions must stay disabled after the conversion, so "-*" is kept
    // rather than replaced by the checks it disables today.
    auto legacy = LegacyTidyConfigParser(std::string(R"(Checks:
    -*,
    synthesis-*,
    style-no-case-x=error
)"))
                      .getConfig();

    auto dump = TidyConfigPrinter::dumpConfig(legacy);
    CHECK(dump.find(R"(checks = [
    "-*",
    "synthesis-*",
    "style-no-case-x=error",
]
)") != std::string::npos);

    auto converted = parseToml(dump);
    CHECK(converted.getCheckRules() ==
          std::vector<std::string>{"-*", "synthesis-*", "style-no-case-x=error"});
    checkSameConfig(legacy, converted);
}
