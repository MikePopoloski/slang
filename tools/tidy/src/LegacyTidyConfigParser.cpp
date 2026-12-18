// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "LegacyTidyConfigParser.h"

#include "TidyFactory.h"
#include "fmt/format.h"
#include <fstream>

#include "slang/diagnostics/Diagnostics.h"
#include "slang/util/OS.h"

template<typename T>
struct is_vector : std::false_type {};

template<typename T>
struct is_vector<std::vector<T>> : std::true_type {};

template<typename T>
inline constexpr bool is_vector_v = is_vector<T>::value;

LegacyTidyConfigParser::LegacyTidyConfigParser(const std::filesystem::path& path) {
    parserState = ParserState::Initial;
    filePath = path.string();
    std::stringstream content;
    content << std::ifstream(filePath).rdbuf();
    fileStream.str(stripComments(content.str()));
    line = 0;
    col = 0;
    parseFile();
}

LegacyTidyConfigParser::LegacyTidyConfigParser(const std::string& config) {
    parserState = ParserState::Initial;
    filePath = "raw-string";
    fileStream.str(stripComments(config));
    line = 0;
    col = 0;
    parseFile();
}

std::string LegacyTidyConfigParser::stripComments(std::string_view config) {
    std::string result;
    bool inComment = false;
    bool inQuotes = false;
    for (char c : config) {
        if (c == '\n' || c == '\r') {
            inComment = false;
            inQuotes = false;
        }
        else if (inComment) {
            continue;
        }
        else if (c == '"') {
            inQuotes = !inQuotes;
        }
        else if (c == '#' && !inQuotes) {
            inComment = true;
            continue;
        }
        result += c;
    }
    return result;
}

char LegacyTidyConfigParser::nextChar() {
    char c;
    do {
        fileStream >> std::noskipws >> c;
        if (fileStream.eof())
            return 0;
    } while (c == ' ' || c == '\t');
    col++;
#if defined(_WIN32)
    if (c == '\r' && fileStream.peek() == '\n') {
        fileStream >> std::noskipws >> c;
        col = 0;
        line++;
    }
#elif defined(_MACOS)
    if (c == '\r') {
        c = '\n';
        col = 0;
        line++;
    }
#else
    if (c == '\n') {
        col = 0;
        line++;
    }
#endif
    return c;
}

inline char LegacyTidyConfigParser::peekChar() {
    while (fileStream.peek() == ' ' || fileStream.peek() == '\t') {
        fileStream.get();
    }
    if (fileStream.eof())
        return 0;
#if defined(_WIN32)
    char ret = fileStream.peek();
    if (ret == '\r') {
        fileStream.get();
        if (fileStream.peek() == '\n') {
            ret = '\n';
        }
        fileStream.unget();
    }
    return ret;
#elif defined(_MACOS)
    char ret = fileStream.peek();
    if (ret == '\r')
        ret = '\n';
    return ret;
#else
    return static_cast<char>(fileStream.peek());
#endif
}

void LegacyTidyConfigParser::parseFile() {
    while (!fileStream.eof()) {
        switch (parserState) {
            case ParserState::Initial:
                parseInitial();
                break;
            case ParserState::ParsingChecks:
                parseChecks();
                break;
            case ParserState::ParsingCheckConfigs:
                parseCheckConfigs();
                break;
        }
    }
}

void LegacyTidyConfigParser::parseInitial() {
    // Skip blank lines (e.g. left by comments) before a section
    while (peekChar() == '\n')
        nextChar();
    if (fileStream.eof())
        return;

    char currentChar = peekChar();
    if (currentChar == 0)
        reportErrorAndExit("Unexpected end of file");

    if (!isalpha(currentChar))
        reportErrorAndExit(
            fmt::format("Unexpected token with ascii_code ({}): {}", +currentChar, currentChar));

    std::string str;
    currentChar = readIf(str, isalpha);

    if (currentChar != ':')
        reportErrorAndExit(fmt::format("Expected token: ':', found: (ASCIICode: {}){}",
                                       +currentChar, currentChar));

    if (auto keyword = keywords.find(str); keyword != keywords.end()) {
        switch (keyword->second) {
            case Keywords::ChecksKeyword:
                parserState = ParserState::ParsingChecks;
                break;
            case Keywords::CheckConfigs:
                parserState = ParserState::ParsingCheckConfigs;
                break;
        }
    }
    else {
        reportErrorAndExit(fmt::format("Expected a keyword found: {}", str));
    }
}

auto LegacyTidyConfigParser::getSeverity(std::string const& name)
    -> std::optional<slang::DiagnosticSeverity> {
    if (name.empty())
        return std::nullopt;
    if (name == "ignored")
        return slang::DiagnosticSeverity::Ignored;
    if (name == "note")
        return slang::DiagnosticSeverity::Note;
    if (name == "warning")
        return slang::DiagnosticSeverity::Warning;
    if (name == "error")
        return slang::DiagnosticSeverity::Error;
    if (name == "fatal")
        return slang::DiagnosticSeverity::Fatal;
    reportErrorAndExit(
        fmt::format("Invalid severity '{}', expected ignored, note, warning or error", name));
    return std::nullopt;
}

void LegacyTidyConfigParser::parseChecks() {
    while (!fileStream.eof()) {
        TidyConfig::CheckStatus newCheckState = TidyConfig::CheckStatus::ENABLED;
        bool checkGroupParsed = false;
        bool ruleParsed = false;
        std::string checkGroup;
        std::string checkName;

        // Get the first char
        char currentChar = nextChar();

        // If it is a new line ignore it and get the following char
        while (currentChar == '\n')
            currentChar = nextChar();

        if (currentChar == '-')
            newCheckState = TidyConfig::CheckStatus::DISABLED;
        else if (isalpha(currentChar))
            checkGroup.push_back(currentChar);
        else if (currentChar == '*') {
            toggleAllChecks(TidyConfig::CheckStatus::ENABLED);
            currentChar = nextChar();
            if (currentChar == '\n' || currentChar == 0) {
                while (peekChar() == '\n')
                    nextChar();
                parserState = LegacyTidyConfigParser::ParserState::Initial;
                return;
            }
            else if (currentChar == ',') {
                currentChar = nextChar();
                if (currentChar != '\n') {
                    reportErrorAndExit(fmt::format("Expected new line but found: ({}){}",
                                                   +currentChar, currentChar));
                }
                continue;
            }
            else {
                reportErrorAndExit(
                    fmt::format("Expected ',' but found: ({}){}", +currentChar, currentChar));
            }
        }
        else {
            reportErrorAndExit(fmt::format("Expected '-' or '*' or a letter but found: ({}){}",
                                           +currentChar, currentChar));
        }

        // Parse second char
        currentChar = nextChar();

        if (currentChar == '*') {
            if (checkGroup.size())
                reportErrorAndExit("Unexpected '*'");
            ruleParsed = true;
            toggleAllChecks(TidyConfig::CheckStatus::DISABLED);
        }
        else if (currentChar == '-')
            checkGroupParsed = true;
        else if (isalpha(currentChar))
            checkGroup.push_back(currentChar);
        else {
            reportErrorAndExit(fmt::format("Expected '*' or a letter but found: ({}){}",
                                           +currentChar, currentChar));
        }

        if (ruleParsed) {
            currentChar = nextChar();
            if (currentChar == '\n' || currentChar == 0) {
                while (peekChar() == '\n')
                    nextChar();
                parserState = LegacyTidyConfigParser::ParserState::Initial;
                return;
            }
            else if (currentChar != ',') {
                reportErrorAndExit(
                    fmt::format("Expected ',' but found: ({}){}", +currentChar, currentChar));
            }
            continue;
        }

        // Parse group name
        while (!checkGroupParsed) {
            currentChar = nextChar();
            if (currentChar == '-')
                checkGroupParsed = true;
            else if (isalpha(currentChar))
                checkGroup.push_back(currentChar);
            else {
                reportErrorAndExit(fmt::format("Expected '-' or a letter but found: ({}){}",
                                               +currentChar, currentChar));
            }
        }

        // Parse check name
        std::string severity;
        auto readSeverity = [&]() {
            while (currentChar != '\n' && currentChar != ',' && currentChar != 0) {
                severity += currentChar;
                currentChar = nextChar();
            }
        };
        bool checkParsed = false;
        bool checkGroupSet = false;
        auto toggleChecks = [&]() {
            if (checkGroupSet) {
                toggleAllGroupChecks(checkGroup, newCheckState, getSeverity(severity));
                checkGroupSet = false;
            }
            else {
                toggleCheck(checkGroup, checkName, newCheckState, getSeverity(severity));
            }
        };
        currentChar = nextChar();
        while (true) {
            if (currentChar == ',') {
                toggleChecks();
                checkParsed = true;
                if (nextChar() != '\n') {
                    reportErrorAndExit(fmt::format("Expected new line but found: ({}){}",
                                                   +currentChar, currentChar));
                }
                // Done.
                break;
            }
            else if (currentChar == '*') {
                if (checkName.size())
                    reportErrorAndExit("Unexpected '*'");
                checkGroupSet = true;
                currentChar = nextChar();
            }
            else if (isalpha(currentChar) || currentChar == '-') {
                checkName.push_back(currentChar);
                currentChar = nextChar();
            }
            else if (currentChar == '=') {
                currentChar = nextChar();
                readSeverity();
            }
            else if (currentChar == '\n' || currentChar == 0) {
                while (peekChar() == '\n')
                    nextChar();
                if (!checkParsed) {
                    toggleChecks();
                }
                parserState = ParserState::Initial;
                return;
            }
            else {
                reportErrorAndExit(fmt::format("Unexpected ({}){}", +currentChar, currentChar));
            }
        }
    }
}

void LegacyTidyConfigParser::parseCheckConfigs() {
    while (!fileStream.eof()) {
        // Parse optional newlines
        while (peekChar() == '\n')
            nextChar();
        if (fileStream.eof())
            return;

        // Parse option name
        std::string optionName;
        char currentChar = readIf(optionName, isalpha);

        if (currentChar != ':') {
            reportErrorAndExit(fmt::format("Expected ':' or a letter but found ({}){}",
                                           +currentChar, currentChar));
        }

        // Parse multiple option values
        std::vector<std::string> optionValues;

        auto isRegexMeta = [](char c) {
            return c == '.' || c == '^' || c == '$' || c == '*' || c == '+' || c == '?' ||
                   c == '{' || c == '}' || c == '[' || c == ']' || c == '\\' || c == '|' ||
                   c == '(' || c == ')' || c == '-';
        };

        auto isOptionValueChar = [](char c) { return isalnum(c) || c == '_'; };
        auto isRegexOptionValueChar = [&](char c) {
            return isalnum(c) || isRegexMeta(c) || c == '_';
        };

        if (peekChar() == '[') {
            currentChar = nextChar(); // skip '['

            do {
                std::string optionValue;
                currentChar = readIf(optionValue, isOptionValueChar);
                if (!optionValue.empty())
                    optionValues.emplace_back(optionValue);
            } while (currentChar == ',');

            if (currentChar != ']') {
                reportErrorAndExit(
                    fmt::format("Expected ']' but found ({}){}", +currentChar, currentChar));
            }
            currentChar = nextChar();
        }
        else if (peekChar() == '"') {
            currentChar = nextChar(); // skip '"'

            std::string optionValue;
            currentChar = readIf(optionValue, isRegexOptionValueChar);
            if (!optionValue.empty())
                optionValues.emplace_back((optionValue));

            if (currentChar != '"') {
                reportErrorAndExit(
                    fmt::format("Expected '\"' but found ({}){}", +currentChar, currentChar));
            }
            currentChar = nextChar();
        }
        else { // Parse single option value
            std::string optionValue;
            currentChar = readIf(optionValue, isOptionValueChar);
            optionValues.emplace_back(optionValue);
        }

        if (currentChar == ',') {
            setCheckConfig(optionName, optionValues);
            if (nextChar() != '\n') {
                reportErrorAndExit(
                    fmt::format("Expected new line but found: ({}){}", +currentChar, currentChar));
            }
        }
        else if (currentChar == '\n' || currentChar == 0) {
            while (peekChar() == '\n')
                nextChar();
            setCheckConfig(optionName, optionValues);
            parserState = ParserState::Initial;
            return;
        }
        else {
            reportErrorAndExit(fmt::format("Expected ',' new line or a letter but found ({}){}",
                                           +currentChar, currentChar));
        }
    }
}

void LegacyTidyConfigParser::toggleAllChecks(TidyConfig::CheckStatus status) {
    config.toggleAl(status);
}

void LegacyTidyConfigParser::toggleAllGroupChecks(
    const std::string& groupName, TidyConfig::CheckStatus status,
    std::optional<slang::DiagnosticSeverity> severity) {
    auto kind = slang::tidyKindFromStr(groupName);
    if (!kind)
        reportErrorAndExit(fmt::format("Group {} does not exist", groupName));

    config.toggleGroup(kind.value(), status, severity);
}

void LegacyTidyConfigParser::toggleCheck(const std::string& groupName, const std::string& checkName,
                                         TidyConfig::CheckStatus status,
                                         std::optional<slang::DiagnosticSeverity> severity) {
    if (checkName.empty()) {
        reportWarning(fmt::format(
            "Empty check name in group {0}, you can toggle the whole group with {0}-*", groupName));
        return;
    }

    auto kind = slang::tidyKindFromStr(groupName);
    if (!kind)
        reportErrorAndExit(fmt::format("Group {} does not exist", groupName));
    auto name = resolveCheckName(checkName);
    bool found = !name.empty() && config.toggleCheck(kind.value(), name, status, severity);

    if (!found) {
        reportWarning(
            fmt::format("Check name {} does not exist in group {}", checkName, groupName));
        return;
    }

    auto lowerName = checkName;
    std::transform(lowerName.begin(), lowerName.end(), lowerName.begin(), ::tolower);
    if (auto canonical = unformatCheckName(name); lowerName != canonical) {
        reportWarning(fmt::format("Check name {0}-{1} is deprecated, use {0}-{2} instead",
                                  groupName, checkName, canonical));
    }
}

void LegacyTidyConfigParser::parseConfigValue(std::string& config, std::string&& configValue) {
    config = std::move(configValue);
}

void LegacyTidyConfigParser::parseConfigValue(bool& config, std::string&& configValue) {
    std::transform(configValue.begin(), configValue.end(), configValue.begin(), ::tolower);
    if (configValue == "true" || configValue == "false") {
        config = configValue == "true";
    }
    else if (configValue == "1" || configValue == "0") {
        config = configValue == "1";
    }
    else {
        reportErrorAndExit(fmt::format("Expected boolean expression but got '{}'", configValue));
    }
}

void LegacyTidyConfigParser::setCheckConfig(const std::string& configName,
                                            std::vector<std::string> configValues) {
    SLANG_TRY {
        config.visitConfig(configName, [&](auto& v) {
            if constexpr (is_vector_v<std::remove_cvref_t<decltype(v)>>) {
                parseConfigValue(v, std::move(configValues));
            }
            else {
                if (configValues.size() != 1) {
                    reportErrorAndExit(
                        fmt::format("Expected one configuration value for '{}' but got {}",
                                    configName, configValues.size()));
                }
                parseConfigValue(v, std::move(configValues.front()));
            }
        });
    }
    SLANG_CATCH(std::invalid_argument & exception) {
#if __cpp_exceptions
        reportWarning(exception.what());
#endif
    }
}

void LegacyTidyConfigParser::reportErrorAndExit(const std::string& str) const {
    slang::OS::printE(fmt::format("Error while parsing slang-tidy config: {} "
                                  "{}:{}\n\t{}\n",
                                  filePath, line, col, str));
    exit(1);
}

void LegacyTidyConfigParser::reportWarning(const std::string& str) const {
    slang::OS::print(fmt::format("Warning while parsing slang-tidy config: {} "
                                 "{}:{}\n\t{}\n",
                                 filePath, line, col, str));
}

std::string LegacyTidyConfigParser::resolveCheckName(const std::string& checkName) {
    auto normalize = [](const std::string& name) {
        std::string result;
        for (char ch : name) {
            if (ch != '-')
                result += static_cast<char>(::tolower(ch));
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

std::string LegacyTidyConfigParser::unformatCheckName(const std::string& name) {
    std::string result;

    for (size_t i = 0; i < name.size(); i++) {
        char ch = name[i];
        if (std::isupper(ch)) {
            // Start a new word at each capital letter, except inside an acronym:
            // AlwaysFFBlocking is always-ff-blocking and OnlyANSIPortDecl is
            // only-ansi-port-decl.
            bool prevUpper = i > 0 && std::isupper(name[i - 1]);
            bool nextLower = i + 1 < name.size() && std::islower(name[i + 1]);
            if (!result.empty() && (!prevUpper || nextLower))
                result += '-';
            result += static_cast<char>(std::tolower(ch));
        }
        else {
            result += ch;
        }
    }

    return result;
}
