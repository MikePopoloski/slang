//------------------------------------------------------------------------------
//! @file CommandLine.h
//! @brief Command line argument parsing support
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include <cctype>
#include <deque>
#include <filesystem>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <variant>
#include <vector>

#include "slang/text/SourceLocation.h"
#include "slang/util/Enum.h"
#include "slang/util/SmallVector.h"
#include "slang/util/String.h"
#include "slang/util/Util.h"

namespace slang {

/// Specifies flags that can apply to command line options.
enum class CommandLineFlags {
    /// No special flags.
    None = 0,

    /// The option is for a file path, which should be translated
    /// relative to @a ParseOptions::basePath when set, or the
    /// current working directory otherwise.
    FilePath = 1,

    /// For list options, allow specifying multiple values in
    /// a single entry via a comma-separated list.
    CommaList = 2
};
SLANG_BITMASK(CommandLineFlags, CommaList)

/// Command line argument parser.
///
/// Arguments are parsed in the general style of GNU longopts.
/// Each option name can be any combination of short and long form,
/// where short forms start with a single dash and are a single letter,
/// and long forms start with a double dash and can be multiple letters.
///
/// All options (besides boolean flags) require a value to be passed as well.
/// Values can be passed as whitespace separated strings. For example:
/// `-f 1 --long 2`
///
/// For long form names, values can be passed with an '=' sign followed by
/// the value instead:
/// `--long=2`
///
/// For short form names, values can be passed directly adjacent in the string,
/// no whitespace required:
/// `-f1`
///
/// Groups of short form names can be combined together. The final short
/// form name in such a group can have an adjacent value:
/// `-abcf1`
///
/// Options can alternatively begin with a '+', in which case they are
/// always long form, and expect their value(s) to come separated by
/// additional '+' signs. For example:
/// `+opt+val1+val2`
///
/// A standalone double dash, "--", indicates that all further elements of
/// the command line are to be considered positional and not parsed as options.
/// A single dash, "-", is always considered to be a positional argument.
///
/// If a provided option on the command line does not match any registered name,
/// an error is reported. If the name is "close" to one of the registered names,
/// the error will provide a helpful "did you mean" hint.
///
class SLANG_EXPORT CommandLine {
public:
    /// Register a flag with @a name that will be parsed as a boolean value,
    /// setting to `true` if no value is provided, and otherwise accepting
    /// the strings "true", "True", "false", and "False" for longform values.
    /// If the flag is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<bool>& value, std::string_view desc,
             bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as an int32.
    /// If the option is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<int32_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a uint32.
    /// If the option is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<uint32_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as an int64.
    /// If the option is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<int64_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a uint64.
    /// If the option is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<uint64_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a double.
    /// If the option is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<double>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a string.
    /// If the option is not provided on a command line, the value will remain unset.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::optional<std::string>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a list of int32s.
    /// If the option is not provided on a command line, the value will remain an empty vector.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::vector<int32_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a list of uint32s.
    /// If the option is not provided on a command line, the value will remain an empty vector.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::vector<uint32_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a list of int64s.
    /// If the option is not provided on a command line, the value will remain an empty vector.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::vector<int64_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a list of uint64s.
    /// If the option is not provided on a command line, the value will remain an empty vector.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::vector<uint64_t>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a list of doubles.
    /// If the option is not provided on a command line, the value will remain an empty vector.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::vector<double>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a list of strings.
    /// If the option is not provided on a command line, the value will remain an empty vector.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, std::vector<std::string>& value, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    using OptionStrCallback = std::function<std::string(std::string_view)>;

    /// Register an option with @a name that will be parsed as a string and
    /// forwarded to the given @a cb callback function for handling.
    /// If the option is not provided on a command line, the callback
    /// will never be invoked.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param cb a callback that will be invoked if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, OptionStrCallback cb, std::string_view desc,
             std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    using OptionBoolCallback = std::function<std::string(bool)>;

    /// Register an option with @a name that will be parsed as a boolean and
    /// forwarded to the given @a cb callback function for handling.
    /// If the option is not provided on a command line, the callback
    /// will never be invoked.
    ///
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param cb a callback that will be invoked if the option is provided
    /// @param desc a human-friendly description for printing help text
    /// @param flags additional flags that control how the option behaves
    void add(std::string_view name, OptionBoolCallback cb, std::string_view desc,
             bitmask<CommandLineFlags> flags = {});

    /// Register an option with @a name that will be parsed as a string enum value.
    /// The string will be matched against the available enum values using the kebab case name
    /// created from their toString() representation. If the option is not provided on a command
    /// line, the value will remain unset.
    ///
    /// @tparam T the type of the enum value
    /// @tparam Traits a traits class, typically generated as T_traits by the SLANG_ENUM macro
    /// @param name a comma separated list of long form and short form names
    ///             (including the dashes) that are accepted for this option
    /// @param value a value that will be set if the option is provided
    /// @param desc a human-friendly description for printing help text. Valid options will be
    ///             appended to this documentation if given.
    /// @param valueName an example name for the value when printing help text
    /// @param flags additional flags that control how the option behaves
    template<typename T, typename Traits>
    void addEnum(std::string_view name, std::optional<T>& value, std::string_view desc,
                 std::string_view valueName = {}, bitmask<CommandLineFlags> flags = {});

    /// Sets the group into which subsequently registered options will be placed
    /// for the purpose of organizing help text output. All options added after a
    /// call to this function will be associated with the given @a name until it is
    /// changed by another call. Passing an empty string reverts to the default,
    /// ungrouped section.
    ///
    /// Groups are displayed in help text in the order in which they are first seen.
    /// Grouping has no effect on how options are parsed.
    ///
    /// @param name the name of the group to place subsequently added options into
    void setGroup(std::string_view name);

    /// Set a variable that will receive any positional arguments provided
    /// on the command line. They will be returned as a list of strings.
    ///
    /// @param values a vector of strings that will contain all provided
    ///               positional arguments
    /// @param valueName for including in the help text
    /// @param flags additional flags that control how the option behaves
    /// @note only one variable or callback be set to receive positional arguments
    void setPositional(std::vector<std::string>& values, std::string_view valueName,
                       bitmask<CommandLineFlags> flags = {});

    /// Set a callback that will receive any positional arguments provided
    /// on the command line.
    ///
    /// @param cb a callback that will be invoked for each position argument
    /// @param valueName for including in the help text
    /// @param flags additional flags that control how the option behaves
    /// @note only one variable or callback be set to receive positional arguments
    void setPositional(const OptionStrCallback& cb, std::string_view valueName,
                       bitmask<CommandLineFlags> flags = {});

    /// Adds a command that will be ignored if encountered during argument parsing.
    ///
    /// @param value a string containing a single comma-separated "name,value" pair,
    ///              where the name is the argument to ignore (including any leading
    ///              '+' and '-' characters) and the value is an integer indicating the
    ///              (possibly zero) number of arguments to ignore following it in the
    ///              argument list.
    /// @returns a string containing an error message if the @a value is malformed.
    std::string addIgnoreCommand(std::string_view value);

    /// Adds a command that will be renamed to one of the existing commands already registered.
    ///
    /// @param value a string containing a single comma-separated "from,to" pair, where the
    ///              "from" is the command that should be renamed whenever encountered in the
    ///              argument list (including any leading '+' and '-' characters), and "to" is
    ///              the new name it should have.
    /// @returns a string containing an error message if the @a value is malformed.
    std::string addRenameCommand(std::string_view value);

    /// Represents an error encountered while parsing command line arguments.
    struct Error {
        /// A human-readable error message.
        std::string message;

        /// The source location of the argument that caused the error,
        /// if the command line string was provided via a SourceBuffer.
        /// Otherwise this will be an empty / invalid value.
        SourceLocation location;
    };

    /// Contains various options to control parsing of command flags.
    struct ParseOptions {
        /// If set to true, comments will be parsed and ignored.
        /// Comments start with '#' or '//' for line comments and
        /// '/*' and '*/' for block comments.
        bool supportComments = false;

        /// If set to true, don't consider the first argument
        /// to be the name of the program.
        bool ignoreProgramName = false;

        /// If set to true, expand any environment variables found,
        /// with the supported forms $VAR, $(VAR), and ${VAR}.
        bool expandEnvVars = false;

        /// If set to true, don't issue an error if a duplicate
        /// argument setter is found. A value set by such a parse is
        /// replaced by one from a later parse that does not set this,
        /// which is how the command line overrides a command file.
        bool ignoreDuplicates = false;

        /// If set, the command line string is associated with this source buffer,
        /// allowing errors to carry SourceLocation information.
        SourceBuffer sourceBuffer;

        /// Optional base directory used to resolve relative paths passed to
        /// options marked with @a CommandLineFlags::FilePath.
        std::optional<std::filesystem::path> basePath;

        ParseOptions() {}
    };

    /// Parse the provided command line (C-style).
    /// @return true on success, false if any errors occur.
    bool parse(int argc, const char* const argv[], const ParseOptions& options = {});

    /// Parse the provided command line (space delimited, with handling of
    /// quoted arguments).
    /// @return true on success, false if an errors occurs.
    bool parse(std::string_view argList, const ParseOptions& options = {});

    /// Parse the provided command line (as a pre-separated list of strings).
    /// @return true on success, false if an errors occurs.
    bool parse(std::span<const std::string_view> args, const ParseOptions& options = {});

    /// Gets the name of the program, parsed out of the first item on the command line.
    std::string_view getProgramName() const { return programName; }

    /// Manually set the program name for later use in help text.
    void setProgramName(std::string_view name) { programName = name; }

    /// Gets the set of errors that were encountered when parsing command line options.
    std::span<const Error> getErrors() const { return errors; }

    /// Gets the source location of the option currently being applied, if any.
    /// This is only meaningful when called from within an option callback,
    /// and is useful for attaching location information to diagnostics
    /// issued by the callback itself.
    SourceLocation getCurrentLocation() const { return currentLocation; }

    /// Gets a string representing program help text, based on registered flags.
    /// @a overview text is a human friendly description of what the program does.
    /// Option descriptions are word-wrapped to @a maxWidth columns; if @a maxWidth
    /// is 0 the current terminal width is queried, falling back to a default when
    /// it can't be determined.
    std::string getHelpText(std::string_view overview, size_t maxWidth = 0) const;

    /// Gets a list of help options based on registered flags.
    std::vector<std::pair<std::string, std::string>> getHelpOptions() const;

private:
    using OptionStorage =
        std::variant<std::optional<bool>*, std::optional<int32_t>*, std::optional<uint32_t>*,
                     std::optional<int64_t>*, std::optional<uint64_t>*, std::optional<double>*,
                     std::optional<std::string>*, std::vector<int32_t>*, std::vector<uint32_t>*,
                     std::vector<int64_t>*, std::vector<uint64_t>*, std::vector<double>*,
                     std::vector<std::string>*, OptionStrCallback, OptionBoolCallback>;

    class Option {
    public:
        CommandLine& parent;
        OptionStorage storage;
        std::string desc;
        std::string valueName;
        std::string allArgNames;
        std::string group;
        bitmask<CommandLineFlags> flags;

        // Set for a string callback registered by addEnum, which stores a single value.
        bool isEnum = false;

        // Whether a parse that does not ignore duplicates (the command line, as
        // opposed to a command file) has given this option a value.
        bool setOnCommandLine = false;

        explicit Option(CommandLine& parent) : parent(parent) {}

        bool expectsValue() const;

        void set(std::string_view name, std::string_view value, const ParseOptions& options,
                 SourceLocation loc);

    private:
        void set(std::optional<bool>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::optional<int32_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::optional<uint32_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::optional<int64_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::optional<uint64_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::optional<double>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::optional<std::string>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::vector<int32_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::vector<uint32_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::vector<int64_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::vector<uint64_t>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::vector<double>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(std::vector<std::string>& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(OptionStrCallback& target, std::string_view name, std::string_view value,
                 SourceLocation loc);
        void set(OptionBoolCallback& target, std::string_view name, std::string_view value,
                 SourceLocation loc);

        std::optional<bool> parseBool(std::string_view name, std::string_view value,
                                      SourceLocation loc);
        std::optional<double> parseDouble(std::string_view name, std::string_view value,
                                          SourceLocation loc);

        template<typename T>
        std::optional<T> parseInt(std::string_view name, std::string_view value,
                                  SourceLocation loc);

        template<typename T>
        void setIntList(std::vector<T>& target, std::string_view name, std::string_view value,
                        SourceLocation loc);

        template<typename T>
        static constexpr bool allowValue(const std::optional<T>& target) {
            return !target.has_value();
        }

        template<typename T>
        static constexpr bool allowValue(const std::vector<T>&) {
            return true;
        }
    };
    friend class Option;

    struct ArgToken {
        std::string_view str;
        SourceLocation loc;
    };

    class TokenBuilder {
    public:
        explicit TokenBuilder(SourceBuffer buffer) : buffer(buffer) {}

        void append(const char* ptr);
        void append(const char* ptr, const std::string& value);
        void finish();

        bool isPending() const { return hasArg; }
        void setPending(const char* ptr);

        std::span<const ArgToken> getTokens() const { return tokens; }

        void setOverrideLoc(const char* ptr);
        void clearOverrideLoc();

    private:
        std::string current;
        bool hasArg = false;
        std::deque<std::string> storage;
        SmallVector<ArgToken, 8> tokens;
        SourceBuffer buffer;
        std::optional<SourceLocation> overrideLoc;
    };

    Option& addInternal(std::string_view name, OptionStorage storage, std::string_view desc,
                        std::string_view valueName, bitmask<CommandLineFlags> flags);

    void tokenize(std::string_view argList, const ParseOptions& options, TokenBuilder& builder);

    bool parseImpl(std::span<const ArgToken> args, const ParseOptions& options);

    void handleArg(std::string_view arg, Option*& expectingVal, ArgToken& expectingValToken,
                   bool& hadUnknowns, const ParseOptions& options, SourceLocation loc);

    void handlePlusArg(std::string_view arg, const ParseOptions& options, bool& hadUnknowns,
                       SourceLocation loc);

    // Converts CamelCase strings to kebab-case (e.g. "SimpleTrivia" -> "simple-trivia").
    static std::string toKebabCase(std::string_view str);

    Option* findOption(std::string_view arg, std::string_view& value) const;
    Option* tryGroupOrPrefix(std::string_view& arg, std::string_view& value,
                             const ParseOptions& options, SourceLocation loc);
    std::string findNearestMatch(std::string_view arg) const;
    void addError(std::string msg, SourceLocation loc);

    std::shared_ptr<Option> positional;
    std::map<std::string, std::shared_ptr<Option>> optionMap;
    std::vector<std::shared_ptr<Option>> orderedOptions;

    // A map of commands to be ignored.
    // key is the command name (including any leading +/- symbols)
    // value is an the number of arguments to be skipped (int)
    // If argument begins with a '+' then matching will ignore anything after a 2nd '+'
    // so that +vendorXYZ+vendorARG can be ignored by matching against +vendorXYZ
    std::map<std::string, int> cmdIgnore;

    // A map of commands to be renamed, pointing to new name
    // key is the vendor command name (including any leading +/- symbols)
    // value is the command name to be used instead
    std::map<std::string, std::string> cmdRename;

    std::string programName;
    std::string currentGroup;
    std::vector<Error> errors;
    SourceLocation currentLocation;
};

template<typename T, typename Traits>
void CommandLine::addEnum(std::string_view name, std::optional<T>& value, std::string_view desc,
                          std::string_view valueName, bitmask<CommandLineFlags> flags) {
    static_assert(Traits::values.size() > 0,
                  "Traits::values must be defined with at least one value");

    // Helper to build comma-separated list of valid options
    auto buildValidOptionsList = [] {
        std::string validOptions;
        for (auto enumVal : Traits::values) {
            if (!validOptions.empty())
                validOptions += ", ";
            validOptions += '\'';
            validOptions += CommandLine::toKebabCase(toString(enumVal));
            validOptions += '\'';
        }
        return validOptions;
    };

    auto parseValue = [&](std::string_view str) {
        // Iterate through all possible enum values and find a match
        for (auto enumVal : Traits::values) {
            std::string kebabName = CommandLine::toKebabCase(toString(enumVal));
            if (kebabName == str) {
                value = enumVal;
                return std::string{};
            }
        }

        return "invalid value '" + std::string(str) +
               "', valid options are: " + buildValidOptionsList();
    };

    // Build description with valid options listed
    std::string validOptions = buildValidOptionsList();
    std::string fullDesc = std::string(desc);
    if (!validOptions.empty()) {
        if (!fullDesc.empty()) {
            fullDesc += ". ";
        }
        fullDesc += "Valid options: " + validOptions;
    }

    addInternal(name, OptionStrCallback(parseValue), fullDesc, valueName, flags).isEnum = true;
}

} // namespace slang
