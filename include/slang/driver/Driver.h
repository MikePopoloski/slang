//------------------------------------------------------------------------------
//! @file Driver.h
//! @brief Top-level handler for processing arguments and
//! constructing a compilation for a CLI tool.
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#pragma once

#include "slang/ast/Compilation.h"
#include "slang/diagnostics/DiagnosticClient.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/driver/CompatSettings.h"
#include "slang/driver/SourceLoader.h"
#include "slang/parsing/LexerFacts.h"
#include "slang/text/Path.h"
#include "slang/text/SourceManager.h"
#include "slang/util/Bag.h"
#include "slang/util/CommandLine.h"
#include "slang/util/ConcurrentMap.h"
#include "slang/util/Function.h"
#include "slang/util/LanguageVersion.h"
#include "slang/util/OS.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/Util.h"

namespace slang {

class JsonDiagnosticClient;
class JsonWriter;
class TextDiagnosticClient;
class ThreadPool;
enum class ShowHierarchyPathOption;

} // namespace slang

namespace slang::syntax {
class SyntaxTree;
}

namespace slang::ast {

class Compilation;
enum class CompilationFlags;

} // namespace slang::ast

namespace slang::analysis {

struct AnalysisOptions;
class AnalysisManager;
enum class AnalysisFlags;

} // namespace slang::analysis

namespace slang::driver {

class UserDefinedSubroutine;

/// Flags that control output behavior when running the preprocessor directly.
enum class SLANG_EXPORT PreprocessOutputFlags {
    /// No flags specified.
    None = 0,

    /// Include comments in the output. If not set, comments are
    /// stripped.
    IncludeComments = 1 << 0,

    /// Include directives that still affect how the output is compiled, such as
    /// timescale and default_nettype. Macro definitions and conditional directives
    /// are evaluated and never included. If not set, all directives are stripped.
    IncludeDirectives = 1 << 1,

    /// Obfuscate identifiers in the output by replacing them with
    /// randomized alphanumeric strings.
    ObfuscateIds = 1 << 2,

    /// Obfuscated identifiers will be generated with a fixed
    /// randomization seed, meaning they will be the same every
    /// time the program is run. Used for testing.
    UseFixedObfuscationSeed = 1 << 3,

    /// Include source file and line comments in the output.
    IncludeSourceInfo = 1 << 4,

    /// Emit line directives that preserve source file names and line numbers.
    /// Can be combined with IncludeSourceInfo to also emit source comments.
    EmitLineDirectives = 1 << 5
};
SLANG_BITMASK(PreprocessOutputFlags, EmitLineDirectives)

/// Options that control writing dependency files via @a Driver::writeDepFiles.
struct SLANG_EXPORT DepFileOptions {
    /// Optional target name to include when writing dependency files.
    std::optional<std::string> depfileTarget;

    /// If true, trim unreferenced files before generating dependency lists.
    std::optional<bool> depfileTrim;

    /// If true, topologically sort files before generating dependency lists.
    std::optional<bool> depfileSort;

    /// Output path for a dependency file containing all dependencies.
    std::optional<std::string> allDepfile;

    /// Output path for a dependency file containing include file dependencies.
    std::optional<std::string> includeDepfile;

    /// Output path for a dependency file containing module source file dependencies.
    std::optional<std::string> moduleDepfile;

    /// Returns true if any dependency file outputs have been requested.
    bool anyRequested() const { return allDepfile || includeDepfile || moduleDepfile; }
};

/// @brief A top-level class that handles argument parsing, option preparation,
/// and invoking various parts of the slang compilation process.
///
/// This is exposed as a convenience wrapper around the various components
/// that could otherwise be used on their own.
///
/// A typical compilation flow using the driver looks as follows:
///
/// @code{.cpp}
/// Driver driver;
/// driver.addStandardArgs();
/// if (!driver.parseCommandLine(someStr)) { ...error }
/// if (!driver.processOptions()) { ...error }
/// if (!driver.parseAllSources()) { ...error }
/// if (!driver.runFullCompilation()) { ...error }
/// else { ...success }
/// @endcode
///
class SLANG_EXPORT Driver {
private:
    // This exists to ensure we get a Compilation object created prior to anything else,
    // such as the DiagnosticEngine, which wants a Compilation to register callbacks
    // for printing symbol paths.
    ast::Compilation defaultComp;

public:
    /// The command line object that will be used to parse
    /// arguments if the @a parseCommandLine method is called.
    CommandLine cmdLine;

    /// The source manager that holds all loaded source files.
    SourceManager sourceManager;

    /// The diagnostics engine that will be used to report diagnostics.
    DiagnosticEngine diagEngine;

    /// The text diagnostics client that will be used to render diagnostics.
    std::shared_ptr<TextDiagnosticClient> textDiagClient;

    /// The (optional) JSON diagnostics client that will be used to render diagnostics.
    std::shared_ptr<JsonDiagnosticClient> jsonDiagClient;

    /// The object that handles loading and parsing source files.
    SourceLoader sourceLoader;

    /// A shared thread pool for doing work in parallel.
    /// Created on demand when threading is enabled, otherwise left null.
    std::shared_ptr<ThreadPool> threadPool;

    /// A list of syntax trees that have been parsed.
    std::vector<std::shared_ptr<syntax::SyntaxTree>> syntaxTrees;

    /// The version of the SystemVerilog language to use.
    LanguageVersion languageVersion = LanguageVersion::Default;

    /// A container for various options that can be parsed and applied
    /// to the compilation process.
    struct SLANG_EXPORT Options {
        /// The version of the SystemVerilog language to use.
        std::optional<std::string> languageVersion;

        /// @name Preprocessing
        /// @{

        /// The maximum depth of included files before an error is issued.
        std::optional<uint32_t> maxIncludeDepth;

        /// A list of macros that should be defined in each compilation unit.
        std::vector<std::string> defines;

        /// A list of macros that should be undefined in each compilation unit.
        std::vector<std::string> undefines;

        /// A list of mappings, each of the form <old>=<new>, that replace a path
        /// prefix in the file names that the `__FILE__` macro expands to.
        std::vector<std::string> macroPrefixMaps;

        /// If true, library files will inherit macro definitions from primary source files.
        std::optional<bool> librariesInheritMacros;

        /// If true, the preprocessor will support legacy protected envelope directives,
        /// for compatibility with old Verilog tools.
        std::optional<bool> enableLegacyProtect;

        /// A set of preprocessor directives to be ignored.
        std::vector<std::string> ignoreDirectives;

        /// A set of options controlling translate-off comment directives.
        std::vector<std::string> translateOffOptions;

        /// A list of mappings from file patterns to language keyword versions.
        std::vector<std::pair<std::string, parsing::KeywordVersion>> keywordMapping;

        /// Disables "local" include path lookup, where include directives search
        /// relative to the file containing the directive first.
        std::optional<bool> disableLocalIncludes;

        /// If true, user-specified include directories (+incdir/-I) are searched before
        /// the local directory of the file containing the include directive, matching the
        /// behavior of VCS and similar simulators.
        std::optional<bool> incDirFirst;

        /// If true, the preprocessor will allow trailing spaces after the continuation character
        /// in macro definitions.
        std::optional<bool> allowMacroTrailingSpace;

        /// If true, the preprocessor will allow whitespace between the grave
        /// character and the name of a directive or macro usage.
        std::optional<bool> allowDirectiveSpace;

        /// If true, a carriage return that is not followed by a newline does not
        /// end a line comment or string literal.
        std::optional<bool> allowBareCR;

        /// If true, the preprocessor will print the name and kind of each file
        /// as it is parsed.
        std::optional<bool> showParsedFiles;

        /// @}
        /// @name Parsing
        /// @{

        /// The maximum call stack depth of parsing before an error is issued.
        std::optional<uint32_t> maxParseDepth;

        /// The maximum number of lexer errors that can be encountered before giving up.
        std::optional<uint32_t> maxLexerErrors;

        /// The number of threads to use for parsing.
        std::optional<uint32_t> numThreads;

        /// If true, the preprocessor will assume that a missing end of scope token for a
        /// module/program/package/class inside an include file with protected code has the
        /// end of scope token inside the protected code.
        std::optional<bool> allowMissingProtectedScopeEnd;

        /// @}
        /// @name Compilation
        /// @{

        /// The maximum depth of nested module instances (and interfaces/programs),
        /// to detect infinite recursion.
        std::optional<uint32_t> maxInstanceDepth;

        /// The maximum number of steps that will be taken when expanding a single
        /// generate construct, to detect infinite loops.
        std::optional<uint32_t> maxGenerateSteps;

        /// The maximum depth of nested function calls in constant expressions,
        /// to detect infinite recursion.
        std::optional<uint32_t> maxConstexprDepth;

        /// The maximum number of steps to allow when evaluating a constant expressions,
        /// to detect infinite loops.
        std::optional<uint32_t> maxConstexprSteps;

        /// The maximum number of frames in a callstack to display in diagnostics
        /// before abbreviating them.
        std::optional<uint32_t> maxConstexprBacktrace;

        /// The maximum number of bits a single constant value can occupy before
        /// an error is issued to prevent out-of-memory crashes.
        std::optional<uint64_t> maxConstantSize;

        /// The maximum number of instances allowed in a single instance array.
        std::optional<uint32_t> maxInstanceArray;

        /// The maximum number of members allowed in a single enum declaration.
        std::optional<uint32_t> maxEnumValues;

        /// The maximum number of UDP coverage notes that will be generated for a single
        /// warning about missing edge transitions.
        std::optional<uint32_t> maxUDPCoverageNotes;

        /// Preset compatibility modes for setting other options in one easy step.
        std::optional<CompatMode> compat;

        /// Indicates which set of (min:typ:max) expressions is valid for this compilation.
        std::optional<ast::MinTypMax> minTypMax;

        /// A string that indicates the default time scale to use for
        /// any design elements that don't specify one explicitly.
        std::optional<std::string> timeScale;

        /// A collection of flags that control compilation.
        std::map<ast::CompilationFlags, std::optional<bool>> compilationFlags;

        /// If non-empty, specifies the list of modules that should serve as the
        /// top modules in the design. If empty, this will be automatically determined
        /// based on which modules are unreferenced elsewhere.
        std::vector<std::string> topModules;

        /// A list of parameters to override, of the form &lt;name>=&lt;value> -- note that
        /// for now at least this only applies to parameters in top-level modules.
        std::vector<std::string> paramOverrides;

        /// A list of library names specifying the order in which module lookup
        /// should be resolved between libraries.
        std::vector<std::string> libraryOrder;

        /// The name of the default library; if not set, defaults to "work".
        std::optional<std::string> defaultLibName;

        /// @}
        /// @name Diagnostics control
        /// @{

        /// If true, include column numbers in printed diagnostics.
        std::optional<bool> diagColumn;

        /// The unit to use for column numbers in diagnostic output.
        std::optional<ColumnUnit> diagColumnUnit;

        /// If true, include location information in printed diagnostics.
        std::optional<bool> diagLocation;

        /// If true, include source line context in printed diagnostics.
        std::optional<bool> diagSourceLine;

        /// If true, include warning option names in printed diagnostics.
        std::optional<bool> diagOptionName;

        /// If true, include file include stacks in printed diagnostics.
        std::optional<bool> diagIncludeStack;

        /// If true, include macro expansion information in printed diagnostics.
        std::optional<bool> diagMacroExpansion;

        /// If true, display absolute paths to files in printed diagnostics.
        std::optional<bool> diagAbsPaths;

        /// Controls whether to include hierarchy paths in printed diagnostics.
        std::optional<ShowHierarchyPathOption> diagHierarchy;

        /// If set, the path to a JSON file that will be written with diagnostic information.
        /// Can be '-' to indicate that the JSON should be written to stdout.
        std::optional<std::string> diagJson;

        /// The maximum number of errors to print before giving up.
        std::optional<uint32_t> errorLimit;

        /// If true, print unused waiver details after compilation.
        std::optional<bool> printUnusedWaivers;

        /// A list of warning options that will be passed to the DiagnosticEngine.
        std::vector<std::string> warningOptions;

        /// Optional paths to TOML files containing diagnostic waiver rules.
        std::vector<std::string> waiverFiles;

        /// @}
        /// @name File lists
        /// @{

        /// If set to true, all source files will be treated as part of a single
        /// compilation unit, meaning all of their text will be merged together.
        std::optional<bool> singleUnit;

        /// A set of extensions that will be used to exclude files.
        flat_hash_set<std::string> excludeExts;

        /// @}
        /// @name Analysis
        /// @{

        /// A collection of flags that control analysis.
        std::map<analysis::AnalysisFlags, std::optional<bool>> analysisFlags;

        /// The maximum number of steps to take when analyzing a case statement.
        std::optional<uint32_t> maxCaseAnalysisSteps;

        /// The maximum number of steps to take when analyzing a loop statement.
        std::optional<uint32_t> maxLoopAnalysisSteps;

        /// @}

        /// Returns true if the lintMode option is provided.
        bool lintMode() const;
    } options;

    /// Constructs a new instance of the @a Driver class.
    Driver();
    ~Driver();

    /// @brief Adds standard command line arguments to the @a cmdLine object.
    ///
    /// If not called, no arguments will be added by default, though the user
    /// can still add their own custom arguments if desired.
    void addStandardArgs();

    /// @brief Parses command line arguments from the given C-style argument list.
    ///
    /// This is templated to support both char and wchar_t arg lists.
    /// Any errors encountered will be printed to stderr.
    template<typename TArgs>
    [[nodiscard]] bool parseCommandLine(int argc, TArgs argv,
                                        const CommandLine::ParseOptions& parseOptions = {});

    /// @brief Parses command line arguments from the given string.
    ///
    /// Any errors encountered will be printed to stderr.
    [[nodiscard]] bool parseCommandLine(std::string_view argList,
                                        const CommandLine::ParseOptions& parseOptions = {});

    /// @brief Processes the given command file(s) for more options.
    ///
    /// Any errors encountered will be printed to stderr.
    /// @param pattern a file path pattern indicating the command file(s) to process.
    /// @param makeRelative indicates whether paths in the file are relative to the file
    ///                     itself or, when false, to @a basePath (if non-empty) or the
    ///                     current working directory.
    /// @param separateUnit if true, the file is a separate compilation unit listing;
    ///                     options within it apply only to that unit and not the
    ///                     broader compilation.
    /// @param basePath optional base directory against which to resolve relative paths.
    /// @returns true on success and false if errors were encountered.
    bool processCommandFiles(std::string_view pattern, bool makeRelative, bool separateUnit,
                             const std::filesystem::path& basePath = {});

    /// Processes and applies all configured options.
    /// @returns true on success and false if errors were encountered.
    [[nodiscard]] bool processOptions(bool checkFiles = true);

    /// Returns the analysis options constructed from flags.
    [[nodiscard]]
    analysis::AnalysisOptions getAnalysisOptions() const;

    /// @brief Runs the preprocessor on all loaded buffers and outputs the result to stdout.
    ///
    /// Any errors encountered will be printed to stderr.
    [[nodiscard]] bool runPreprocessor(bitmask<PreprocessOutputFlags> flags);

    /// Prints all macros from all loaded buffers to stdout.
    /// If @a groupByFile is true, macros are grouped and labelled by source file.
    void reportMacros(bool groupByFile = false);

    /// @brief Writes any dependency files that have been requested in @a depOptions.
    ///
    /// Emits normalized CWD-proximate paths for each parsed module and deduplicated
    /// include file (independent of `SourceManager::setDisableProximatePaths()`).
    /// If no dependency file outputs are requested this method does nothing.
    ///
    /// @param depOptions Configuration specifying output depfile paths and formatting.
    void writeDepFiles(const DepFileOptions& depOptions);

    /// @brief Parses all loaded buffers into syntax trees and appends the resulting trees
    /// to the @a syntaxTrees list.
    ///
    /// @param bufferChangeCB an optional callback invoked whenever the preprocessor enters
    ///                       or returns from a source buffer. The arguments are the BufferID
    ///                       of the affected file, whether we are returning to a file (isBack),
    ///                       and whether the file is being skipped as an already-included
    ///                       header (isSkip). Note that when parsing with multiple threads
    ///                       this callback may be invoked concurrently from those threads.
    /// @returns true on success and false if errors were encountered.
    [[nodiscard]] bool parseAllSources(
        function_ref<void(BufferID, bool, bool)> bufferChangeCB = {});

    /// Creates an options bag from all of the currently set options.
    [[nodiscard]] Bag createOptionBag() const;

    /// Creates an options bag from all of the currently set parse options
    [[nodiscard]] Bag createParseOptionBag() const;

    /// Creates a compilation object from all of the current loaded state of the driver.
    [[nodiscard]] std::unique_ptr<ast::Compilation> createCompilation();

    /// Reports all parsing diagnostics found in all of the @a syntaxTrees
    /// @returns true on success and false if errors were encountered.
    [[nodiscard]] bool reportParseDiags();

    /// @brief Reports the result of compilation.
    ///
    /// If @a quiet is set to true, non-essential output will be suppressed.
    void reportCompilation(ast::Compilation& compilation, bool quiet);

    /// @brief Runs analysis on a compilation and reports the results.
    ///
    /// @note The compilation will be frozen after this call.
    std::unique_ptr<analysis::AnalysisManager> runAnalysis(ast::Compilation& compilation);

    /// @brief Reports all diagnostics to output.
    ///
    /// If @a quiet is set to true, non-essential output will be suppressed.
    /// @returns true if compilation succeeded and false if errors were encountered.
    [[nodiscard]] bool reportDiagnostics(bool quiet);

    /// @brief Runs a full compilation pass and reports the results.
    ///
    /// This is a helper method that calls @a createCompilation, @a reportCompilation,
    /// @a runAnalysis, and @a reportDiagnostics in sequence.
    ///
    /// @returns true if compilation succeeded and false if errors were encountered.
    [[nodiscard]] bool runFullCompilation(bool quiet = false);

    /// Prints an error to stderr with appropriate terminal colors.
    void printError(const std::string& message);

    /// Prints a warning to stderr with appropriate terminal colors.
    void printWarning(const std::string& message);

    /// Sets whether terminal output should use color.
    void setTerminalColorsEnabled(bool enable);

    /// Metadata collected while processing a command file.
    struct SLANG_EXPORT CommandFileMetadata {
        /// The raw -D defines contributed by the command file.
        std::vector<std::string> defines;
    };

    /// Gets the map from command file to metadata collected while processing it.
    /// Every processed command file has an entry, even if no metadata was collected.
    const flat_hash_map<std::filesystem::path, CommandFileMetadata>& getCommandFileMetadata()
        const {
        return commandFileMetadata;
    }

    /// Temporarily sets the file used to attribute parsed options.
    /// The returned guard will restore the previous command file when destroyed.
    [[nodiscard]] auto setCurrentCommandFile(std::filesystem::path path) {
        if (auto canonicalPath = canonicalizePath(path))
            path = std::filesystem::path(*canonicalPath);

        auto guard = ScopeGuard([this, savedCommandFile = std::exchange(
                                           currentCommandFile, std::move(path))]() mutable {
            currentCommandFile = std::move(savedCommandFile);
        });
        if (!currentCommandFile.empty())
            commandFileMetadata.try_emplace(currentCommandFile);

        return guard;
    }

private:
    [[nodiscard]] auto setCurrentCommandFileDir(
        const std::optional<std::filesystem::path>& basePath) {
        std::optional<std::filesystem::path> savedDir;
        if (basePath && !basePath->empty()) {
            savedDir = std::exchange(currentCommandFileDir, *basePath);
        }
        return ScopeGuard([this, savedDir = std::move(savedDir)]() mutable {
            if (savedDir)
                currentCommandFileDir = std::move(*savedDir);
        });
    }

    bool parseUnitListing(const SourceBuffer& sourceBuffer);
    std::string parseMapKeywordVersion(std::string_view value);
    void addLibraryFiles(std::string_view pattern, const std::filesystem::path& basePath = {});
    void addParseOptions(Bag& bag) const;
    void addCompilationOptions(Bag& bag) const;
    void issueCommandLineErrors(const CommandLine& cl);
    bool reportLoadErrors();

    bool anyFailedLoads = false;

    std::filesystem::path currentCommandFile;
    std::filesystem::path currentCommandFileDir;
    flat_hash_set<std::filesystem::path> activeCommandFiles;
    flat_hash_map<std::filesystem::path, CommandFileMetadata> commandFileMetadata;
    std::vector<std::tuple<std::string_view, std::string_view, std::string_view>>
        translateOffFormats;
    std::unique_ptr<JsonWriter> jsonWriter;
    std::vector<std::shared_ptr<UserDefinedSubroutine>> userDefinedSubroutines;
};

template<typename TArgs>
bool Driver::parseCommandLine(int argc, TArgs argv, const CommandLine::ParseOptions& parseOptions) {
    auto baseDirGuard = setCurrentCommandFileDir(parseOptions.basePath);
    if (!cmdLine.parse(argc, argv, parseOptions)) {
        issueCommandLineErrors(cmdLine);
        return false;
    }
    return !anyFailedLoads;
}

} // namespace slang::driver
