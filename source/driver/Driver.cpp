//------------------------------------------------------------------------------
// Driver.cpp
// Top-level handler for processing arguments and
// constructing a compilation for a CLI tool.
//
// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT
//------------------------------------------------------------------------------
#include "slang/driver/Driver.h"

#include "../text/FormatBuffer.h"
#include <fmt/color.h>

#include "slang/analysis/AnalysisManager.h"
#include "slang/ast/SemanticFacts.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/diagnostics/AnalysisDiags.h"
#include "slang/diagnostics/DriverDiags.h"
#include "slang/diagnostics/JsonDiagnosticClient.h"
#include "slang/diagnostics/StderrDiagnosticClient.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/driver/SourceLoader.h"
#include "slang/driver/UserDefinedSubroutine.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/SyntaxPrinter.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/Json.h"
#include "slang/util/Random.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/String.h"
#include "slang/util/ThreadPool.h"

namespace fs = std::filesystem;

namespace slang::driver {

using namespace ast;
using namespace parsing;
using namespace syntax;
using namespace analysis;

static std::string resolveCommandFilePath(std::string_view value, const fs::path& commandFileDir) {
    if (!commandFileDir.empty() && !value.empty() && !fs::path(value).has_root_path()) {
        return getU8Str(commandFileDir / fs::path(value));
    }
    return std::string(value);
}

Driver::Driver() : diagEngine(sourceManager), sourceLoader(sourceManager) {
    textDiagClient = std::make_shared<StderrDiagnosticClient>();
    diagEngine.addClient(textDiagClient);
    setTerminalColorsEnabled(OS::fileSupportsColors(stderr));
}

Driver::~Driver() = default;

void Driver::addStandardArgs() {
    cmdLine.add("--std", options.languageVersion,
                "The version of the Verilog or SystemVerilog language to use",
                "(1364-2005 | 1800-2017 | 1800-2023 | latest)");

#if defined(SLANG_USE_THREADS)
    cmdLine.add("-j,--threads", options.numThreads,
                "The number of threads to use to parallelize parsing", "<count>");
#else
    options.numThreads = 1;
#endif

    cmdLine.setGroup("Input Files");
    cmdLine.add("--single-unit", options.singleUnit,
                "Treat all input files as a single compilation unit");
    cmdLine.add(
        "-v,--libfile",
        [this](std::string_view value) {
            addLibraryFiles(value, currentCommandFileDir);
            return "";
        },
        "One or more library files, which are separate compilation units "
        "where modules are not automatically instantiated",
        "<file-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.add(
        "--libmap",
        [this](std::string_view value) {
            sourceLoader.addLibraryMaps(value, currentCommandFileDir, createParseOptionBag());
            return "";
        },
        "One or more library map files to parse "
        "for library name mappings and file lists",
        "<file-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.add(
        "-y,--libdir",
        [this](std::string_view value) {
            sourceLoader.addSearchDirectories(value, currentCommandFileDir);
            return "";
        },
        "Library search paths, which will be searched for missing modules", "<dir-pattern>[,...]",
        CommandLineFlags::CommaList);

    cmdLine.add(
        "--dir-prefix",
        [this](std::string_view value) {
            sourceLoader.addDirPrefix(value);
            return "";
        },
        "Directory prefix to prepend to source file paths when the file is not found at "
        "the listed path. Multiple prefixes are tried in the order they are specified. "
        "Must be specified before the source files that may need it.",
        "<prefix>", CommandLineFlags::CommaList);

    cmdLine.add(
        "-Y,--libext,+libext",
        [this](std::string_view value) {
            sourceLoader.addSearchExtension(value);
            return "";
        },
        "Additional library file extensions to search", "<ext>", CommandLineFlags::CommaList);

    cmdLine.add(
        "--exclude-ext",
        [this](std::string_view value) {
            options.excludeExts.emplace(std::string(value));
            return "";
        },
        "Exclude provided source files with these extensions", "<ext>",
        CommandLineFlags::CommaList);

    cmdLine.setPositional(
        [this](std::string_view value) {
            if (!options.excludeExts.empty()) {
                if (size_t extIndex = value.find_last_of('.'); extIndex != std::string_view::npos) {
                    if (options.excludeExts.count(std::string(value.substr(extIndex + 1))))
                        return "";
                }
            }

            sourceLoader.addFiles(value, currentCommandFileDir);
            return "";
        },
        "files");

    cmdLine.add(
        "-f",
        [this](std::string_view value) {
            processCommandFiles(value, /* makeRelative */ false, /* separateUnit */ false,
                                currentCommandFileDir);
            return "";
        },
        "One or more command files containing additional program options. "
        "Paths in the file are considered relative to the current directory.",
        "<file-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.add(
        "-F",
        [this](std::string_view value) {
            processCommandFiles(value, /* makeRelative */ true, /* separateUnit */ false,
                                currentCommandFileDir);
            return "";
        },
        "One or more command files containing additional program options. "
        "Paths in the file are considered relative to the file itself.",
        "<file-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.add(
        "-C",
        [this](std::string_view value) {
            processCommandFiles(value, /* makeRelative */ true, /* separateUnit */ true,
                                currentCommandFileDir);
            return "";
        },
        "One or more files containing independent compilation unit listings. "
        "The files accept a subset of options that pertain specifically to parsing "
        "that unit and optionally including it in a library.",
        "<file-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.setGroup("Actions");
    cmdLine.add("--show-parsed-files", options.showParsedFiles,
                "Print the name and kind of each file as it is parsed.");

    cmdLine.setGroup("Include Paths and Macros");
    cmdLine.add(
        "-I,--incdir,--include-directory,+incdir",
        [this](std::string_view value) {
            auto resolved = resolveCommandFilePath(value, currentCommandFileDir);
            if (auto ec = sourceManager.addUserDirectories(resolved)) {
                printWarning(fmt::format("include directory '{}': {}", value, ec.message()));
            }
            return "";
        },
        "Additional include search paths", "<dir-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.add(
        "--isystem",
        [this](std::string_view value) {
            auto resolved = resolveCommandFilePath(value, currentCommandFileDir);
            if (auto ec = sourceManager.addSystemDirectories(resolved)) {
                printWarning(fmt::format("system include directory '{}': {}", value, ec.message()));
            }
            return "";
        },
        "Additional system include search paths", "<dir-pattern>[,...]",
        CommandLineFlags::CommaList);

    cmdLine.add("--disable-local-includes", options.disableLocalIncludes,
                "Disables \"local\" include path lookup, where include directives search "
                "relative to the file containing the directive first");
    cmdLine.add("--incdir-first", options.incDirFirst,
                "Search user-specified include directories (+incdir/-I) before the local "
                "directory of the file containing the include directive. This matches the "
                "behavior of VCS and similar simulators");

    cmdLine.add(
        "-D,--define-macro,+define",
        [this](std::string_view value) {
            options.defines.emplace_back(value);
            if (!currentCommandFile.empty())
                commandFileMetadata[currentCommandFile].defines.emplace_back(value);
            return "";
        },
        "Define <macro> to <value> (or 1 if <value> omitted) in all source files",
        "<macro>=<value>");
    cmdLine.add("-U,--undefine-macro", options.undefines,
                "Undefine macro name at the start of all source files", "<macro>",
                CommandLineFlags::CommaList);
    cmdLine.add("--macro-prefix-map", options.macroPrefixMaps,
                "Replace the path prefix <old> with <new> in the file names that `__FILE__` "
                "expands to",
                "<old>=<new>");

    cmdLine.setGroup("Preprocessor");
    cmdLine.add("--max-include-depth", options.maxIncludeDepth,
                "Maximum depth of nested include files allowed", "<depth>");
    cmdLine.add("--libraries-inherit-macros", options.librariesInheritMacros,
                "If true, library files will inherit macro definitions from the primary source "
                "files. --single-unit must also be passed when this option is used.");
    cmdLine.add("--enable-legacy-protect", options.enableLegacyProtect,
                "If true, the preprocessor will support legacy protected envelope directives, "
                "for compatibility with old Verilog tools");
    cmdLine.add("--translate-off-format", options.translateOffOptions,
                "Set a format for comment directives that mark a region of disabled "
                "source text. The format is a common keyword, a start word, and an "
                "end word, each separated by commas. For example, "
                "'pragma,translate_off,translate_on'",
                "<common>,<start>,<end>");
    cmdLine.add(
        "--map-keyword-version",
        [this](std::string_view value) { return parseMapKeywordVersion(value); },
        "Indicates that any files used during parsing which match the given patterns should "
        "be parsed using the provided language keywords version, as if they contained a "
        "`begin_keywords directive. For example '1364-2005+*.v,*.vh'",
        "<keyword-version>+<file-pattern>[,...]. ");
    cmdLine.add("--allow-macro-trailing-space", options.allowMacroTrailingSpace,
                "If true, the preprocessor will allow trailing whitespaces after the continuation "
                "character in a macro definition");
    cmdLine.add("--allow-directive-space", options.allowDirectiveSpace,
                "If true, the preprocessor will allow whitespace between the grave character "
                "and the name of a directive or macro usage");
    cmdLine.add("--allow-bare-cr", options.allowBareCR,
                "If true, a carriage return that is not followed by a newline does not end a "
                "line comment or string literal; it continues until the next newline");

    cmdLine.add("--allow-missing-protected-scope-end", options.allowMissingProtectedScopeEnd,
                "If true, the preprocessor will assume that a missing end of scope keyword for a "
                "module/program/package/class inside an include file with protected code has the "
                "end of scope keyword inside the protected code. This only works if the include "
                "file with protected code does not include any other files.");

    cmdLine.setGroup("Parsing");
    cmdLine.add("--max-parse-depth", options.maxParseDepth,
                "Maximum depth of nested language constructs allowed", "<depth>");
    cmdLine.add("--max-lexer-errors", options.maxLexerErrors,
                "Maximum number of errors that can occur during lexing before the rest of the file "
                "is skipped",
                "<count>");

    cmdLine.setGroup("Compilation");
    cmdLine.add("--top", options.topModules,
                "One or more top-level modules to instantiate "
                "(instead of figuring it out automatically)",
                "<name>", CommandLineFlags::CommaList);
    cmdLine.add("-G", options.paramOverrides,
                "One or more parameter overrides to apply when instantiating top-level modules",
                "<name>=<value>");
    cmdLine.add("-L", options.libraryOrder,
                "A list of library names that controls the priority order for module lookup",
                "<library>", CommandLineFlags::CommaList);
    cmdLine.add("--defaultLibName", options.defaultLibName, "Sets the name of the default library",
                "<name>");
    cmdLine.add(
        "--define-system-task",
        [this](std::string_view arg) {
            auto result = UserDefinedSubroutine::create(arg, sourceManager);
            if (!result)
                return result.error();

            userDefinedSubroutines.emplace_back(std::move(*result));
            return ""s;
        },
        "Define a custom system task or function. The subroutine name must start with '$'. "
        "Optionally include a port list and, for functions, a return type using standard "
        "SystemVerilog syntax (e.g. 'function int $my_func(int a, string b)'). "
        "If neither a port list nor a return type is specified the subroutine accepts "
        "any number of arguments and is treated as a task.",
        "<prototype>");

    cmdLine.add("--max-hierarchy-depth", options.maxInstanceDepth,
                "Maximum depth of the design hierarchy", "<depth>");
    cmdLine.add("--max-generate-steps", options.maxGenerateSteps,
                "Maximum number of steps that can occur during generate block "
                "evaluation before giving up",
                "<steps>");
    cmdLine.add("--max-constexpr-depth", options.maxConstexprDepth,
                "Maximum depth of a constant evaluation call stack", "<depth>");
    cmdLine.add("--max-constexpr-steps", options.maxConstexprSteps,
                "Maximum number of steps that can occur during constant "
                "evaluation before giving up",
                "<steps>");
    cmdLine.add("--max-constant-size", options.maxConstantSize,
                "Maximum number of bits a single constant value can occupy during "
                "constant evaluation before giving up",
                "<bits>");
    cmdLine.add("--constexpr-backtrace-limit", options.maxConstexprBacktrace,
                "Maximum number of frames to show when printing a constant evaluation "
                "backtrace; the rest will be abbreviated",
                "<limit>");
    cmdLine.add("--max-instance-array", options.maxInstanceArray,
                "Maximum number of instances allowed in a single instance array", "<limit>");
    cmdLine.add("--max-enum-values", options.maxEnumValues,
                "Maximum number of members allowed in a single enum declaration", "<limit>");
    cmdLine.add("--max-udp-coverage-notes", options.maxUDPCoverageNotes,
                "Maximum number of UDP coverage notes that will be generated for a single "
                "warning about missing edge transitions",
                "<limit>");
    cmdLine.addEnum<MinTypMax, MinTypMax_traits>(
        "-T,--timing", options.minTypMax,
        "Select which value to consider in min:typ:max expressions", "min|typ|max");
    cmdLine.add("--timescale", options.timeScale,
                "Default time scale to use for design elements that don't specify one explicitly",
                "<base>/<precision>");

    cmdLine.setGroup("Compatibility");
    cmdLine.addEnum<CompatMode, CompatMode_traits>(
        "--compat", options.compat, "Attempt to increase compatibility with the specified tool",
        "<mode>");

    auto addCompFlag = [&](CompilationFlags flag, std::string_view name, std::string_view desc) {
        auto [it, inserted] = options.compilationFlags.emplace(flag, std::nullopt);
        SLANG_ASSERT(inserted);
        cmdLine.add(name, it->second, desc);
    };

    addCompFlag(CompilationFlags::AllowUseBeforeDeclare, "--allow-use-before-declare",
                "Don't issue an error for use of names before their declarations");
    addCompFlag(CompilationFlags::RelaxEnumConversions, "--relax-enum-conversions",
                "Allow all integral types to convert implicitly to enum types");
    addCompFlag(CompilationFlags::RelaxStringConversions, "--relax-string-conversions",
                "Allow string types to convert implicitly to integral types");
    addCompFlag(CompilationFlags::AllowHierarchicalConst, "--allow-hierarchical-const",
                "Allow hierarchical references in constant expressions");
    addCompFlag(CompilationFlags::AllowTopLevelIfacePorts, "--allow-toplevel-iface-ports",
                "Allow top-level modules to have interface ports");
    addCompFlag(CompilationFlags::AllowRecursiveImplicitCall, "--allow-recursive-implicit-call",
                "Allow implicit call expressions to be recursive function calls");
    addCompFlag(CompilationFlags::AllowBareValParamAssignment,
                "--allow-bare-value-param-assignment",
                "Allow module parameter assignments to elide the parentheses");
    addCompFlag(CompilationFlags::AllowSelfDeterminedStreamConcat,
                "--allow-self-determined-stream-concat",
                "Allow self-determined streaming concatenation expressions");
    addCompFlag(CompilationFlags::AllowMergingAnsiPorts, "--allow-merging-ansi-ports",
                "Allow merging ANSI port declarations with nets and variables declared in the "
                "instance body");
    addCompFlag(CompilationFlags::AllowUnnamedGenerate, "--allow-genblk-reference",
                "Allow references to unnamed generate blocks via their external names "
                "(e.g. genblk1)");
    addCompFlag(CompilationFlags::AllowVirtualIfaceWithOverride,
                "--allow-virtual-iface-with-override",
                "Allow interface instances that are bind/defparam targets to be assigned "
                "to virtual interfaces");
    addCompFlag(CompilationFlags::AllowArrayConcatAssignPattern,
                "--allow-array-concat-assign-pattern",
                "Allow assignment pattern expressions to be used in unpacked array "
                "concatenations. The LRM states that these are not assignment-like "
                "contexts but some tools allow it anyway.");
    addCompFlag(CompilationFlags::AllowLibModuleRedefinition, "--allow-lib-module-redef",
                "Allow multiple definitions of the same module, interface, program, or "
                "primitive at the root scope within the same library when the conflicting "
                "definition comes from a library file (-v / --libfile); the first definition "
                "is kept and subsequent library-file redefinitions are silently discarded");
    addCompFlag(CompilationFlags::AllowCrossAutoBinMax, "--allow-cross-auto-bin-max",
                "Allow the legacy SystemVerilog 3.1a cross_auto_bin_max coverage option to "
                "be set on covergroups and crosses. The option is accepted and ignored.");
    addCompFlag(CompilationFlags::InferInputPortsAsVars, "--infer-input-ports-as-vars",
                "Infer ANSI input ports that have an explicit data type as variables instead "
                "of nets. By default such ports are treated as nets, following the LRM.");
    addCompFlag(CompilationFlags::RelaxArrayStateConversions, "--relax-array-state-conversions",
                "Allow assignments between unpacked arrays whose element types are equivalent "
                "except for four-statedness, such as 'bit [7:0] a[4]' and 'logic [7:0] b[4]'");

    cmdLine.setGroup("Actions");
    addCompFlag(CompilationFlags::LintMode, "--lint-only",
                "Only perform linting of code, don't try to elaborate a full hierarchy");

    cmdLine.setGroup("Compilation");
    addCompFlag(CompilationFlags::DisableInstanceCaching, "--disable-instance-caching",
                "Disable the use of instance caching, which normally allows skipping duplicate "
                "instance bodies to save time when elaborating");

    cmdLine.setGroup("Diagnostic Control");
    addCompFlag(CompilationFlags::IgnoreUnknownModules, "--ignore-unknown-modules",
                "Don't issue an error for instantiations of unknown modules, "
                "interface, and programs");
    addCompFlag(CompilationFlags::DisallowRefsToUnknownInstances,
                "--disallow-refs-to-unknown-instances",
                "When using --ignore-unknown-modules, explicitly disallow references to ignored "
                "module instances by issuing an error");

    cmdLine.add(
        "--color-diagnostics",
        [this](bool value) {
            setTerminalColorsEnabled(value);
            return "";
        },
        "Always print diagnostics in color. "
        "If this option is unset, colors will be enabled if a color-capable "
        "terminal is detected.");
    cmdLine.add("--diag-column", options.diagColumn, "Show column numbers in diagnostic output");
    cmdLine.addEnum<ColumnUnit, ColumnUnit_traits>("--diag-column-unit", options.diagColumnUnit,
                                                   "Unit for column numbers in diagnostics",
                                                   "<unit>");
    cmdLine.add("--diag-location", options.diagLocation,
                "Show location information in diagnostic output");
    cmdLine.add("--diag-source", options.diagSourceLine,
                "Show source line or caret info in diagnostic output");
    cmdLine.add("--diag-option", options.diagOptionName, "Show option names in diagnostic output");
    cmdLine.add("--diag-include-stack", options.diagIncludeStack,
                "Show include stacks in diagnostic output");
    cmdLine.add("--diag-macro-expansion", options.diagMacroExpansion,
                "Show macro expansion backtraces in diagnostic output");
    cmdLine.add("--diag-abs-paths", options.diagAbsPaths,
                "Display absolute paths to files in diagnostic output");
    cmdLine.addEnum<ShowHierarchyPathOption, ShowHierarchyPathOption_traits>(
        "--diag-hierarchy", options.diagHierarchy, "Show hierarchy locations in diagnostic output",
        "always|never|auto");

    cmdLine.add("--diag-json", options.diagJson,
                "Dump all diagnostics in JSON format to the specified file, or '-' for stdout",
                "<file>", CommandLineFlags::FilePath);
    cmdLine.add("--error-limit", options.errorLimit,
                "Limit on the number of errors that will be printed. Setting this to zero will "
                "disable the limit.",
                "<limit>");

    cmdLine.add(
        "--suppress-warnings",
        [this](std::string_view value) {
            std::string resolved = value.starts_with("..."sv)
                                       ? std::string(value)
                                       : resolveCommandFilePath(value, currentCommandFileDir);
            if (auto ec = diagEngine.addIgnorePaths(resolved))
                printWarning(fmt::format("--suppress-warnings path '{}': {}", value, ec.message()));
            return "";
        },
        "One or more paths in which to suppress warnings", "<file-pattern>[,...]",
        CommandLineFlags::CommaList);

    cmdLine.add(
        "--suppress-macro-warnings",
        [this](std::string_view value) {
            std::string resolved = value.starts_with("..."sv)
                                       ? std::string(value)
                                       : resolveCommandFilePath(value, currentCommandFileDir);
            if (auto ec = diagEngine.addIgnoreMacroPaths(resolved)) {
                printWarning(
                    fmt::format("--suppress-macro-warnings path '{}': {}", value, ec.message()));
            }
            return "";
        },
        "One or more paths in which to suppress warnings that "
        "originate in macro expansions",
        "<file-pattern>[,...]", CommandLineFlags::CommaList);

    cmdLine.setGroup("Warnings");
    cmdLine.add("-W", options.warningOptions, "Control the specified warning", "<warning>");
    cmdLine.add("--waiver-file", options.waiverFiles,
                "Path to TOML file containing diagnostic waiver rules (repeatable)", "<file>",
                CommandLineFlags::FilePath);
    cmdLine.add("--print-unused-waivers", options.printUnusedWaivers,
                "Print detailed information about unused diagnostic waivers");

    auto addAnalysisFlag = [&](AnalysisFlags flag, std::string_view name, std::string_view desc) {
        auto [it, inserted] = options.analysisFlags.emplace(flag, std::nullopt);
        SLANG_ASSERT(inserted);
        cmdLine.add(name, it->second, desc);
    };

    cmdLine.setGroup("Analysis");
    addAnalysisFlag(AnalysisFlags::FullCaseUniquePriority, "--dfa-unique-priority",
                    "Respect the 'unique' and 'priority' keywords when analyzing data flow "
                    "through case statements");
    addAnalysisFlag(AnalysisFlags::FullCaseFourState, "--dfa-four-state",
                    "Require that case items cover X and Z bits to assume full coverage "
                    "in data flow analysis");
    cmdLine.add("--max-case-analysis-steps", options.maxCaseAnalysisSteps,
                "Maximum number of steps that can occur during case analysis before giving up",
                "<steps>");
    cmdLine.add("--max-loop-analysis-steps", options.maxLoopAnalysisSteps,
                "Maximum number of steps that can occur during loop analysis before giving up",
                "<steps>");

    cmdLine.setGroup("Compatibility");
    addAnalysisFlag(
        AnalysisFlags::AllowMultiDrivenLocals, "--allow-multi-driven-locals",
        "Allow subroutine local variables to be driven from multiple always_comb/_ff blocks");
    addAnalysisFlag(AnalysisFlags::AllowDupInitialDrivers, "--allow-dup-initial-drivers",
                    "Allow signals driven in an always_comb or always_ff block to also be driven "
                    "by initial blocks");
    addAnalysisFlag(AnalysisFlags::AllowMultiDrivenDynamicallySizedArrays,
                    "--allow-multi-driven-dynamically-sized-arrays",
                    "Allow dynamic arrays, associative arrays, and queues to be driven from "
                    "multiple always_comb/_ff blocks");

    cmdLine.add(
        "--cmd-ignore", [this](std::string_view value) { return cmdLine.addIgnoreCommand(value); },
        "Define rule to ignore vendor command <vendor_cmd> with its following <N> parameters.\n"
        "A command of the form +xyz will also match any vendor command of the form +xyz+abc,\n"
        "as +abc is the command's argument, and doesn't need to be matched.",
        "<vendor_cmd>,<N>");
    cmdLine.add(
        "--cmd-rename", [this](std::string_view value) { return cmdLine.addRenameCommand(value); },
        "Define rule to rename vendor command <vendor_cmd> into existing <slang_cmd>",
        "<vendor_cmd>,<slang_cmd>");
    cmdLine.add("--ignore-directive", options.ignoreDirectives,
                "Ignore preprocessor directive and all its arguments until EOL", "<directive>",
                CommandLineFlags::CommaList);

    // Reset back to the default group so that any options registered afterwards
    // (for example by individual tools) are ungrouped unless they set their own.
    cmdLine.setGroup({});
}

[[nodiscard]] bool Driver::parseCommandLine(std::string_view argList,
                                            const CommandLine::ParseOptions& parseOptions) {
    if (options.filesVolatile.has_value())
        sourceManager.setFilesVolatile(*options.filesVolatile);
    if (!cmdLine.parse(argList, parseOptions)) {
        issueCommandLineErrors(cmdLine);
        return false;
    }
    return !anyFailedLoads;
}

void Driver::issueCommandLineErrors(const CommandLine& cl) {
    for (auto& err : cl.getErrors()) {
        auto loc = err.location;
        if (!loc)
            loc = SourceLocation::NoLocation;

        Diagnostic d(diag::CommandLineError, loc);
        d << err.message;
        diagEngine.issue(d);
    }
}

bool Driver::processCommandFiles(std::string_view pattern, bool makeRelative, bool separateUnit,
                                 const fs::path& basePath) {
    if (options.filesVolatile.has_value())
        sourceManager.setFilesVolatile(*options.filesVolatile);
    auto onError = [this](const auto& name, std::error_code ec) {
        printError(fmt::format("command file '{}': {}", name, ec.message()));
        anyFailedLoads = true;
        return false;
    };

    SmallVector<fs::path> commandFilePaths;
    std::error_code globEc;
    svGlob(basePath, pattern, GlobMode::Files, commandFilePaths,
           /* expandEnvVars */ false, globEc);
    if (globEc)
        return onError(pattern, globEc);

    for (auto& path : commandFilePaths) {
        auto buffer = sourceManager.readSource(getU8Str(path));
        if (!buffer)
            return onError(getU8Str(path), buffer.error());

        if (!activeCommandFiles.insert(path).second) {
            printError(
                fmt::format("command file '{}' includes itself recursively", getU8Str(path)));
            anyFailedLoads = true;
            return false;
        }

        auto prevDir = currentCommandFileDir;
        if (makeRelative) {
            currentCommandFileDir = path.parent_path();
        }
        ScopeGuard commandFileDirGuard([&]() {
            if (makeRelative)
                currentCommandFileDir = prevDir;
            activeCommandFiles.erase(path);
        });
        auto commandFileGuard = setCurrentCommandFile(path);

        bool result;
        if (separateUnit) {
            result = parseUnitListing(*buffer);
        }
        else {
            CommandLine::ParseOptions parseOpts;
            parseOpts.expandEnvVars = true;
            parseOpts.ignoreProgramName = true;
            parseOpts.supportComments = true;
            parseOpts.ignoreDuplicates = true;
            parseOpts.basePath = getU8Str(currentCommandFileDir);
            parseOpts.sourceBuffer = *buffer;
            result = parseCommandLine(buffer->data, parseOpts);
        }

        if (!result) {
            anyFailedLoads = true;
            return false;
        }
    }

    return true;
}

bool Driver::processOptions(bool checkFiles) {
    if (options.languageVersion.has_value()) {
        if (options.languageVersion == "1364-2005")
            languageVersion = LanguageVersion::v1364_2005;
        else if (options.languageVersion == "1800-2017")
            languageVersion = LanguageVersion::v1800_2017;
        else if (options.languageVersion == "1800-2023" || options.languageVersion == "latest")
            languageVersion = LanguageVersion::v1800_2023;
        else {
            printError(
                fmt::format("invalid value for --std option: '{}'", *options.languageVersion));
            return false;
        }
    }

    CompatSettings compatSettings;
    if (options.compat.has_value())
        compatSettings.setMode(*options.compat);

    for (auto flag : compatSettings.getCompilationFlags()) {
        auto& option = options.compilationFlags.at(flag);
        if (!option.has_value())
            option = true;
    }

    for (auto flag : compatSettings.getAnalysisFlags()) {
        auto& option = options.analysisFlags.at(flag);
        if (!option.has_value())
            option = true;
    }

    if (options.librariesInheritMacros == true && !options.singleUnit.value_or(false)) {
        printError("--single-unit must be set when --libraries-inherit-macros is used");
        return false;
    }

    if (options.timeScale.has_value() && !TimeScale::fromString(*options.timeScale)) {
        printError(fmt::format("invalid value for time scale option: '{}'", *options.timeScale));
        return false;
    }

    if (options.lintMode()) {
        auto& opt = options.compilationFlags.at(CompilationFlags::IgnoreUnknownModules);
        if (!opt.has_value())
            opt = true;
    }

    if (!options.translateOffOptions.empty()) {
        bool anyBad = false;
        for (auto& fmtStr : options.translateOffOptions) {
            bool bad = false;
            auto parts = splitString(fmtStr, ',');
            if (parts.size() != 3)
                bad = true;

            for (auto part : parts) {
                if (part.empty())
                    bad = true;

                for (char c : part) {
                    if (!isAlphaNumeric(c) && c != '_')
                        bad = true;
                }
            }

            if (bad)
                printError(fmt::format("invalid format for translate-off-format: '{}'", fmtStr));
            else
                translateOffFormats.emplace_back(parts[0], parts[1], parts[2]);

            anyBad |= bad;
        }

        if (anyBad)
            return false;
    }

    if (options.disableLocalIncludes == true)
        sourceManager.setDisableLocalIncludes(true);

    if (options.incDirFirst.value_or(options.compat == CompatMode::Vcs))
        sourceManager.setIncDirFirst(true);

    if (!options.macroPrefixMaps.empty()) {
        bool anyBad = false;
        for (auto& mapping : options.macroPrefixMaps) {
            const size_t equalsIndex = mapping.find_first_of('=');
            if (equalsIndex == std::string::npos) {
                printError(fmt::format("invalid format for macro-prefix-map: '{}'", mapping));
                anyBad = true;
            }
            else {
                sourceManager.addMacroPrefixMapping(mapping.substr(0, equalsIndex),
                                                    std::string_view(mapping).substr(equalsIndex +
                                                                                     1));
            }
        }

        if (anyBad)
            return false;
    }

    if (options.filesVolatile.has_value())
        sourceManager.setFilesVolatile(*options.filesVolatile);

    if (!reportLoadErrors())
        return false;

    if (checkFiles && !sourceLoader.hasFiles()) {
        printError("no input files");
        return false;
    }

    if (options.diagJson.has_value()) {
        jsonWriter = std::make_unique<JsonWriter>();
        jsonWriter->setPrettyPrint(true);
        jsonWriter->startArray();

        jsonDiagClient = std::make_shared<JsonDiagnosticClient>(*jsonWriter);
        jsonDiagClient->showAbsPaths(options.diagAbsPaths.value_or(false));
        jsonDiagClient->setColumnUnit(options.diagColumnUnit.value_or(ColumnUnit::Display));
        diagEngine.addClient(jsonDiagClient);

        if (options.diagJson == "-") {
            // If we're printing JSON diagnostics to stdout don't also
            // print the text diagnostics.
            diagEngine.removeClient(textDiagClient);
        }
    }

    auto& tdc = *textDiagClient;
    tdc.showColumn(options.diagColumn.value_or(true));
    tdc.setColumnUnit(options.diagColumnUnit.value_or(ColumnUnit::Display));
    tdc.showLocation(options.diagLocation.value_or(true));
    tdc.showSourceLine(options.diagSourceLine.value_or(true));
    tdc.showOptionName(options.diagOptionName.value_or(true));
    tdc.showIncludeStack(options.diagIncludeStack.value_or(true));
    tdc.showMacroExpansion(options.diagMacroExpansion.value_or(true));
    tdc.showAbsPaths(options.diagAbsPaths.value_or(false));
    tdc.showHierarchyInstance(options.diagHierarchy.value_or(ShowHierarchyPathOption::Auto));

    diagEngine.setErrorLimit((int)options.errorLimit.value_or(20));

    compatSettings.configureDiagnostics(diagEngine);

    Diagnostics optionDiags = diagEngine.setWarningOptions(options.warningOptions);
    diagEngine.issue(optionDiags);

    // Multiple --waiver-file flags are additive (no override). Must run after
    // setWarningOptions so loadFromFile can resolve user-defined warning groups.
    if (!options.waiverFiles.empty()) {
        auto waiverManager = std::make_shared<WaiverManager>();
        for (const auto& waiverPath : options.waiverFiles) {
            auto errors = waiverManager->loadFromFile(waiverPath, diagEngine);
            if (!errors.empty()) {
                OS::printE(fmt::format("{}\n", errors));
                return false;
            }
        }
        diagEngine.setWaiverManager(waiverManager);
    }

    return true;
}

template<typename TGenerator>
static std::string generateRandomAlphaString(TGenerator& gen, size_t len) {
    static constexpr auto chars = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
                                  "abcdefghijklmnopqrstuvwxyz"sv;
    auto result = std::string(len, '\0');
    std::ranges::generate_n(begin(result), ptrdiff_t(len), [&] {
        return chars[getUniformIntDist(gen, size_t(0), chars.size() - 1)];
    });
    return result;
}

bool Driver::runPreprocessor(bitmask<PreprocessOutputFlags> flags) {
    BumpAllocator alloc;
    Diagnostics diagnostics;
    Preprocessor preprocessor(sourceManager, alloc, diagnostics, createParseOptionBag());

    auto buffers = sourceLoader.loadSources();
    for (auto it = buffers.rbegin(); it != buffers.rend(); it++)
        preprocessor.pushSource(*it);

    SyntaxPrinter output(sourceManager);
    output.setIncludeComments(flags.has(PreprocessOutputFlags::IncludeComments));
    output.setIncludeDirectives(flags.has(PreprocessOutputFlags::IncludeDirectives));
    output.setIncludeSource(flags.has(PreprocessOutputFlags::IncludeSourceInfo));
    output.setExpandMacros(true);
    output.setExpandIncludes(true);
    output.setExpandConditionals(true);
    output.setIncludeMacroDefinitions(false);

    // Squashing newlines would desynchronize the output from its source lines,
    // costing an extra line directive each time.
    const bool emitLines = flags.has(PreprocessOutputFlags::EmitLineDirectives);
    output.setEmitLineDirectives(emitLines);
    output.setSquashNewlines(!emitLines);

    std::optional<std::mt19937> rng;
    flat_hash_map<std::string, std::string> obfuscationMap;

    if (flags.has(PreprocessOutputFlags::ObfuscateIds)) {
        if (flags.has(PreprocessOutputFlags::UseFixedObfuscationSeed))
            rng.emplace();
        else
            rng = createRandomGenerator<std::mt19937>();
    }

    while (true) {
        Token token = preprocessor.next();
        if (token.kind == TokenKind::IntegerBase) {
            // This is needed for the case where obfuscation is enabled,
            // the digits of a vector literal may be lexed initially as
            // an identifier and we don't have the parser here to fix things
            // up for us.
            do {
                output.print(token);
                token = preprocessor.next();
            } while (SyntaxFacts::isPossibleVectorDigit(token.kind));
        }

        if (flags.has(PreprocessOutputFlags::ObfuscateIds) && token.kind == TokenKind::Identifier) {
            auto name = std::string(token.valueText());
            auto translation = obfuscationMap.find(name);
            if (translation == obfuscationMap.end()) {
                auto newName = generateRandomAlphaString(*rng, 16);
                translation = obfuscationMap.emplace(name, newName).first;
            }
            token = token.withRawText(alloc, translation->second);
        }

        output.print(token);
        if (token.kind == TokenKind::EndOfFile)
            break;
    }

    // Only print diagnostics if actual errors occurred.
    for (auto& diag : diagnostics) {
        if (diag.isError()) {
            OS::printE(fmt::format("{}", DiagnosticEngine::reportAll(sourceManager, diagnostics)));
            return false;
        }
    }

    // A trailing newline would move the end of file off of its source line.
    OS::print(output.view());
    if (!emitLines)
        OS::print("\n");
    return true;
}

void Driver::reportMacros(bool groupByFile) {
    Bag optionBag;
    addParseOptions(optionBag);

    BumpAllocator alloc;
    Diagnostics diagnostics;
    Preprocessor preprocessor(sourceManager, alloc, diagnostics, optionBag);

    auto buffers = sourceLoader.loadSources();
    for (auto it = buffers.rbegin(); it != buffers.rend(); it++)
        preprocessor.pushSource(*it);

    while (true) {
        Token token = preprocessor.next();
        if (token.kind == TokenKind::EndOfFile)
            break;
    }

    auto printMacro = [](const syntax::DefineDirectiveSyntax* macro) {
        SyntaxPrinter printer;
        printer.setIncludeComments(false);
        printer.setIncludeTrivia(false);
        printer.print(macro->name);

        printer.setIncludeTrivia(true);
        if (macro->formalArguments)
            printer.print(*macro->formalArguments);

        if (!macro->body.empty() && macro->body[0].trivia().empty())
            printer.append(" "sv);

        for (auto t : macro->body)
            printer.print(t);

        OS::print(printer.view());
        OS::print("\n");
    };

    if (groupByFile) {
        std::map<std::string_view, std::vector<const syntax::DefineDirectiveSyntax*>> byFile;
        for (auto macro : preprocessor.getDefinedMacros()) {
            auto location = sourceManager.getFullyOriginalLoc(macro->directive.location());
            auto fileName = sourceManager.getFileName(location);
            byFile[fileName].push_back(macro);
        }

        for (auto& [fileName, macros] : byFile) {
            OS::print(fmt::format("//{}:\n", fileName));
            for (auto macro : macros)
                printMacro(macro);
        }
    }
    else {
        for (auto macro : preprocessor.getDefinedMacros())
            printMacro(macro);
    }
}

static std::string getProximatePathStr(const fs::path& path) {
    std::error_code ec;
    auto file = fs::proximate(path, ec);
    if (ec)
        file = path;

    return getU8Str(file);
}

static std::vector<const SyntaxTree*> getSortedDependencies(
    Driver& driver, std::span<std::shared_ptr<SyntaxTree>> trees, bool trim) {

    // Map top-level declarations to their containing syntax trees. Keep nested
    // names separately to avoid reporting local or imported references as missing files.
    flat_hash_map<std::string_view, const SyntaxTree*> nameToTree;
    flat_hash_set<std::string_view> declaredNames;
    for (auto& tree : trees) {
        auto& meta = tree->getMetadata();
        for (auto name : meta.getDeclaredSymbols())
            nameToTree.emplace(name, tree.get());

        for (auto name : meta.getDeclaredSymbols(/* includeNested */ true))
            declaredNames.emplace(name);
    }

    struct Deps {
        std::vector<const SyntaxTree*> childTrees;
        std::vector<std::string_view> missingNames;
    };
    flat_hash_map<const SyntaxTree*, Deps> treeToDeps;
    flat_hash_map<std::string_view, const SyntaxTree*> missingToTree;

    // For each syntax tree, build a list of child trees that depend on it
    // based on references to modules, classes, etc.
    for (auto& tree : trees) {
        Deps deps;
        flat_hash_set<const SyntaxTree*> seenTrees;
        flat_hash_set<std::string_view> seenMissing;

        for (auto ref : tree->getMetadata().getReferencedSymbols()) {
            if (auto it = nameToTree.find(ref); it != nameToTree.end()) {
                if (seenTrees.insert(it->second).second)
                    deps.childTrees.push_back(it->second);
            }
            else if (!declaredNames.contains(ref) && seenMissing.insert(ref).second) {
                deps.missingNames.push_back(ref);
                missingToTree.emplace(ref, tree.get());
            }
        }

        treeToDeps.emplace(tree.get(), std::move(deps));
    }

    // Topologically sort the trees based on their dependencies.
    std::vector<const SyntaxTree*> results;
    flat_hash_set<const SyntaxTree*> visited;
    std::function<void(const SyntaxTree*)> dfsVisit = [&](const SyntaxTree* tree) {
        if (!visited.insert(tree).second)
            return;

        if (auto it = treeToDeps.find(tree); it != treeToDeps.end()) {
            for (auto dep : it->second.childTrees)
                dfsVisit(dep);

            for (auto name : it->second.missingNames) {
                Diagnostic d(diag::CommandLineWarning, SourceLocation::NoLocation);
                d << fmt::format("'{}' not found in any source file", name);

                // Print one representative note for where this is referenced.
                if (auto missingIt = missingToTree.find(name); missingIt != missingToTree.end()) {
                    auto buffers = missingIt->second->getSourceBufferIds();
                    if (!buffers.empty()) {
                        Diagnostic note(diag::NoteCommandLine, SourceLocation::NoLocation);
                        note << fmt::format("referenced in file '{}'",
                                            getProximatePathStr(fs::path(
                                                driver.sourceManager.getFilePath(buffers[0]))));
                        d.addNote(note);
                    }
                }

                driver.diagEngine.issue(d);
            }
        }

        results.push_back(tree);
    };

    // If we are trimming, the initial set of trees to traverse is based on
    // the user specified set of top modules. Otherwise, we use all trees.
    if (trim) {
        if (driver.options.topModules.empty()) {
            driver.printWarning("using --depfile-trim with no top modules specified will always "
                                "result in an empty dependency file");
        }

        for (auto& name : driver.options.topModules) {
            if (auto it = nameToTree.find(name); it != nameToTree.end()) {
                dfsVisit(it->second);
            }
            else {
                driver.printWarning(
                    fmt::format("top module '{}' not found in any source file", name));
            }
        }
    }
    else {
        for (auto& tree : trees)
            dfsVisit(tree.get());
    }

    return results;
}

void Driver::writeDepFiles(const DepFileOptions& depOptions) {
    if (!depOptions.anyRequested())
        return;

    if (depOptions.depfileTrim == true && options.singleUnit.value_or(false)) {
        printError("--depfile-trim cannot be combined with --single-unit");
        return;
    }

    std::vector<const SyntaxTree*> depTrees;
    if (depOptions.depfileTrim == true || depOptions.depfileSort == true) {
        depTrees = getSortedDependencies(*this, syntaxTrees, depOptions.depfileTrim == true);
    }
    else {
        depTrees.reserve(syntaxTrees.size());
        for (auto& tree : syntaxTrees)
            depTrees.push_back(tree.get());
    }

    auto writeDepFile = [&](const std::vector<std::string_view>& filePaths,
                            const fs::path& depFilePath) {
        FormatBuffer buffer;
        if (depOptions.depfileTarget)
            buffer.format("{}: ", *depOptions.depfileTarget);

        for (auto& filePath : filePaths) {
            buffer.append(filePath);

            // If depfileTarget is provided the delimiter is a space, otherwise a newline.
            if (depOptions.depfileTarget)
                buffer.append(" ");
            else
                buffer.append("\n");
        }

        if (depOptions.depfileTarget) {
            buffer.pop_back();
            buffer.append("\n");
        }

        OS::writeFile(depFilePath, buffer.view());
    };

    std::vector<std::string_view> includePaths;
    flat_hash_set<const FileEntry*> seenEntries;
    flat_hash_set<std::string_view> seenFilePaths;
    if (depOptions.includeDepfile || depOptions.allDepfile) {
        for (auto& tree : depTrees) {
            // The first id is the top-level source file; the rest were pushed
            // via `include directives.
            auto bufferIds = tree->getSourceBufferIds();
            for (size_t i = 1; i < bufferIds.size(); ++i) {
                auto entryRef = sourceManager.getFileEntryRefForID(bufferIds[i]);
                if (entryRef && entryRef->getFileEntry()) {
                    if (!seenEntries.insert(entryRef->getFileEntry()).second)
                        continue;
                    auto filePath = sourceManager.getBufferName(bufferIds[i]);
                    if (!filePath.empty())
                        includePaths.push_back(filePath);
                }
                else {
                    auto filePath = sourceManager.getBufferName(bufferIds[i]);
                    if (!filePath.empty() && seenFilePaths.insert(filePath).second)
                        includePaths.push_back(filePath);
                }
            }
        }

        if (depOptions.includeDepfile)
            writeDepFile(includePaths, *depOptions.includeDepfile);
    }

    std::vector<std::string_view> modulePaths;
    if (depOptions.moduleDepfile || depOptions.allDepfile) {
        for (auto& tree : depTrees) {
            auto bufferIds = tree->getSourceBufferIds();
            if (!bufferIds.empty()) {
                auto filePath = sourceManager.getBufferName(bufferIds.front());
                if (!filePath.empty())
                    modulePaths.push_back(filePath);
            }
        }

        if (depOptions.moduleDepfile)
            writeDepFile(modulePaths, *depOptions.moduleDepfile);
    }

    if (depOptions.allDepfile) {
        includePaths.insert(includePaths.end(), modulePaths.begin(), modulePaths.end());
        writeDepFile(includePaths, *depOptions.allDepfile);
    }
}

static std::string_view bufferKindToStr(SourceManager::BufferKind kind) {
    switch (kind) {
        case SourceManager::BufferKind::LibraryFile:
            return "library"sv;
        case SourceManager::BufferKind::LibraryMap:
            return "libmap"sv;
        case SourceManager::BufferKind::DesignFile:
            return "design"sv;
        case SourceManager::BufferKind::IncludeFile:
            return "include"sv;
        default:
            return ""sv;
    }
}

bool Driver::parseAllSources(function_ref<void(BufferID, bool, bool)> bufferChangeCB) {
    if (!threadPool) {
        const auto numThreads = options.numThreads.value_or(0u);
        if (numThreads != 1u)
            threadPool = std::make_shared<ThreadPool>(numThreads);
    }

    auto bag = createParseOptionBag();

    if (options.showParsedFiles == true) {
        concurrent_map<size_t, std::vector<std::string>> parsedFiles;
        auto showParsedFilesCB = [&](BufferID buf, bool isBack, bool isSkip) {
            auto filePath = sourceManager.getFilePath(buf);
            std::string msg;
            if (isBack) {
                msg = fmt::format("Back to file '{}'.\n", filePath);
            }
            else {
                auto kind = bufferKindToStr(sourceManager.getBufferKind(buf));
                msg = fmt::format("{} {} file '{}'.\n", isSkip ? "Skipping" : "Parsing", kind,
                                  filePath);
            }

#if defined(SLANG_USE_THREADS)
            size_t idx = BS::this_thread::get_index().value_or(0);
#else
            size_t idx = 0;
#endif
            auto appendMsg = [&](auto& entry) { entry.second.push_back(std::move(msg)); };
            parsedFiles.try_emplace_and_visit(idx, appendMsg, appendMsg);

            if (bufferChangeCB)
                bufferChangeCB(buf, isBack, isSkip);
        };

        bag.insertOrGet<PreprocessorOptions>().bufferChangeCB = showParsedFilesCB;

        syntaxTrees = sourceLoader.loadAndParseSources(bag, threadPool.get());

        std::vector<std::pair<size_t, std::vector<std::string>>> threadOutputs;
        parsedFiles.visit_all([&](auto&& entry) {
            threadOutputs.emplace_back(entry.first, std::move(entry.second));
        });

        std::sort(threadOutputs.begin(), threadOutputs.end(),
                  [](const auto& a, const auto& b) { return a.first < b.first; });
        for (auto& [idx, msgs] : threadOutputs) {
            for (auto& msg : msgs)
                OS::print(msg);
        }
    }
    else {
        if (bufferChangeCB)
            bag.insertOrGet<PreprocessorOptions>().bufferChangeCB = bufferChangeCB;

        syntaxTrees = sourceLoader.loadAndParseSources(bag, threadPool.get());
    }

    if (!reportLoadErrors())
        return false;

    Diagnostics pragmaDiags = diagEngine.setMappingsFromPragmas();
    diagEngine.issue(pragmaDiags);

    Diagnostics bufferDiags = diagEngine.setBufferWarningOptions(
        sourceLoader.getBufferWarningOptions());
    diagEngine.issue(bufferDiags);

    return true;
}

Bag Driver::createParseOptionBag() const {
    Bag bag;
    addParseOptions(bag);
    return bag;
}

Bag Driver::createOptionBag() const {
    Bag bag;
    addParseOptions(bag);
    addCompilationOptions(bag);
    return bag;
}

void Driver::addParseOptions(Bag& bag) const {
    SourceOptions soptions;
    soptions.numThreads = options.numThreads;
    soptions.singleUnit = options.singleUnit == true;
    soptions.onlyLint = options.lintMode();
    soptions.librariesInheritMacros = options.librariesInheritMacros == true;
    soptions.lookUpInterfacePorts = options.compilationFlags.at(
                                        CompilationFlags::AllowTopLevelIfacePorts) == true;

    PreprocessorOptions ppoptions;
    ppoptions.predefines = options.defines;
    ppoptions.undefines = options.undefines;
    ppoptions.predefineSource = "<command-line>";
    ppoptions.languageVersion = languageVersion;
    ppoptions.keywordMapping = options.keywordMapping;
    if (options.maxIncludeDepth.has_value())
        ppoptions.maxIncludeDepth = *options.maxIncludeDepth;
    for (const auto& d : options.ignoreDirectives)
        ppoptions.ignoreDirectives.emplace(d);
    if (options.allowMissingProtectedScopeEnd.has_value())
        ppoptions.allowMissingProtectedScopeEnd = *options.allowMissingProtectedScopeEnd;

    LexerOptions loptions;
    loptions.languageVersion = languageVersion;
    loptions.enableLegacyProtect = options.enableLegacyProtect == true;
    if (options.maxLexerErrors.has_value())
        loptions.maxErrors = *options.maxLexerErrors;

    if (loptions.enableLegacyProtect)
        loptions.commentHandlers["pragma"]["protect"] = {CommentHandler::Protect};

    loptions.allowMacroTrailingSpace = options.allowMacroTrailingSpace.value_or(options.compat ==
                                                                                CompatMode::Vcs);
    loptions.allowDirectiveSpace = options.allowDirectiveSpace.value_or(
        options.compat.has_value() && options.compat != CompatMode::Default);
    loptions.allowBareCR = options.allowBareCR == true;

    for (auto& [common, start, end] : translateOffFormats)
        loptions.commentHandlers[common][start] = {CommentHandler::TranslateOff, end};

    loptions.commentHandlers["slang"]["lint_off"] = {CommentHandler::LintOff};
    loptions.commentHandlers["slang"]["lint_on"] = {CommentHandler::LintOn};
    loptions.commentHandlers["slang"]["lint_save"] = {CommentHandler::LintSave};
    loptions.commentHandlers["slang"]["lint_restore"] = {CommentHandler::LintRestore};
    loptions.commentHandlers["slang"]["lint_waive"] = {CommentHandler::LintWaive};

    ParserOptions poptions;
    poptions.languageVersion = languageVersion;
    if (options.maxParseDepth.has_value())
        poptions.maxRecursionDepth = *options.maxParseDepth;

    bag.set(soptions);
    bag.set(ppoptions);
    bag.set(loptions);
    bag.set(poptions);
}

void Driver::addCompilationOptions(Bag& bag) const {
    CompilationOptions coptions;
    coptions.flags = CompilationFlags::None;
    coptions.languageVersion = languageVersion;
    if (options.maxInstanceDepth.has_value())
        coptions.maxInstanceDepth = *options.maxInstanceDepth;
    if (options.maxGenerateSteps.has_value())
        coptions.maxGenerateSteps = *options.maxGenerateSteps;
    if (options.maxConstexprDepth.has_value())
        coptions.maxConstexprDepth = *options.maxConstexprDepth;
    if (options.maxConstexprSteps.has_value())
        coptions.maxConstexprSteps = *options.maxConstexprSteps;
    if (options.maxConstantSize.has_value())
        coptions.maxConstantSize = *options.maxConstantSize;
    if (options.maxConstexprBacktrace.has_value())
        coptions.maxConstexprBacktrace = *options.maxConstexprBacktrace;
    if (options.maxInstanceArray.has_value())
        coptions.maxInstanceArray = *options.maxInstanceArray;
    if (options.maxEnumValues.has_value())
        coptions.maxEnumValues = *options.maxEnumValues;
    if (options.maxUDPCoverageNotes.has_value())
        coptions.maxUDPCoverageNotes = *options.maxUDPCoverageNotes;
    if (options.errorLimit.has_value())
        coptions.errorLimit = *options.errorLimit * 2;
    if (options.minTypMax.has_value())
        coptions.minTypMax = *options.minTypMax;

    for (auto& [flag, value] : options.compilationFlags) {
        if (value == true)
            coptions.flags |= flag;
    }

    for (auto& name : options.topModules)
        coptions.topModules.emplace(name);
    for (auto& opt : options.paramOverrides)
        coptions.paramOverrides.emplace_back(opt);
    for (auto& lib : options.libraryOrder)
        coptions.defaultLiblist.emplace_back(lib);

    if (options.timeScale.has_value())
        coptions.defaultTimeScale = TimeScale::fromString(*options.timeScale);

    bag.set(coptions);
}

analysis::AnalysisOptions Driver::getAnalysisOptions() const {
    using namespace slang::analysis;

    AnalysisOptions ao;
    ao.flags |= AnalysisFlags::CheckUnused | AnalysisFlags::CheckShadow;

    // The instance driver checks require an extra pass over the design,
    // so only do them if the warnings can actually be issued.
    if (diagEngine.isEnabledAnywhere(diag::UndrivenPortInstance) ||
        diagEngine.isEnabledAnywhere(diag::PartiallyUndrivenPort)) {
        ao.flags |= AnalysisFlags::CheckInstanceDrivers;
    }

    if (options.maxCaseAnalysisSteps)
        ao.maxCaseAnalysisSteps = *options.maxCaseAnalysisSteps;
    if (options.maxLoopAnalysisSteps)
        ao.maxLoopAnalysisSteps = *options.maxLoopAnalysisSteps;

    for (auto& [flag, value] : options.analysisFlags) {
        if (value == true)
            ao.flags |= flag;
    }

    // Set default flags, if not provided by the user.
    if (!options.analysisFlags.at(AnalysisFlags::FullCaseUniquePriority).has_value())
        ao.flags |= AnalysisFlags::FullCaseUniquePriority;

    return ao;
}

std::unique_ptr<Compilation> Driver::createCompilation() {
    SourceLibrary* defaultLib;
    if (options.defaultLibName && !options.defaultLibName->empty())
        defaultLib = sourceLoader.getOrAddLibrary(*options.defaultLibName);
    else
        defaultLib = sourceLoader.getOrAddLibrary("work");

    SLANG_ASSERT(defaultLib);
    defaultLib->isDefault = true;

    auto compilation = std::make_unique<Compilation>(createOptionBag(), defaultLib);
    for (auto& tree : sourceLoader.getLibraryMaps())
        compilation->addSyntaxTree(tree);
    for (auto& tree : syntaxTrees)
        compilation->addSyntaxTree(tree);
    for (auto& subroutine : userDefinedSubroutines)
        compilation->addSystemSubroutine(subroutine);

    return compilation;
}

bool Driver::reportParseDiags() {
    Diagnostics diags;
    for (auto& tree : sourceLoader.getLibraryMaps())
        diags.append_range(tree->diagnostics());
    for (auto& tree : syntaxTrees)
        diags.append_range(tree->diagnostics());

    diags.sort(sourceManager);
    diagEngine.issue(diags);

    return diagEngine.getNumErrors() == 0;
}

void Driver::reportCompilation(Compilation& compilation, bool quiet) {
    // Reclaim clean physical pages of file-backed source buffers after parsing
    // and before AST elaboration allocates peak memory. Subsequent reads of
    // Token rawText slices or diagnostic source snippets transparently fault
    // back only touched 4 KB pages from the OS page cache.
    if (options.evictSourcePages.value_or(true)) {
        sourceManager.getFileManager().evictAllPhysicalPages();
    }

    if (!quiet) {
        auto topInstances = compilation.getRoot().topInstances;
        if (!topInstances.empty()) {
            OS::print(fg(textDiagClient->warningColor), "Top level design units:\n");
            for (auto inst : topInstances)
                OS::print(fmt::format("    {}\n", inst->name));
            OS::print("\n");
        }
    }

    diagEngine.issue(compilation.getAllDiagnostics());
}

std::unique_ptr<AnalysisManager> Driver::runAnalysis(ast::Compilation& compilation) {
    compilation.getAllDiagnostics();
    compilation.freeze();

    auto analysisManager = std::make_unique<analysis::AnalysisManager>(getAnalysisOptions(),
                                                                       threadPool);

    // We can't / shouldn't run analysis in lint-only mode.
    // We'll just return an empty analysis manager in that case.
    if (!options.lintMode()) {
        analysisManager->analyze(compilation);
        diagEngine.issue(analysisManager->getDiagnostics());
    }

    compilation.unfreeze();

    return analysisManager;
}

bool Driver::reportDiagnostics(bool quiet) {
    if (jsonWriter) {
        jsonWriter->endArray();
        OS::writeFile(fs::path(*options.diagJson), jsonWriter->view());
    }

    bool succeeded = diagEngine.getNumErrors() == 0;
    if (!quiet) {
        OS::print("\n");

        if (succeeded)
            OS::print(fg(textDiagClient->highlightColor), "Build succeeded: ");
        else
            OS::print(fg(textDiagClient->errorColor), "Build failed: ");

        OS::print(fmt::format("{} error{}, {} warning{}\n", diagEngine.getNumErrors(),
                              diagEngine.getNumErrors() == 1 ? "" : "s",
                              diagEngine.getNumWarnings(),
                              diagEngine.getNumWarnings() == 1 ? "" : "s"));
    }

    if (auto waiverManager = diagEngine.getWaiverManager()) {
        bool showUnused = options.printUnusedWaivers.value_or(false);
        if (!quiet || showUnused) {
            auto summary = waiverManager->getSummary(showUnused);
            if (!summary.empty())
                OS::print(fmt::format("{}\n", summary));
        }
    }

    return succeeded;
}

bool Driver::runFullCompilation(bool quiet) {
    auto compilation = createCompilation();
    reportCompilation(*compilation, quiet);
    runAnalysis(*compilation);
    return reportDiagnostics(quiet);
}

bool Driver::parseUnitListing(const SourceBuffer& buffer) {
    CommandLine unitCmdLine;
    std::vector<std::string> includes;
    unitCmdLine.add("-I,--incdir,--include-directory,+incdir", includes, "", "",
                    CommandLineFlags::CommaList);

    std::vector<std::string> defines;
    unitCmdLine.add("-D,--define-macro,+define", defines, "");

    std::optional<std::string> libraryName;
    unitCmdLine.add("--library", libraryName, "");

    std::vector<std::string> warningOptions;
    unitCmdLine.add("-W", warningOptions, "Control the specified warning", "<warning>");

    unitCmdLine.add(
        "-C",
        [this](std::string_view value) {
            processCommandFiles(value, /* makeRelative */ true, /* separateUnit */ true,
                                currentCommandFileDir);
            return "";
        },
        "", "", CommandLineFlags::CommaList);

    std::vector<std::string> files;
    unitCmdLine.setPositional(
        [&](std::string_view value) {
            if (!options.excludeExts.empty()) {
                if (size_t extIndex = value.find_last_of('.'); extIndex != std::string_view::npos) {
                    if (options.excludeExts.count(std::string(value.substr(extIndex + 1))))
                        return "";
                }
            }

            files.push_back(std::string(value));
            return "";
        },
        "");

    CommandLine::ParseOptions parseOpts;
    parseOpts.expandEnvVars = true;
    parseOpts.ignoreProgramName = true;
    parseOpts.supportComments = true;
    parseOpts.ignoreDuplicates = true;
    parseOpts.sourceBuffer = buffer;

    if (!unitCmdLine.parse(buffer.data, parseOpts)) {
        issueCommandLineErrors(unitCmdLine);
        return false;
    }

    sourceLoader.addSeparateUnit(files, includes, std::move(defines),
                                 std::move(libraryName).value_or(std::string()),
                                 std::move(warningOptions), currentCommandFileDir);

    return true;
}

std::string Driver::parseMapKeywordVersion(std::string_view value) {
    const size_t plusIndex = value.find_first_of('+');
    if (plusIndex == std::string_view::npos)
        return fmt::format("missing '+' in argument '{}'", value);

    auto versionStr = value.substr(0, plusIndex);
    auto keywordVersion = LexerFacts::getKeywordVersion(versionStr);
    if (!keywordVersion.has_value())
        return fmt::format("'{}' is not a valid keyword version", versionStr);

    value = value.substr(plusIndex + 1);
    while (!value.empty()) {
        auto comma = value.find_first_of(',');
        options.keywordMapping.push_back({std::string(value.substr(0, comma)), *keywordVersion});

        if (comma == std::string_view::npos)
            value = {};
        else
            value = value.substr(comma + 1);
    }

    return "";
}

void Driver::addLibraryFiles(std::string_view pattern, const fs::path& basePath) {
    // Parse the pattern; there's an optional leading library name
    // followed by an equals sign. If not there, we use the default
    // library (represented by the empty string).
    std::string_view libraryName;
    auto index = pattern.find_first_of('=');
    if (index != std::string_view::npos) {
        libraryName = pattern.substr(0, index);
        pattern = pattern.substr(index + 1);
    }
    sourceLoader.addLibraryFiles(libraryName, pattern, basePath);
}

bool Driver::reportLoadErrors() {
    if (auto errors = sourceLoader.getErrors(); !errors.empty()) {
        for (auto& err : errors)
            printError(err);
        return false;
    }
    return true;
}

void Driver::printError(const std::string& message) {
    auto loc = cmdLine.getCurrentLocation();
    if (!loc)
        loc = SourceLocation::NoLocation;

    Diagnostic d(diag::CommandLineError, loc);
    d << message;
    diagEngine.issue(d);
}

void Driver::printWarning(const std::string& message) {
    auto loc = cmdLine.getCurrentLocation();
    if (!loc)
        loc = SourceLocation::NoLocation;

    Diagnostic d(diag::CommandLineWarning, loc);
    d << message;
    diagEngine.issue(d);
}

void Driver::setTerminalColorsEnabled(bool enable) {
    if (enable) {
        OS::setStderrColorsEnabled(true);
        if (OS::fileSupportsColors(stdout))
            OS::setStdoutColorsEnabled(true);
    }
    else {
        OS::setStderrColorsEnabled(false);
        OS::setStdoutColorsEnabled(false);
    }
    textDiagClient->showColors(enable);
}

bool Driver::Options::lintMode() const {
    return compilationFlags.at(CompilationFlags::LintMode) == true;
}

} // namespace slang::driver
