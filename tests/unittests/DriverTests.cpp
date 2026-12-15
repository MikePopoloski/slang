// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <boost_regex.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <fmt/format.h>
#include <fstream>

#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/diagnostics/WaiverManager.h"
#include "slang/driver/Driver.h"
#include "slang/driver/SourceLoader.h"
#include "slang/text/ContentCache.h"
#include "slang/text/SourceManager.h"
#include "slang/util/ScopeGuard.h"
#include "slang/util/ThreadPool.h"

using namespace slang::driver;

static bool stdoutContains(std::string_view text) {
    return contains(OS::capturedStdout, text);
}

TEST_CASE("Driver basic") {
    Driver driver;
    driver.addStandardArgs();

    auto filePath = findTestDir() + "test.sv";
    const char* argv[] = {"testfoo", filePath.c_str()};
    CHECK(driver.parseCommandLine(2, argv));
    CHECK(driver.processOptions());
}

TEST_CASE("Driver processOptions can skip input file check") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    const char* argv[] = {"testfoo"};
    CHECK(driver.parseCommandLine(1, argv));
    CHECK(driver.processOptions(false));
}

TEST_CASE("Driver valid column unit") {
    Driver driver;
    driver.addStandardArgs();

    auto filePath = findTestDir() + "test.sv";

    const char* argv1[] = {"testfoo", "--diag-column-unit=byte", filePath.c_str()};
    CHECK(driver.parseCommandLine(3, argv1));
    CHECK(driver.processOptions());
    CHECK(driver.options.diagColumnUnit == ColumnUnit::Byte);

    const char* argv2[] = {"testfoo", "--diag-column-unit=display", filePath.c_str()};
    CHECK(driver.parseCommandLine(3, argv2));
    CHECK(driver.processOptions());
    CHECK(driver.options.diagColumnUnit == ColumnUnit::Display);
}

TEST_CASE("Driver include order options reach the source manager") {
    for (bool given : {false, true}) {
        Driver driver;
        driver.addStandardArgs();

        // --compat=vcs implies --incdir-first.
        CHECK(driver.parseCommandLine(given ? "testfoo --compat=vcs --disable-local-includes"
                                            : "testfoo"));
        CHECK(driver.processOptions(false));
        CHECK(driver.sourceManager.getIncDirFirst() == given);
        CHECK(driver.sourceManager.getDisableLocalIncludes() == given);
    }
}

TEST_CASE("Driver file preprocess -- obfuscation") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto filePath = findTestDir() + "test.sv";
    const char* argv[] = {"testfoo", filePath.c_str()};
    CHECK(driver.parseCommandLine(2, argv));
    CHECK(driver.processOptions());
    CHECK(driver.runPreprocessor(PreprocessOutputFlags::IncludeComments |
                                 PreprocessOutputFlags::ObfuscateIds |
                                 PreprocessOutputFlags::UseFixedObfuscationSeed));

    auto output = OS::capturedStdout;
    output = boost::regex_replace(output, boost::regex("\r\n"), "\n");

    CHECK(output.starts_with("\nmodule AOOpUHNpKPjVcKHQ;\n"
                             "    // hello\n"
                             "    int LMxOpJDziyYJoPIV = 32'haa_bb??e;\n"
                             "    string pmOPtNbMAqvklYVm = "));

    CHECK(output.ends_with(";\n"
                           "    begin end\n"
                           "endmodule\n"
                           "\n"));
}

TEST_CASE("Driver preprocessed line directives preserve EOF locations") {
    const auto newline = GENERATE(""sv, "\n"sv);
    const auto flags = GENERATE(
        bitmask<PreprocessOutputFlags>(PreprocessOutputFlags::EmitLineDirectives),
        PreprocessOutputFlags::EmitLineDirectives | PreprocessOutputFlags::IncludeSourceInfo);
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();
    REQUIRE(driver.parseCommandLine("slang"));
    REQUIRE(driver.processOptions(false));
    auto buffer = driver.sourceManager.assignText("source.sv", "module m;" + std::string(newline));
    driver.sourceLoader.addBuffer(buffer);
    REQUIRE(driver.runPreprocessor(flags));
    CHECK(contains(OS::capturedStdout, "// source.sv:1\n") ==
          flags.has(PreprocessOutputFlags::IncludeSourceInfo));

    SourceManager sourceManager;
    auto tree = SyntaxTree::fromFileInMemory(OS::capturedStdout, sourceManager, "preprocessed.sv");
    auto eof = tree->root().getLastToken();
    REQUIRE(eof.kind == TokenKind::EndOfFile);
    CHECK(sourceManager.getFileName(eof.location()) == "source.sv");
    CHECK(sourceManager.getLineNumber(eof.location()) == (newline.empty() ? 1 : 2));
    size_t errors = 0;
    for (const auto& diagnostic : tree->diagnostics()) {
        if (diagnostic.isError()) {
            errors++;
            CHECK(diagnostic.code == diag::ExpectedToken);
            CHECK(sourceManager.getFileName(diagnostic.location) == "source.sv");
            CHECK(sourceManager.getLineNumber(diagnostic.location) == 1);
        }
    }
    CHECK(errors == 1);
}

TEST_CASE("Driver command files are processed strictly in order") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto args = fmt::format("testfoo \"{0}\"test.sv -F \"{0}cmd3.f\"", findTestDir());
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());

    std::vector<std::string_view> fileNames;
    for (auto buffer : driver.sourceLoader.loadSources()) {
        auto name = driver.sourceManager.getRawFileName(buffer.id);
        if (auto idx = name.find_last_of("/\\"); idx != name.npos)
            name = name.substr(idx + 1);

        fileNames.push_back(name);
    }

    CHECK(fileNames.size() == 4);
    CHECK(std::ranges::is_sorted(fileNames));
}

TEST_CASE("Driver command line overrides command files") {
    auto guard = OS::captureOutput();

    TempFile commandFile("--std 1800-2017\n--compat all\n");
    auto path = commandFile.path.string();

    for (bool fileFirst : {true, false}) {
        Driver driver;
        driver.addStandardArgs();

        auto args = fileFirst ? fmt::format("testfoo -f \"{}\" --std 1800-2023 --compat vcs", path)
                              : fmt::format("testfoo --std 1800-2023 --compat vcs -f \"{}\"", path);
        CHECK(driver.parseCommandLine(args));
        CHECK(driver.processOptions(false));
        CHECK(driver.options.languageVersion == "1800-2023");
        CHECK(driver.options.compat == CompatMode::Vcs);
    }
}

TEST_CASE("Driver tracks command file metadata") {
    auto guard = OS::captureOutput();

    TempFile fileWithDefs("-D FOO=1\n-D BAR=2\n");
    TempFile emptyFile("");
    TempFile extraFile("");

    Driver driver;
    driver.addStandardArgs();
    REQUIRE(driver.processCommandFiles(fileWithDefs.path.string(), false, false));
    REQUIRE(driver.processCommandFiles(emptyFile.path.string(), false, false));
    {
        auto guard = driver.setCurrentCommandFile(extraFile.path);
        const char* argv[] = {"testfoo", "-D", "BAZ=3"};
        REQUIRE(driver.parseCommandLine(3, argv));
    }
    const char* argv[] = {"testfoo", "-D", "NOT_ATTRIBUTED=1"};
    REQUIRE(driver.parseCommandLine(3, argv));

    std::error_code ec;
    auto expectedPath = fs::weakly_canonical(fileWithDefs.path, ec);
    REQUIRE(!ec);
    auto expectedEmptyPath = fs::weakly_canonical(emptyFile.path, ec);
    REQUIRE(!ec);
    auto expectedJsonPath = fs::weakly_canonical(extraFile.path, ec);
    REQUIRE(!ec);

    auto& commandFileMetadata = driver.getCommandFileMetadata();
    auto it = commandFileMetadata.find(expectedPath);
    REQUIRE(it != commandFileMetadata.end());
    CHECK(it->second.defines == std::vector<std::string>{"FOO=1", "BAR=2"});

    auto emptyIt = commandFileMetadata.find(expectedEmptyPath);
    REQUIRE(emptyIt != commandFileMetadata.end());
    CHECK(emptyIt->second.defines.empty());

    auto jsonIt = commandFileMetadata.find(expectedJsonPath);
    REQUIRE(jsonIt != commandFileMetadata.end());
    CHECK(jsonIt->second.defines == std::vector<std::string>{"BAZ=3"});
}

TEST_CASE("SourceLoader doesn't reload names satisfied by later worklist entries") {
    SourceManager sourceManager;

    auto top = SyntaxTree::fromText(R"(
module top;
    leaf leaf();
    mid mid();
endmodule
)",
                                    sourceManager, "", "load_tree_top.sv");

    SourceLoader::SyntaxTreeList trees;
    trees.push_back(top);

    flat_hash_map<std::string_view, SourceBuffer> buffers;
    buffers["mid"] = sourceManager.assignText("load_tree_mid.sv", R"(
module mid;
endmodule
module leaf;
endmodule
)");

    int leafLookups = 0;
    SourceLoader::loadTrees(trees,
                            [&](std::string_view name) {
                                if (name == "leaf")
                                    leafLookups++;
                                if (auto it = buffers.find(name); it != buffers.end())
                                    return it->second;
                                return SourceBuffer();
                            },
                            sourceManager, {});

    CHECK(leafLookups == 0);
    CHECK(trees.size() == 2);
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("SourceLoader loads search libraries in parallel depths") {
    SourceManager sourceManager;

    auto top = SyntaxTree::fromText(R"(
module top;
    a a();
    b b();
    c c();
    d d();
endmodule
)",
                                    sourceManager, "", "load_tree_parallel_top.sv");

    SourceLoader::SyntaxTreeList trees;
    trees.push_back(top);

    flat_hash_map<std::string_view, SourceBuffer> buffers;
    buffers["a"] = sourceManager.assignText("load_tree_a.sv", "module a; e e(); endmodule");
    buffers["b"] = sourceManager.assignText("load_tree_b.sv", "module b; f f(); endmodule");
    buffers["c"] = sourceManager.assignText("load_tree_c.sv", "module c; g g(); endmodule");
    buffers["d"] = sourceManager.assignText("load_tree_d.sv", "module d; h h(); endmodule");
    buffers["e"] = sourceManager.assignText("load_tree_e.sv", "module e; endmodule");
    buffers["f"] = sourceManager.assignText("load_tree_f.sv", "module f; endmodule");
    buffers["g"] = sourceManager.assignText("load_tree_g.sv", "module g; endmodule");
    buffers["h"] = sourceManager.assignText("load_tree_h.sv", "module h; endmodule");

    ThreadPool pool(4);
    SourceLoader::loadTrees(
        trees,
        [&](std::string_view name) {
            if (auto it = buffers.find(name); it != buffers.end())
                return it->second;
            return SourceBuffer();
        },
        sourceManager, {}, {}, &pool);

    CHECK(trees.size() == 9);
}

TEST_CASE("SourceLoader skips parallel depth trees satisfied by earlier loads") {
    SourceManager sourceManager;

    auto top = SyntaxTree::fromText(R"(
module top;
    leaf leaf();
    a a();
    b b();
    mid mid();
endmodule
)",
                                    sourceManager, "", "load_tree_parallel_skip_top.sv");

    SourceLoader::SyntaxTreeList trees;
    trees.push_back(top);

    flat_hash_map<std::string_view, SourceBuffer> buffers;
    buffers["leaf"] = sourceManager.assignText("load_tree_leaf.sv", "module leaf; endmodule");
    buffers["mid"] = sourceManager.assignText("load_tree_mid.sv", R"(
module mid;
    helper helper();
endmodule
)");
    buffers["helper"] = sourceManager.assignText("load_tree_helper.sv", R"(
module helper;
endmodule
module leaf;
endmodule
)");
    buffers["a"] = sourceManager.assignText("load_tree_a.sv", "module a; endmodule");
    buffers["b"] = sourceManager.assignText("load_tree_b.sv", "module b; endmodule");

    ThreadPool pool(4);
    SourceLoader::loadTrees(
        trees,
        [&](std::string_view name) {
            if (auto it = buffers.find(name); it != buffers.end())
                return it->second;
            return SourceBuffer();
        },
        sourceManager, {}, {}, &pool);

    CHECK(trees.size() == 5);

    Compilation compilation;
    for (auto& tree : trees)
        compilation.addSyntaxTree(tree);

    NO_COMPILATION_ERRORS;
}

TEST_CASE("Driver libdir search loads parallel dependency depths") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    auto root = fs::temp_directory_path(ec);
    REQUIRE(!ec);
    root /= fmt::format("slang-libdir-{}", OS::getpid());
    fs::remove_all(root, ec);
    fs::create_directories(root, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&] { fs::remove_all(root, ec); });

    auto writeFile = [](const fs::path& path, std::string_view text) {
        std::ofstream out(path);
        REQUIRE(out.good());
        out << text;
    };

    writeFile(root / "top.sv", R"(
module top;
    a a();
    b b();
    c c();
    d d();
endmodule
)");
    writeFile(root / "a.qv", "module a; e e(); endmodule");
    writeFile(root / "b.qv", "module b; f f(); endmodule");
    writeFile(root / "c.qv", "module c; g g(); endmodule");
    writeFile(root / "d.qv", "module d; h h(); endmodule");
    writeFile(root / "e.qv", "module e; endmodule");
    writeFile(root / "f.qv", "module f; endmodule");
    writeFile(root / "g.qv", "module g; endmodule");
    writeFile(root / "h.qv", "module h; endmodule");

    Driver driver;
    driver.addStandardArgs();

    auto args = fmt::format("testfoo \"{}\" --libdir \"{}\" --libext .qv --top top -j 4",
                            (root / "top.sv").string(), root.string());
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());
    CHECK(driver.reportParseDiags());
    CHECK(driver.syntaxTrees.size() == 9);

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, true);
    CHECK(driver.reportDiagnostics(true));
}
#endif

TEST_CASE("Driver library files with explicit name") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto testDir = findTestDir();
    auto args = fmt::format("testfoo \"{0}test6.sv\" --single-unit --libraries-inherit-macros "
                            " \"-I{0}/nested\" \"-vlibfoo={0}/library/.../*.sv\"",
                            testDir);
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());
    CHECK(driver.reportParseDiags());

    auto& sm = driver.sourceManager;
    for (auto buf : sm.getAllBuffers()) {
        // Ignore include files and macro buffers.
        if (sm.isMacroLoc(SourceLocation(buf, 0)) || sm.getIncludedFrom(buf))
            continue;

        auto lib = sm.getLibraryFor(buf);
        auto name = sm.getRawFileName(buf);
        if (contains(name, "test6.sv")) {
            CHECK(!lib);
        }
        else {
            REQUIRE(lib);
            CHECK(lib->name == "libfoo");
        }
    }
}

TEST_CASE("Driver load library maps") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto testDir = findTestDir();
    auto args = fmt::format("testfoo \"{0}test6.sv\" --libmap \"{0}/library/lib.map\"", testDir);
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());
    CHECK(driver.reportParseDiags());

    auto& sm = driver.sourceManager;
    for (auto buf : sm.getAllBuffers()) {
        // Ignore include files and macro buffers.
        if (sm.isMacroLoc(SourceLocation(buf, 0)) || sm.getIncludedFrom(buf))
            continue;

        auto name = sm.getRawFileName(buf);
        if (contains(name, ".map"))
            continue;

        auto lib = sm.getLibraryFor(buf);
        REQUIRE(lib);
        if (contains(name, "libmod.qv") || contains(name, "pkg.sv") || contains(name, "other.sv")) {
            CHECK(lib->name == "libfoo");
        }
        else {
            CHECK(lib->name == "libsys");
        }
    }

    CHECK(driver.sourceLoader.getLibraryMaps().size() == 2);
}

TEST_CASE("Driver file kind tracking") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto testDir = findTestDir();
    auto args = fmt::format("testfoo \"{0}test6.sv\" --libmap \"{0}/library/lib.map\" -v "
                            "\"{0}test5.sv\" \"{0}test6.sv\"",
                            testDir);
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());

    auto& sm = driver.sourceManager;
    for (auto buf : sm.getAllBuffers()) {
        auto name = sm.getRawFileName(buf);
        auto kind = sm.getBufferKind(buf);
        if (contains(name, ".map"))
            CHECK(kind == SourceManager::BufferKind::LibraryMap);
        else if (contains(name, "test5.sv"))
            CHECK(kind == SourceManager::BufferKind::LibraryFile);
        else if (contains(name, "test6.sv"))
            CHECK(kind == SourceManager::BufferKind::DesignFile);
        else if (contains(name, "macro.svh"))
            CHECK(kind == SourceManager::BufferKind::IncludeFile);
    }
}

TEST_CASE("Driver separate unit listing") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto args = fmt::format("testfoo \"{0}test5.sv\" -C \"{0}unit.f\" -v \"lib2={0}test6.sv\"",
                            findTestDir());
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, false);
    CHECK(driver.reportDiagnostics(false));
    CHECK(stdoutContains("Build succeeded"));

    auto& root = compilation->getRoot();
    REQUIRE(root.topInstances.size() == 1);
    CHECK(root.topInstances[0]->getSourceLibrary()->name == "work");
    CHECK(root.topInstances[0]->name == "k");

    auto units = compilation->getCompilationUnits();
    REQUIRE(units.size() == 3);
    REQUIRE(units[1]->getSourceLibrary() != nullptr);
    REQUIRE(units[2]->getSourceLibrary() != nullptr);
    CHECK(units[1]->getSourceLibrary()->name == "lib2");
    CHECK(units[2]->getSourceLibrary()->name == "mylib");

    auto defs = compilation->getDefinitions();
    auto it = std::ranges::find_if(defs, [](auto sym) {
        return sym->kind == SymbolKind::Definition && sym->name == "mod1" &&
               sym->getSourceLibrary() && sym->getSourceLibrary()->name == "mylib";
    });
    CHECK(it != defs.end());
}

TEST_CASE("Driver customize default lib name") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto args = fmt::format("testfoo \"{0}test5.sv\" -v \"blah={0}test6.sv\" --defaultLibName blah",
                            findTestDir());
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, false);
    CHECK(driver.reportDiagnostics(false));
    CHECK(stdoutContains("Build succeeded"));

    auto& root = compilation->getRoot();
    REQUIRE(root.topInstances.size() == 1);
    CHECK(root.topInstances[0]->getSourceLibrary()->name == "blah");
    CHECK(root.topInstances[0]->name == "k");

    auto units = compilation->getCompilationUnits();
    REQUIRE(units.size() == 2);
    REQUIRE(units[0]->getSourceLibrary() != nullptr);
    REQUIRE(units[1]->getSourceLibrary() != nullptr);
    CHECK(units[0]->getSourceLibrary()->name == "blah");
    CHECK(units[1]->getSourceLibrary()->name == "blah");
}

TEST_CASE("Driver single-unit gives library files their own tree") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();

    auto testDir = findTestDir();
    auto args = fmt::format("testfoo --single-unit "
                            "\"{0}libsplit_top.sv\" \"{0}libsplit_lib.sv\" "
                            "--libmap \"{0}libsplit.map\"",
                            testDir);
    CHECK(driver.parseCommandLine(args));
    CHECK(driver.processOptions());
    CHECK(driver.parseAllSources());
    CHECK(driver.reportParseDiags());

    REQUIRE(driver.syntaxTrees.size() == 2);

    int defaultUnits = 0, libraryUnits = 0;
    for (auto& tree : driver.syntaxTrees) {
        if (tree->isLibraryUnit)
            ++libraryUnits;
        else
            ++defaultUnits;
    }
    CHECK(defaultUnits == 1);
    CHECK(libraryUnits == 1);
}

TEST_CASE("Driver basic with ParseOptions") {
    Driver driver;
    driver.addStandardArgs();

    auto filePath = findTestDir() + "test.sv";
    const char* argv[] = {"testfoo", filePath.c_str(), "--lint-only", "--lint-only"};
    slang::CommandLine::ParseOptions parseOptions;
    parseOptions.ignoreDuplicates = true;
    CHECK(driver.parseCommandLine(4, argv, parseOptions));
    CHECK(driver.processOptions());
}

TEST_CASE("SourceLoader owns strings in uniqueExtensions") {
    TempFile commandFile("+libext+.v+.h+.V+.sv+\n");
    Driver driver;
    driver.addStandardArgs();
    auto path = commandFile.path.string();
    const char* argv[] = {"testfoo", "-f", path.c_str(), "-f", path.c_str()};
    CHECK(driver.parseCommandLine(5, argv));
}

TEST_CASE("Driver dependencies distinguish top-level and nested declarations") {
    auto reverseOrder = GENERATE(false, true);
    auto trim = GENERATE(false, true);
    auto topName = GENERATE("top", "Endpoint");
    auto guard = OS::captureOutput();

    Driver driver;
    DepFileOptions depOptions;
    depOptions.moduleDepfile = "-";
    depOptions.depfileSort = true;
    depOptions.depfileTrim = trim;
    driver.options.topModules = {topName};

    auto addTree = [&](std::string_view path, std::string_view text) {
        driver.syntaxTrees.push_back(
            SyntaxTree::fromFileInMemory(text, driver.sourceManager, "", path));
    };
    addTree("models.sv", R"(
package helpers;
    class Endpoint;
    endclass
    class Model;
        static int value;
    endclass
    int initialValue = Model::value;
endpackage
package other;
    class Endpoint;
    endclass
endpackage
)");
    addTree("top.sv", R"(
module top;
    Endpoint endpoint();
    helpers::Endpoint model;
    import other::Endpoint;
    import helpers::Model;
    int initialValue = Model::value;
endmodule
)");
    addTree("endpoint.sv", R"(
module Endpoint;
    leaf child();
endmodule
)");
    addTree("leaf.sv", "module leaf; endmodule\n");
    addTree("unused.sv", "package unused; class Endpoint; endclass endpackage\n");

    if (reverseOrder)
        std::ranges::reverse(driver.syntaxTrees);

    REQUIRE(driver.reportParseDiags());
    driver.writeDepFiles(depOptions);
    INFO(OS::capturedStderr);
    CHECK(driver.diagEngine.getNumWarnings() == 0);

    auto& output = OS::capturedStdout;
    CHECK(stdoutContains("endpoint.sv\n"));
    CHECK(stdoutContains("leaf.sv\n"));
    CHECK(output.find("leaf.sv\n") < output.find("endpoint.sv\n"));
    CHECK(stdoutContains("unused.sv\n") == !trim);

    bool includesTop = !trim || topName == "top"sv;
    CHECK(stdoutContains("models.sv\n") == includesTop);
    CHECK(stdoutContains("top.sv\n") == includesTop);
    if (includesTop) {
        CHECK(output.find("endpoint.sv\n") < output.find("top.sv\n"));
        CHECK(output.find("models.sv\n") < output.find("top.sv\n"));
    }
    CHECK(std::ranges::count(output, '\n') == 2 + 2 * int(includesTop) + int(!trim));
}

TEST_CASE("SourceLoader finds modules with names matching package classes") {
    SourceManager sourceManager;
    SourceLoader::SyntaxTreeList trees;
    trees.push_back(SyntaxTree::fromText(R"(
package helpers;
    class Endpoint; endclass
endpackage
module top;
    Endpoint endpoint();
    helpers::Endpoint model;
endmodule
)",
                                         sourceManager));

    auto buffer = sourceManager.assignText("endpoint.sv", "module Endpoint; endmodule");
    SourceLoader::loadTrees(
        trees, [&](std::string_view name) { return name == "Endpoint" ? buffer : SourceBuffer(); },
        sourceManager, {});

    CHECK(trees.size() == 2);

    Compilation compilation;
    for (auto& tree : trees)
        compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Driver dependencies retain virtual interface definitions") {
    auto reverseOrder = GENERATE(false, true);
    auto guard = OS::captureOutput();

    Driver driver;
    DepFileOptions depOptions;
    depOptions.moduleDepfile = "-";
    depOptions.depfileSort = true;
    depOptions.depfileTrim = true;
    driver.options.topModules = {"top"};

    auto addTree = [&](std::string_view path, std::string_view text) {
        driver.syntaxTrees.push_back(
            SyntaxTree::fromFileInMemory(text, driver.sourceManager, "", path));
    };
    addTree("top.sv", "module top; models::Monitor monitor; endmodule\n");
    addTree("models.sv", R"(
package models;
    class Monitor;
        virtual interface plain_if plain;
        virtual data_if #(.WIDTH(8)).sink data;
    endclass
endpackage
)");
    addTree("plain.sv", "interface plain_if; endinterface\n");
    addTree("data.sv", R"(
interface data_if #(parameter WIDTH = 1);
    logic [WIDTH-1:0] value;
    modport sink(input value);
endinterface
)");
    addTree("unused.sv", "interface unused_if; endinterface\n");

    if (reverseOrder)
        std::ranges::reverse(driver.syntaxTrees);

    REQUIRE(driver.reportParseDiags());
    driver.writeDepFiles(depOptions);
    INFO(OS::capturedStderr);
    CHECK(driver.diagEngine.getNumWarnings() == 0);

    auto& output = OS::capturedStdout;
    CHECK(stdoutContains("plain.sv\n"));
    CHECK(stdoutContains("data.sv\n"));
    CHECK(stdoutContains("models.sv\n"));
    CHECK(stdoutContains("top.sv\n"));
    CHECK_FALSE(stdoutContains("unused.sv\n"));
    CHECK(output.find("plain.sv\n") < output.find("models.sv\n"));
    CHECK(output.find("data.sv\n") < output.find("models.sv\n"));
    CHECK(output.find("models.sv\n") < output.find("top.sv\n"));
    CHECK(std::ranges::count(output, '\n') == 4);
}

TEST_CASE("SourceLoader finds virtual interface definitions") {
    SourceManager sourceManager;
    SourceLoader::SyntaxTreeList trees;
    trees.push_back(
        SyntaxTree::fromText("module top; virtual bus_if bus; endmodule\n", sourceManager));

    auto buffer = sourceManager.assignText("bus.sv", "interface bus_if; endinterface\n");
    SourceLoader::loadTrees(
        trees, [&](std::string_view name) { return name == "bus_if" ? buffer : SourceBuffer(); },
        sourceManager, {});

    CHECK(trees.size() == 2);

    Compilation compilation;
    for (auto& tree : trees)
        compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("SourceLoader finds interface ports when top-level interface ports are allowed") {
    auto allowInterfacePorts = GENERATE(false, true);
    auto nonAnsi = GENERATE(false, true);
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();
    REQUIRE(driver.parseCommandLine(allowInterfacePorts ? "slang --allow-toplevel-iface-ports"
                                                        : "slang"));
    REQUIRE(driver.processOptions(false));

    driver.syntaxTrees.push_back(SyntaxTree::fromText(
        nonAnsi ? "typedef logic data_t; module top(bus, value); bus_if.sink bus; "
                  "input data_t value; endmodule\n"
                : "typedef logic data_t; module top(bus_if.sink bus, input data_t value); "
                  "endmodule\n",
        driver.sourceManager));
    auto interfaceBuffer = driver.sourceManager.assignText("bus.sv", R"(
interface bus_if;
    logic value;
    modport sink(input value);
    leaf child();
endinterface
)");
    auto leafBuffer = driver.sourceManager.assignText("leaf.sv", "interface leaf; endinterface\n");
    std::vector<std::string_view> lookups;
    SourceLoader::loadTrees(
        driver.syntaxTrees,
        [&](std::string_view name) {
            lookups.push_back(name);
            if (name == "bus_if")
                return interfaceBuffer;
            if (name == "leaf")
                return leafBuffer;
            return SourceBuffer();
        },
        driver.sourceManager, driver.createParseOptionBag());

    if (allowInterfacePorts) {
        CHECK(lookups == std::vector<std::string_view>{"bus_if", "leaf"});
        CHECK(driver.syntaxTrees.size() == 3);
        auto compilation = driver.createCompilation();
        INFO(report(compilation->getAllDiagnostics()));
        CHECK(compilation->getAllDiagnostics().empty());
    }
    else {
        CHECK(lookups.empty());
        CHECK(driver.syntaxTrees.size() == 1);
    }
}

TEST_CASE("SourceLoader loads interface instances without guessing ambiguous port types") {
    SourceManager sourceManager;
    SourceLoader::SyntaxTreeList trees;
    trees.push_back(SyntaxTree::fromText(R"(
typedef logic data_t;
module consumer(bus_if bus, bus_if.sink explicit_bus, input data_t value);
endmodule
module top;
    bus_if bus();
    consumer dut(bus, bus, 1'b0);
endmodule
)",
                                         sourceManager));

    auto buffer = sourceManager.assignText("bus.sv", R"(
interface bus_if;
    logic value;
    modport sink(input value);
endinterface
)");
    std::vector<std::string_view> lookups;
    SourceLoader::loadTrees(trees,
                            [&](std::string_view name) {
                                lookups.push_back(name);
                                return name == "bus_if" ? buffer : SourceBuffer();
                            },
                            sourceManager, {});

    CHECK(lookups == std::vector<std::string_view>{"bus_if"});
    CHECK(trees.size() == 2);

    Compilation compilation;
    for (auto& tree : trees)
        compilation.addSyntaxTree(tree);
    NO_COMPILATION_ERRORS;
}

TEST_CASE("Driver dependencies distinguish explicit interface ports from data types") {
    auto guard = OS::captureOutput();

    Driver driver;
    DepFileOptions depOptions;
    depOptions.moduleDepfile = "-";
    depOptions.depfileSort = true;
    depOptions.depfileTrim = true;
    driver.options.topModules = {"top"};

    auto addTree = [&](std::string_view path, std::string_view text) {
        driver.syntaxTrees.push_back(
            SyntaxTree::fromFileInMemory(text, driver.sourceManager, "", path));
    };
    addTree("top.sv", "typedef logic data_t; "
                      "module top(bus_if.sink bus, input data_t value); endmodule\n");
    addTree("bus.sv", "interface bus_if; logic value; modport sink(input value); "
                      "leaf child(); endinterface\n");
    addTree("leaf.sv", "interface leaf; endinterface\n");
    addTree("data_t.sv", "module data_t; endmodule\n");
    addTree("unused.sv", "interface unused_if; endinterface\n");

    REQUIRE(driver.reportParseDiags());
    driver.writeDepFiles(depOptions);
    INFO(OS::capturedStderr);
    CHECK(driver.diagEngine.getNumWarnings() == 0);
    CHECK(OS::capturedStdout == "leaf.sv\nbus.sv\ntop.sv\n");
}

TEST_CASE("Driver --diag-json flushes parse diagnostics") {
    auto guard = OS::captureOutput();

    Driver driver;
    driver.addStandardArgs();
    CHECK(driver.parseCommandLine("testfoo --diag-json -"));
    CHECK(driver.processOptions(/* checkFiles */ false));

    driver.syntaxTrees.push_back(SyntaxTree::fromFileInMemory(
        "module m; logic x\nendmodule\n", driver.sourceManager, "", "broken.sv"));

    CHECK_FALSE(driver.reportParseDiags());
    CHECK_FALSE(driver.reportDiagnostics(/* quiet */ true));
    CHECK(contains(OS::capturedStdout, "\"severity\": \"error\""));
    CHECK(contains(OS::capturedStdout, "\"code\": \"ExpectedToken\""));
    CHECK(contains(OS::capturedStdout, "broken.sv:1:18"));
}

TEST_CASE("Driver -F resolves relative include, suppress, and waiver paths") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path cmdDir = fs::path(findTestDir()) / "basepath";
    fs::path canonCmdDir = fs::weakly_canonical(cmdDir, ec);
    REQUIRE(!ec);

    ScopedCwd cwdGuard(fs::path(findTestDir()) / "library");

    Driver driver;
    driver.addStandardArgs();

    DepFileOptions depOptions;
    driver.cmdLine.add("--Mall,--all-deps", depOptions.allDepfile, "", "<file>",
                       CommandLineFlags::FilePath);
    driver.cmdLine.add("--Minclude,--include-deps", depOptions.includeDepfile, "", "<file>",
                       CommandLineFlags::FilePath);
    driver.cmdLine.add("--Mmodule,--module-deps", depOptions.moduleDepfile, "", "<file>",
                       CommandLineFlags::FilePath);

    std::string cmdFileStr = getU8Str(cmdDir / "files.f");
    const char* argv[] = {"testfoo", "-F", cmdFileStr.c_str()};
    REQUIRE(driver.parseCommandLine(3, argv));

    CHECK(driver.options.diagJson == getU8Str(canonCmdDir / "diag.json"));
    CHECK(depOptions.allDepfile == getU8Str(canonCmdDir / "all.d"));
    CHECK(depOptions.includeDepfile == getU8Str(canonCmdDir / "inc.d"));
    CHECK(depOptions.moduleDepfile == getU8Str(canonCmdDir / "mod.d"));

    // Clear output file option before processing so the read-only fixture directory is not written.
    driver.options.diagJson.reset();

    REQUIRE(driver.processOptions());
    REQUIRE(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, false);
    CHECK(driver.reportDiagnostics(false));
    CHECK(driver.diagEngine.getNumErrors() == 0);
    CHECK(driver.diagEngine.getNumWarnings() == 0);
    REQUIRE(driver.diagEngine.getWaiverManager() != nullptr);
    CHECK(driver.diagEngine.getWaiverManager()->getAppliedCount() == 1);
    CHECK(fs::current_path(ec) == cwdGuard.currentPath);
}

TEST_CASE("Driver -C resolves relative unit sources and includes without changing CWD") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseDir = fs::path(findTestDir()) / "basepath";
    ScopedCwd cwdGuard(fs::path(findTestDir()) / "library");

    Driver driver;
    driver.addStandardArgs();

    std::string unitFileStr = getU8Str(baseDir / "unit.f");
    const char* argv[] = {"testfoo", "-C", unitFileStr.c_str()};
    REQUIRE(driver.parseCommandLine(3, argv));
    CHECK(driver.sourceLoader.getErrors().empty());
    REQUIRE(driver.processOptions());
    REQUIRE(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, false);
    CHECK(driver.reportDiagnostics(false));
    CHECK(driver.diagEngine.getNumErrors() == 0);
    CHECK(fs::current_path(ec) == cwdGuard.currentPath);
}

TEST_CASE("Driver nested -F/-f/-C and parseCommandLine basePath preserve process CWD") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseDir = fs::path(findTestDir()) / "basepath";
    fs::path innerDir = baseDir / "inner";
    fs::path dotsBaseDir = baseDir / "a...b";

    ScopedCwd cwdGuard(fs::path(findTestDir()) / "library");

    // 1. Nested -F -> -F, -F -> -f, and relative -y/--libmap without CWD mutation.
    {
        Driver driver;
        driver.addStandardArgs();
        std::string outerStr = getU8Str(baseDir / "outer.f");
        const char* argv[] = {"testfoo", "-F", outerStr.c_str()};
        REQUIRE(driver.parseCommandLine(3, argv));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }

    // 2. Failing nested -F enters and unwinds commandFileDirGuard so outer entries still resolve.
    {
        Driver driver;
        driver.addStandardArgs();
        std::string outerErrStr = getU8Str(baseDir / "outer_err.f");
        const char* argv[] = {"testfoo", "-F", outerErrStr.c_str()};
        CHECK(!driver.parseCommandLine(3, argv));
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);

        const auto cmdLineErrors = driver.diagEngine.getNumErrors();
        REQUIRE(cmdLineErrors > 0);
        CHECK(driver.sourceLoader.getErrors().empty());

        auto filePaths = driver.sourceLoader.getFilePaths();
        fs::path canonOuterMod = fs::weakly_canonical(baseDir / "outer_mod.sv", ec);
        REQUIRE(!ec);
        CHECK(std::ranges::find(filePaths, canonOuterMod) != filePaths.end());

        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());
        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.diagEngine.getNumErrors() == cmdLineErrors);
    }

    // 3. Nested -C -> -C resolves relative to inner unit file.
    {
        Driver driver;
        driver.addStandardArgs();
        std::string outerUStr = getU8Str(baseDir / "outer_u.f");
        const char* argv[] = {"testfoo", "-C", outerUStr.c_str()};
        REQUIRE(driver.parseCommandLine(3, argv));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }

    // 4. Direct parseCommandLine(..., parseOptions) honors parseOptions.basePath.
    {
        Driver driver;
        driver.addStandardArgs();
        CommandLine::ParseOptions parseOpts;
        parseOpts.ignoreProgramName = true;
        parseOpts.basePath = baseDir;
        REQUIRE(driver.parseCommandLine("-I inc outer_mod.sv"sv, parseOpts));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }

    // 5. C-style parseCommandLine(argc, argv, parseOptions) honors parseOptions.basePath.
    {
        Driver driver;
        driver.addStandardArgs();
        CommandLine::ParseOptions parseOpts;
        parseOpts.basePath = baseDir;
        const char* argv[] = {"testfoo", "-I", "inc", "outer_mod.sv"};
        REQUIRE(driver.parseCommandLine(4, argv, parseOpts));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }

    // 6. Direct processCommandFiles(..., makeRelative=false, ..., basePath) honors basePath.
    {
        Driver driver;
        driver.addStandardArgs();
        REQUIRE(driver.processCommandFiles("inner/plain.f", /* makeRelative */ false,
                                           /* separateUnit */ false, baseDir));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }

    // 7. -F inside a directory whose name contains glob metacharacters ("...") does not treat
    // basePath as a wildcard pattern in addUserDirectories/addSystemDirectories.
    {
        Driver driver;
        driver.addStandardArgs();
        std::string dotsStr = getU8Str(dotsBaseDir / "dots.f");
        const char* argv[] = {"testfoo", "-F", dotsStr.c_str()};
        REQUIRE(driver.parseCommandLine(3, argv));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(driver.sourceManager.addUserDirectories("nonexistent_dir", dotsBaseDir));
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }

    // 8. -I ../inc inside a symlinked -F basePath (both canonicalized via -F and
    // uncanonicalized via ParseOptions::basePath / addUserDirectories) resolves on disk
    // rather than lexically collapsing <symlink>/.. before filesystem resolution.
    {
        TempDir linkRoot("slang_driver_symlink_basepath_test");
        fs::path linkDir = linkRoot.path / "link_to_inner";
        std::error_code symEc;
        fs::create_directory_symlink(innerDir, linkDir, symEc);
        if (!symEc) {
            {
                Driver driver;
                driver.addStandardArgs();
                std::string linkF = getU8Str(linkDir / "rel_parent_inc.f");
                const char* argv[] = {"testfoo", "-F", linkF.c_str()};
                REQUIRE(driver.parseCommandLine(3, argv));
                REQUIRE(driver.processOptions());
                REQUIRE(driver.parseAllSources());

                auto compilation = driver.createCompilation();
                driver.reportCompilation(*compilation, true);
                CHECK(driver.reportDiagnostics(true));
                CHECK(driver.diagEngine.getNumErrors() == 0);
                CHECK(fs::current_path(ec) == cwdGuard.currentPath);
            }

#if !defined(_WIN32)
            // On POSIX, an uncanonicalized symlinked basePath resolves `<symlink>/..`
            // relative to the symlink target on disk. On Windows, Win32 path parsing
            // lexically collapses `<symlink>\..` before NTFS evaluates the reparse point.
            {
                Driver driver;
                driver.addStandardArgs();
                CommandLine::ParseOptions parseOpts;
                parseOpts.ignoreProgramName = true;
                parseOpts.basePath = linkDir;
                REQUIRE(driver.parseCommandLine("-I ../inc ../outer_mod.sv"sv, parseOpts));
                CHECK(!driver.sourceManager.addUserDirectories("../inc", linkDir));
                REQUIRE(driver.processOptions());
                REQUIRE(driver.parseAllSources());

                auto compilation = driver.createCompilation();
                driver.reportCompilation(*compilation, true);
                CHECK(driver.reportDiagnostics(true));
                CHECK(driver.diagEngine.getNumErrors() == 0);
                CHECK(fs::current_path(ec) == cwdGuard.currentPath);
            }
#endif
        }
    }

    // 9. Empty patterns with a non-empty basePath are no-ops (must not append basePath
    // as an include/search directory or enumerate files inside basePath).
    {
        Driver driver;
        driver.addStandardArgs();
        std::string cmdF = getU8Str(baseDir / "trailing_comma.f");
        const char* argv[] = {"testfoo", "-F", cmdF.c_str()};
        REQUIRE(driver.parseCommandLine(3, argv));
        REQUIRE(driver.processOptions());
        CHECK(!driver.sourceManager.readHeader("base_hdr.svh", SourceLocation(), nullptr, false, {})
                   .has_value());
        CHECK(driver.sourceManager.readHeader("real_hdr.svh", SourceLocation(), nullptr, false, {})
                  .has_value());
        CHECK(driver.processCommandFiles("", false, false, baseDir));
        CHECK(!driver.sourceManager.addUserDirectories("", baseDir));
        CHECK(!driver.sourceManager.addSystemDirectories("", baseDir));
        CHECK(!driver.sourceManager.readHeader("base_hdr.svh", SourceLocation(), nullptr, false, {})
                   .has_value());
        CHECK(!driver.sourceManager.readHeader("base_hdr.svh", SourceLocation(), nullptr, true, {})
                   .has_value());

        SourceManager loaderSm;
        SourceLoader loader(loaderSm);
        loader.addFiles("", baseDir);
        loader.addLibraryFiles("mylib", "", baseDir);
        loader.addSearchDirectories("", baseDir);
        const std::vector<std::string> emptyPatterns = {""};
        loader.addSeparateUnit(emptyPatterns, emptyPatterns, {}, "", {}, baseDir);
        CHECK(!loader.hasFiles());
        CHECK(loader.loadAndParseSources(Bag()).empty());
        CHECK(loader.getErrors().empty());
    }

    // 10. Named -v <lib>=<relpath> resolves relative to -F / ParseOptions::basePath.
    {
        {
            Driver driver;
            driver.addStandardArgs();
            std::string cmdF = getU8Str(baseDir / "named_lib.f");
            const char* argv[] = {"testfoo", "-F", cmdF.c_str()};
            REQUIRE(driver.parseCommandLine(3, argv));
            REQUIRE(driver.processOptions());
            REQUIRE(driver.parseAllSources());

            auto compilation = driver.createCompilation();
            driver.reportCompilation(*compilation, true);
            CHECK(driver.reportDiagnostics(true));
            CHECK(driver.diagEngine.getNumErrors() == 0);
            CHECK(fs::current_path(ec) == cwdGuard.currentPath);
        }

        {
            Driver driver;
            driver.addStandardArgs();
            CommandLine::ParseOptions parseOpts;
            parseOpts.ignoreProgramName = true;
            parseOpts.basePath = baseDir;
            REQUIRE(
                driver.parseCommandLine("-v mylib=libs/lib_mod_file.sv use_named.sv"sv, parseOpts));
            REQUIRE(driver.processOptions());
            REQUIRE(driver.parseAllSources());

            auto compilation = driver.createCompilation();
            driver.reportCompilation(*compilation, true);
            CHECK(driver.reportDiagnostics(true));
            CHECK(driver.diagEngine.getNumErrors() == 0);
            CHECK(fs::current_path(ec) == cwdGuard.currentPath);
        }
    }

    // 11. Engaged empty ParseOptions::basePath falls back to process CWD (like std::nullopt).
    {
        Driver driver;
        driver.addStandardArgs();
        CommandLine::ParseOptions parseOpts;
        parseOpts.ignoreProgramName = true;
        parseOpts.basePath = fs::path{};
        REQUIRE(driver.parseCommandLine("pkg.sv"sv, parseOpts));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, true);
        CHECK(driver.reportDiagnostics(true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
        CHECK(fs::current_path(ec) == cwdGuard.currentPath);
    }
}

TEST_CASE("Driver --map-keyword-version matches dot-segments and symlinks") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    TempDir tempDir("slang_driver_kw_test");
    fs::path legacyDir = tempDir.path / "legacy";
    fs::path subDir = tempDir.path / "sub";
    fs::create_directories(legacyDir, ec);
    REQUIRE(!ec);
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);

    // In 1364-2001 `logic` is an identifier, whereas in 1800-2017 it is a
    // keyword.
    fs::path legacyFile = legacyDir / "old.vh";
    {
        std::ofstream out(legacyFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "wire logic = 1'b0;\n";
    }

    fs::path linkFile = subDir / "linked_old.vh";
    fs::create_symlink(legacyFile, linkFile, ec);
    const bool hasSymlink = !ec;

    fs::path topFile = subDir / "top.sv";
    {
        std::ofstream out(topFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module m1;\n";
        out << "`include \"../legacy/old.vh\"\n";
        out << "endmodule\n";
        if (hasSymlink) {
            out << "module m2;\n";
            out << "`include \"./linked_old.vh\"\n";
            out << "endmodule\n";
        }
    }

    std::string canonPattern = getU8Str(fs::weakly_canonical(legacyDir, ec)) + "/*";
    REQUIRE(!ec);
    std::string kwArg = "1364-2001+" + canonPattern;
    std::string topStr = getU8Str(topFile);

    Driver driver;
    driver.addStandardArgs();
    const char* argv[] = {"testfoo",     "--std",       "1800-2017", "--map-keyword-version",
                          kwArg.c_str(), topStr.c_str()};
    REQUIRE(driver.parseCommandLine(6, argv));
    REQUIRE(driver.processOptions());
    REQUIRE(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, /* quiet */ true);
    CHECK(driver.reportDiagnostics(/* quiet */ true));
    CHECK(driver.diagEngine.getNumErrors() == 0);
}

TEST_CASE("SourceLoader - findBuffer symlink/alias deduplication") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    TempDir tempDir("slang_srcloader_dedup_test");
    auto realDir = tempDir.path / "real";
    auto searchDir = tempDir.path / "search";
    fs::create_directories(realDir, ec);
    REQUIRE(!ec);
    fs::create_directories(searchDir, ec);
    REQUIRE(!ec);

    auto fooFile = realDir / "foo_mod.sv";
    auto barFile = realDir / "bar_mod.sv";
    {
        std::ofstream(fooFile, std::ios::binary) << "module foo_mod; endmodule\n";
        std::ofstream(barFile, std::ios::binary) << "module bar_mod; endmodule\n";
    }

    // 1. findBuffer() skips already-loaded files reached via canonical path when originally
    // loaded through an uncanonical alias (UniqueID deduplicates).
    {
        SourceManager sm;
        SourceLoader loader(sm);
        auto uncanonBar = searchDir / ".." / "real" / "bar_mod.sv";
        auto loaded = sm.readSource(getU8Str(uncanonBar));
        REQUIRE(loaded.has_value());
        REQUIRE(!sm.isCached(getU8Str(barFile)));

        loader.addSearchDirectories(getU8Str(realDir));
        auto duplicate = loader.findBuffer("bar_mod");
        CHECK(!duplicate);

        // A genuinely unloaded module in the same search directory is still found.
        auto fresh = loader.findBuffer("foo_mod");
        REQUIRE(static_cast<bool>(fresh));
        CHECK(sm.getCanonicalPath(fresh.id) == getU8Str(fooFile));
    }

    // 2. findBuffer() skips already-loaded files reached via symlink in -y search dir.
    {
        auto linkBar = searchDir / "bar_mod.sv";
        std::error_code symEc;
        fs::create_symlink(barFile, linkBar, symEc);
        if (!symEc) {
            SourceManager sm;
            SourceLoader loader(sm);
            auto loaded = sm.readSource(getU8Str(barFile));
            REQUIRE(loaded.has_value());
            REQUIRE(!sm.isCached(getU8Str(linkBar)));

            loader.addSearchDirectories(getU8Str(searchDir));
            auto duplicate = loader.findBuffer("bar_mod");
            CHECK(!duplicate);
        }
    }
}

TEST_CASE("Driver --show-parsed-files prints opened file paths") {
    auto guard = OS::captureOutput();

    ScopedCwd cwdGuard(fs::path(findTestDir()) / "basepath");

    std::string expectedTop = getU8Str(cwdGuard.currentPath / "inner" / "show_parsed_top.sv");
    std::string expectedInc = getU8Str((cwdGuard.currentPath / "inner") / "../show_parsed_hdr.svh");
    std::string expectedGuarded = getU8Str((cwdGuard.currentPath / "inner") /
                                           "../show_parsed_guarded.svh");

    Driver driver;
    driver.addStandardArgs();
    const char* argv[] = {"testfoo", "--show-parsed-files", "inner/show_parsed_top.sv"};
    REQUIRE(driver.parseCommandLine(3, argv));
    REQUIRE(driver.processOptions());
    OS::capturedStdout.clear();
    REQUIRE(driver.parseAllSources());

    CHECK(OS::capturedStdout.find("Parsing design file '" + expectedTop + "'.") !=
          std::string::npos);
    CHECK(OS::capturedStdout.find("Parsing include file '" + expectedInc + "'.") !=
          std::string::npos);
    CHECK(OS::capturedStdout.find("Parsing include file '" + expectedGuarded + "'.") !=
          std::string::npos);
    CHECK(OS::capturedStdout.find("Skipping include file '" + expectedGuarded + "'.") !=
          std::string::npos);
    CHECK(OS::capturedStdout.find("Back to file '" + expectedTop + "'.") != std::string::npos);
}

TEST_CASE("Driver depfiles deduplicate physical headers across path aliases") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    TempDir tempDir("slang_driver_dep_dedup_test");
    fs::path baseTemp = tempDir.path;
    fs::path incDir = baseTemp / "inc";
    fs::create_directories(incDir / "sub", ec);
    REQUIRE(!ec);

    fs::path hdrFile = incDir / "common.svh";
    {
        std::ofstream out(hdrFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "// common header\n";
    }
    fs::path symFile = incDir / "sym_common.svh";
    fs::create_symlink(hdrFile, symFile, ec);
    const bool hasSymlink = !ec;

    fs::path topFile = baseTemp / "top.sv";
    {
        std::ofstream out(topFile, std::ios::binary);
        REQUIRE(out.is_open());
        // Include the unnormalized spelling first so depfile emission must
        // collapse `sub/..` rather than relying on the clean spelling winning.
        out << "`include \"inc/sub/../common.svh\"\n";
        out << "`include \"inc/common.svh\"\n";
        if (hasSymlink) {
            out << "`include \"inc/sym_common.svh\"\n";
        }
        out << "module top; endmodule\n";
    }

    fs::path incDep = baseTemp / "inc.d";
    fs::path allDep = baseTemp / "all.d";
    std::string incDepStr = getU8Str(incDep);
    std::string allDepStr = getU8Str(allDep);
    std::string incDirStr = getU8Str(baseTemp);
    std::string topStr = getU8Str(topFile);

    Driver driver;
    driver.addStandardArgs();
    DepFileOptions depOptions;
    depOptions.includeDepfile = incDepStr;
    depOptions.allDepfile = allDepStr;
    const char* argv[] = {"testfoo", "-I", incDirStr.c_str(), topStr.c_str()};
    REQUIRE(driver.parseCommandLine(4, argv));
    REQUIRE(driver.processOptions());
    REQUIRE(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, /* quiet */ true);
    driver.writeDepFiles(depOptions);
    CHECK(driver.reportDiagnostics(/* quiet */ true));
    CHECK(driver.diagEngine.getNumErrors() == 0);

    auto readLines = [](const fs::path& p) {
        std::ifstream in(p);
        std::vector<std::string> lines;
        std::string line;
        while (std::getline(in, line)) {
            if (!line.empty())
                lines.push_back(line);
        }
        return lines;
    };
    auto readRawLines = [](const fs::path& p) {
        std::ifstream in(p);
        std::vector<std::string> lines;
        std::string line;
        while (std::getline(in, line))
            lines.push_back(line);
        return lines;
    };

    fs::path canonCwd = fs::weakly_canonical(fs::current_path(ec), ec);
    REQUIRE(!ec);
    auto expectedHdr = getU8Str(hdrFile.lexically_proximate(canonCwd));
    auto incLines = readLines(incDep);
    auto allLines = readLines(allDep);
    REQUIRE(incLines.size() == 1);
    CHECK(incLines[0].find("sub") == std::string::npos);
    CHECK(fs::path(incLines[0]) == fs::path(incLines[0]).lexically_normal());
    CHECK(incLines[0] == expectedHdr);
    CHECK(allLines.size() == 2);

    // writeDepFiles() continues emitting normalized proximate paths even when
    // setDisableProximatePaths(true) is set on SourceManager.
    driver.sourceManager.setDisableProximatePaths(true);
    driver.writeDepFiles(depOptions);
    auto incLinesDisabled = readLines(incDep);
    REQUIRE(incLinesDisabled.size() == 1);
    CHECK(incLinesDisabled[0] == expectedHdr);

    // <symlink_dir>/../common/defs.svh must resolve via canonical path rather than
    // lexically collapsing link_dir/.. into a nonexistent workspace path, and
    // symlink-first include order must emit the canonical target path deterministically.
    {
        fs::path wsDir = baseTemp / "sym_ws";
        fs::path realCommon = baseTemp / "real_ip" / "common";
        fs::path realRtl = baseTemp / "real_ip" / "rtl";
        fs::create_directories(wsDir, ec);
        REQUIRE(!ec);
        fs::create_directories(realCommon, ec);
        REQUIRE(!ec);
        fs::create_directories(realRtl, ec);
        REQUIRE(!ec);

        fs::path defsFile = realCommon / "defs.svh";
        {
            std::ofstream out(defsFile, std::ios::binary);
            REQUIRE(out.is_open());
            out << "`define SYM_DEP_VAL 7\n";
        }

        fs::path linkRtl = wsDir / "link_rtl";
        std::error_code symEc;
        fs::create_directory_symlink(realRtl, linkRtl, symEc);
        if (!symEc) {
            fs::path topSym = wsDir / "top_sym.sv";
            {
                std::ofstream out(topSym, std::ios::binary);
                REQUIRE(out.is_open());
                out << "`include \"link_rtl/../common/defs.svh\"\n";
                out << "`include \"" << getU8Str(defsFile) << "\"\n";
                out << "module top_sym; localparam int X = `SYM_DEP_VAL; endmodule\n";
            }

            ScopedCwd cwdGuard(wsDir);

            Driver symDriver;
            symDriver.addStandardArgs();
            std::string topSymStr = getU8Str(topSym);
            const char* symArgv[] = {"testfoo", topSymStr.c_str()};
            REQUIRE(symDriver.parseCommandLine(2, symArgv));
            REQUIRE(symDriver.processOptions());
            REQUIRE(symDriver.parseAllSources());

            fs::path symIncDep = wsDir / "sym_inc.d";
            DepFileOptions symDepOpts;
            symDepOpts.includeDepfile = getU8Str(symIncDep);
            symDriver.writeDepFiles(symDepOpts);

            auto symLines = readLines(symIncDep);
            REQUIRE(symLines.size() == 1);
            fs::path expectedDefsCanon = fs::weakly_canonical(defsFile, ec);
            REQUIRE(!ec);
            std::string expectedDefsProx = getU8Str(
                expectedDefsCanon.lexically_proximate(cwdGuard.currentPath));
            CHECK(symLines[0] == expectedDefsProx);
            CHECK(symLines[0] != "common/defs.svh");
            CHECK(fs::exists(wsDir / fs::path(symLines[0]), ec));
        }
    }

    // Virtual files with dot segments emit normalized paths, and foreign-SourceManager
    // SyntaxTrees are skipped cleanly without asserting or emitting blank depfile lines.
    {
        Driver virtDriver;
        virtDriver.addStandardArgs();
        virtDriver.sourceManager.assignText("inc/sub/../virt_hdr.svh", "`define VHDR 1\n");
        auto vBuf = virtDriver.sourceManager.assignText(
            "sub/../virt_mod.sv",
            "`include \"inc/sub/../virt_hdr.svh\"\nmodule virt_mod; endmodule\n");
        virtDriver.syntaxTrees.push_back(SyntaxTree::fromBuffer(vBuf, virtDriver.sourceManager));

        // Append a tree built with a foreign SourceManager whose BufferIDs are out of range
        // of virtDriver.sourceManager.
        SourceManager foreignSm;
        for (int i = 0; i < 8; ++i)
            foreignSm.assignText("pad_" + std::to_string(i) + ".sv", "module pad; endmodule\n");
        foreignSm.assignText("foreign_hdr.svh", "`define FHDR 1\n");
        auto fBuf = foreignSm.assignText(
            "foreign_mod.sv", "`include \"foreign_hdr.svh\"\nmodule foreign_mod; endmodule\n");
        virtDriver.syntaxTrees.push_back(SyntaxTree::fromBuffer(fBuf, foreignSm));

        fs::path vIncDep = baseTemp / "virt_inc.d";
        fs::path vModDep = baseTemp / "virt_mod.d";
        DepFileOptions vDepOpts;
        vDepOpts.includeDepfile = getU8Str(vIncDep);
        vDepOpts.moduleDepfile = getU8Str(vModDep);
        virtDriver.writeDepFiles(vDepOpts);

        auto vIncLines = readRawLines(vIncDep);
        auto vModLines = readRawLines(vModDep);
        REQUIRE(vIncLines.size() == 1);
        CHECK(vIncLines[0] == getU8Str(fs::path("inc") / "virt_hdr.svh"));
        REQUIRE(vModLines.size() == 1);
        CHECK(vModLines[0] == "virt_mod.sv");
    }

    // Symlinked CWD still emits clean relative paths (not ../real_ws/... escapes).
    {
        fs::path realCwdDir = baseTemp / "real_cwd_ws";
        fs::path linkCwdDir = baseTemp / "link_cwd_ws";
        fs::create_directories(realCwdDir, ec);
        REQUIRE(!ec);
        {
            std::ofstream outHdr(realCwdDir / "hdr_cwd.svh", std::ios::binary);
            REQUIRE(outHdr.is_open());
            outHdr << "`define CWD_HDR_VAL 1\n";
            std::ofstream outTop(realCwdDir / "top_cwd.sv", std::ios::binary);
            REQUIRE(outTop.is_open());
            outTop << "`include \"hdr_cwd.svh\"\nmodule top_cwd; endmodule\n";
        }

        std::error_code symEc;
        fs::create_directory_symlink(realCwdDir, linkCwdDir, symEc);
        if (!symEc) {
            // Keep uncanonicalized linkCwdDir as process CWD to test symlinked CWD handling.
            fs::path origCwd = fs::current_path(ec);
            REQUIRE(!ec);
            fs::current_path(linkCwdDir, ec);
            REQUIRE(!ec);
            ScopeGuard restoreCwd([&]() {
                std::error_code restoreEc;
                fs::current_path(origCwd, restoreEc);
            });

            Driver linkCwdDriver;
            linkCwdDriver.addStandardArgs();
            const char* linkArgv[] = {"testfoo", "top_cwd.sv"};
            REQUIRE(linkCwdDriver.parseCommandLine(2, linkArgv));
            REQUIRE(linkCwdDriver.processOptions());
            REQUIRE(linkCwdDriver.parseAllSources());

            fs::path linkModDep = realCwdDir / "link_mod.d";
            fs::path linkIncDep = realCwdDir / "link_inc.d";
            DepFileOptions linkDepOpts;
            linkDepOpts.moduleDepfile = getU8Str(linkModDep);
            linkDepOpts.includeDepfile = getU8Str(linkIncDep);
            linkCwdDriver.writeDepFiles(linkDepOpts);

            auto modLines = readLines(linkModDep);
            auto incLinesLink = readLines(linkIncDep);
            REQUIRE(modLines.size() == 1);
            CHECK(modLines[0] == "top_cwd.sv");
            REQUIRE(incLinesLink.size() == 1);
            CHECK(incLinesLink[0] == "hdr_cwd.svh");
        }
    }
}

TEST_CASE("Driver depfiles preserve hard-linked headers while deduplicating aliases") {
    // Hard links share an OS inode (FileEntry*) but have distinct canonical paths.
    // Both must be emitted in --Minclude / --Mall (matching prior slang and clang -MM)
    // so incremental builds remain sound if one link is replaced via unlink+rename,
    // while symlinks and './' aliases still collapse to a single canonical entry.
    auto guard = OS::captureOutput();

    std::error_code ec;
    TempDir tempDir("slang_driver_dep_hardlink_test");
    fs::path incDir = tempDir.path / "inc";
    REQUIRE(fs::create_directories(incDir, ec));

    fs::path hdrFile = incDir / "common.svh";
    {
        std::ofstream out(hdrFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "// shared header\n";
    }

    fs::path hardFile = incDir / "hard_common.svh";
    std::error_code hardEc;
    fs::create_hard_link(hdrFile, hardFile, hardEc);
    if (hardEc)
        return;

    fs::path symFile = incDir / "sym_common.svh";
    std::error_code symEc;
    fs::create_symlink(hdrFile, symFile, symEc);
    const bool hasSymlink = !symEc;

    fs::path topFile = tempDir.path / "top.sv";
    {
        std::ofstream out(topFile, std::ios::binary);
        REQUIRE(out.is_open());
        out << "`include \"inc/common.svh\"\n";
        out << "`include \"inc/./common.svh\"\n";
        if (hasSymlink)
            out << "`include \"inc/sym_common.svh\"\n";
        out << "`include \"inc/hard_common.svh\"\n";
        out << "`include \"inc/./hard_common.svh\"\n";
        out << "module top; endmodule\n";
    }

    ScopedCwd cwdGuard(tempDir.path);
    fs::path incDep = tempDir.path / "inc.d";
    fs::path allDep = tempDir.path / "all.d";
    std::string incDirStr = getU8Str(tempDir.path);
    std::string topStr = getU8Str(topFile);

    Driver driver;
    driver.addStandardArgs();
    DepFileOptions depOptions;
    depOptions.includeDepfile = getU8Str(incDep);
    depOptions.allDepfile = getU8Str(allDep);
    const char* argv[] = {"testfoo", "-I", incDirStr.c_str(), topStr.c_str()};
    REQUIRE(driver.parseCommandLine(4, argv));
    REQUIRE(driver.processOptions());
    REQUIRE(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, /* quiet */ true);
    driver.writeDepFiles(depOptions);
    CHECK(driver.reportDiagnostics(/* quiet */ true));
    CHECK(driver.diagEngine.getNumErrors() == 0);

    auto readLines = [](const fs::path& p) {
        std::ifstream in(p);
        std::vector<std::string> lines;
        std::string line;
        while (std::getline(in, line)) {
            if (!line.empty())
                lines.push_back(line);
        }
        return lines;
    };

    const std::string expectedCommon = getU8Str(fs::path("inc") / "common.svh");
    const std::string expectedHard = getU8Str(fs::path("inc") / "hard_common.svh");

    auto incLines = readLines(incDep);
    REQUIRE(incLines.size() == 2);
    CHECK(incLines[0] == expectedCommon);
    CHECK(incLines[1] == expectedHard);

    auto allLines = readLines(allDep);
    REQUIRE(allLines.size() == 3);
    CHECK(allLines[0] == expectedCommon);
    CHECK(allLines[1] == expectedHard);
    CHECK(allLines[2] == "top.sv");
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("Driver pre-parseCommandLine filesVolatile avoids mmap on command files") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    TempDir tempDir("slang_driver_vol_cmd_test");
    fs::path baseTemp = tempDir.path;
    fs::create_directories(baseTemp / "sub", ec);
    REQUIRE(!ec);

    auto srcPath = baseTemp / "top.sv";
    {
        std::ofstream out(srcPath, std::ios::binary);
        REQUIRE(out.is_open());
        out << "module top; endmodule\n";
    }

    // Exceed max(16 KB, pageSize) with non-page-multiple size so non-volatile
    // command/libmap reads would otherwise mmap.
    const std::string pad(65536 + 123, ' ');

    auto nestedCmdPath = baseTemp / "sub" / "nested.f";
    {
        std::ofstream out(nestedCmdPath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out << getU8Str(srcPath) << "\n";
        out << "// " << pad << "\n";
    }

    auto cmdPath = baseTemp / "large.f";
    {
        std::ofstream out(cmdPath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out << "-F sub/nested.f\n";
        out << "// " << pad << "\n";
    }

    auto libmapPath = baseTemp / "large.map";
    {
        std::ofstream out(libmapPath, std::ios::binary | std::ios::trunc);
        REQUIRE(out.is_open());
        out << "library mylib top.sv;\n";
        out << "// " << pad << "\n";
    }

    std::string cmdStr = getU8Str(cmdPath);
    std::string libmapStr = getU8Str(libmapPath);
    Driver driver;
    driver.addStandardArgs();
    driver.sourceManager.setFilesVolatile(true);
    const char* argv[] = {"testfoo", "-F", cmdStr.c_str(), "--libmap", libmapStr.c_str()};
    REQUIRE(driver.parseCommandLine(5, argv));
    CHECK(driver.sourceManager.getFilesVolatile());

    flat_hash_set<std::string> verifiedPaths;
    for (BufferID buf : driver.sourceManager.getAllBuffers()) {
        FileEntryRef entry = driver.sourceManager.getFileEntryRefForID(buf);
        if (!entry)
            continue;
        const ContentCache* cache = entry->getContentCache();
        REQUIRE(cache != nullptr);
        CHECK(!cache->buffer->isMemoryMapped());
        verifiedPaths.emplace(driver.sourceManager.getCanonicalPath(buf));
    }
    for (const auto& filePath : {cmdPath, nestedCmdPath, libmapPath}) {
        fs::path canonPath = fs::weakly_canonical(filePath, ec);
        REQUIRE(!ec);
        CHECK(verifiedPaths.contains(getU8Str(canonPath)));
    }
}
#endif
