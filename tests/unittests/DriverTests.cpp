// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"
#include <boost_regex.hpp>
#include <catch2/generators/catch_generators.hpp>
#include <fmt/format.h>
#include <fstream>

#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/driver/Driver.h"
#include "slang/driver/SourceLoader.h"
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

TEST_CASE("Library map file path that can't be a path") {
    auto mapPath = fs::temp_directory_path() / "slang_invalid_utf8.map";
    {
        std::ofstream out(mapPath, std::ios::binary);
        out << "library lib \"\xff.sv\";\n";
    }

    SourceManager sm;
    SourceLoader loader(sm);
    loader.addLibraryMaps(getU8Str(mapPath), {}, {});

    auto errors = loader.getErrors();
    auto isEncodingError = [](auto& e) {
        return e.find("slang_invalid_utf8.map': ") != std::string::npos &&
               e.ends_with("library map file path is not valid UTF-8");
    };
#if defined(_WIN32)
    CHECK(std::ranges::count_if(errors, isEncodingError) == 1);
#else
    CHECK(std::ranges::none_of(errors, isEncodingError));
#endif

    std::error_code ec;
    fs::remove(mapPath, ec);
}

#if defined(SLANG_USE_THREADS)
TEST_CASE("Driver parallel skewed file parsing preserves diagnostic and AST order") {
    const bool singleUnit = GENERATE(false, true);

    std::error_code ec;
    auto root = fs::temp_directory_path(ec);
    REQUIRE(!ec);
    root /= fmt::format("slang-skewed-det-{}", OS::getpid());
    fs::remove_all(root, ec);
    auto libDir = root / "libdir";
    fs::create_directories(libDir, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&] { fs::remove_all(root, ec); });

    auto writeFile = [](const fs::path& path, std::string_view text) {
        std::ofstream out(path);
        REQUIRE(out.good());
        out << text;
    };

    auto makeLargeModule = [](std::string_view name, size_t wireCount) {
        std::string text = fmt::format("module {}(input logic [3:0] a, output logic [1:0] y);\n",
                                       name);
        for (size_t k = 0; k < wireCount; k++)
            text += fmt::format("    wire [3:0] w_{0} = a + 4'd{1};\n", k, k & 0xf);
        text += fmt::format("    wire [1:0] trunc = w_{};\n", wireCount - 1);
        text += "    assign y = trunc;\nendmodule\n";
        return text;
    };

    std::vector<std::string> fileArgs;
    for (int i = 0; i < 12; i++) {
        auto fname = root / fmt::format("f_{:02d}.sv", i);
        fileArgs.push_back(fname.string());
        if (i == 0 || i == 11) {
            writeFile(fname, makeLargeModule(fmt::format("m_{:02d}", i), 1500));
        }
        else if (i == 5) {
            writeFile(fname, "module m_05(input logic [3:0] a, output logic [1:0] y);\n"
                             "    logic [1:0] la;\n"
                             "    lib_helper ua(.a(a), .y(la));\n"
                             "    wire [1:0] trunc = 4'hF;\n"
                             "    assign y = trunc ^ la;\n"
                             "endmodule\n");
        }
        else {
            writeFile(fname, fmt::format("module m_{0:02d}(input logic [3:0] a, "
                                         "output logic [1:0] y);\n"
                                         "    wire [1:0] trunc = 4'hF;\n"
                                         "    assign y = trunc & a[1:0];\n"
                                         "endmodule\n",
                                         i));
        }
    }

    writeFile(libDir / "lib_helper.sv", makeLargeModule("lib_helper", 1200));

    std::string refStderr;
    size_t refTreeCount = 0;

    for (int threads : {1, 4, 8}) {
        auto guard = OS::captureOutput();

        Driver driver;
        driver.addStandardArgs();

        std::vector<std::string> argStrings = {"testfoo", "-Weverything",
                                               "-y",      libDir.string(),
                                               "-j",      std::to_string(threads)};
        if (singleUnit)
            argStrings.push_back("--single-unit");
        argStrings.insert(argStrings.end(), fileArgs.begin(), fileArgs.end());

        std::vector<const char*> argv;
        argv.reserve(argStrings.size());
        for (const auto& s : argStrings)
            argv.push_back(s.c_str());

        REQUIRE(driver.parseCommandLine((int)argv.size(), argv.data()));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());
        CHECK(driver.reportParseDiags());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, /* quiet */ true);
        CHECK(driver.reportDiagnostics(/* quiet */ true));

        if (!singleUnit) {
            REQUIRE(driver.syntaxTrees.size() == 13);
            CHECK(driver.sourceManager
                      .getRawFileName(
                          driver.syntaxTrees[0]->root().getFirstToken().location().buffer())
                      .ends_with("f_00.sv"));
            CHECK(driver.sourceManager
                      .getRawFileName(
                          driver.syntaxTrees[11]->root().getFirstToken().location().buffer())
                      .ends_with("f_11.sv"));
        }
        else {
            REQUIRE(driver.syntaxTrees.size() == 2);
        }

        if (threads == 1) {
            refStderr = OS::capturedStderr;
            refTreeCount = driver.syntaxTrees.size();
            auto p0 = refStderr.find("f_00.sv");
            auto p5 = refStderr.find("f_05.sv");
            auto p11 = refStderr.find("f_11.sv");
            REQUIRE(p0 != std::string::npos);
            REQUIRE(p5 != std::string::npos);
            REQUIRE(p11 != std::string::npos);
            CHECK(p0 < p5);
            CHECK(p5 < p11);
        }
        else {
            CHECK(driver.syntaxTrees.size() == refTreeCount);
            CHECK(OS::capturedStderr == refStderr);
        }
    }
}

TEST_CASE("Driver parallel skewed libdir batch preserves determinism") {
    std::error_code ec;
    auto root = fs::temp_directory_path(ec);
    REQUIRE(!ec);
    root /= fmt::format("slang-skewed-libdir-{}", OS::getpid());
    fs::remove_all(root, ec);
    auto libDir = root / "libdir";
    fs::create_directories(libDir, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&] { fs::remove_all(root, ec); });

    auto writeFile = [](const fs::path& path, std::string_view text) {
        std::ofstream out(path);
        REQUIRE(out.good());
        out << text;
    };

    auto makeLargeLib = [](std::string_view name, size_t wireCount) {
        std::string text = fmt::format("module {}(input logic [3:0] a, output logic [1:0] y);\n",
                                       name);
        for (size_t k = 0; k < wireCount; k++)
            text += fmt::format("    wire [3:0] w_{0} = a + 4'd{1};\n", k, k & 0xf);
        text += fmt::format("    wire [1:0] trunc = w_{};\n", wireCount - 1);
        text += "    assign y = trunc;\nendmodule\n";
        return text;
    };

    auto topFile = root / "top.sv";
    writeFile(topFile, "module top(input logic [3:0] a, output logic [1:0] y);\n"
                       "    logic [1:0] la, lb, lc, ld;\n"
                       "    lib_a ua(.a(a), .y(la));\n"
                       "    lib_b ub(.a(a), .y(lb));\n"
                       "    lib_c uc(.a(a), .y(lc));\n"
                       "    lib_d ud(.a(a), .y(ld));\n"
                       "    assign y = la ^ lb ^ lc ^ ld;\n"
                       "endmodule\n");

    writeFile(libDir / "lib_a.sv", makeLargeLib("lib_a", 1200));
    writeFile(libDir / "lib_b.sv", "module lib_b(input logic [3:0] a, output logic [1:0] y);\n"
                                   "    wire [1:0] trunc = 4'd5;\n"
                                   "    assign y = trunc;\n"
                                   "endmodule\n");
    writeFile(libDir / "lib_c.sv", "module lib_c(input logic [3:0] a, output logic [1:0] y);\n"
                                   "    wire [1:0] trunc = 4'd6;\n"
                                   "    assign y = trunc;\n"
                                   "endmodule\n");
    writeFile(libDir / "lib_d.sv", makeLargeLib("lib_d", 1000));

    std::string refStderr;
    for (int threads : {4, 8}) {
        auto guard = OS::captureOutput();

        Driver driver;
        driver.addStandardArgs();

        std::vector<std::string> argStrings = {
            "testfoo",       "-Weverything", "-y", libDir.string(), "-j", std::to_string(threads),
            topFile.string()};
        std::vector<const char*> argv;
        argv.reserve(argStrings.size());
        for (const auto& s : argStrings)
            argv.push_back(s.c_str());

        REQUIRE(driver.parseCommandLine((int)argv.size(), argv.data()));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());
        CHECK(driver.reportParseDiags());
        REQUIRE(driver.syntaxTrees.size() == 5);

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, /* quiet */ true);
        CHECK(driver.reportDiagnostics(/* quiet */ true));

        if (threads == 4) {
            refStderr = OS::capturedStderr;
            CHECK(contains(refStderr, "lib_a.sv"));
            CHECK(contains(refStderr, "lib_d.sv"));
        }
        else {
            CHECK(OS::capturedStderr == refStderr);
        }
    }
}

TEST_CASE("Driver parallel separate units and deferred libraries preserve determinism") {
    std::error_code ec;
    auto root = fs::temp_directory_path(ec);
    REQUIRE(!ec);
    root /= fmt::format("slang-sep-lib-det-{}", OS::getpid());
    fs::remove_all(root, ec);
    fs::create_directories(root, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&] { fs::remove_all(root, ec); });

    auto writeFile = [](const fs::path& path, std::string_view text) {
        std::ofstream out(path);
        REQUIRE(out.good());
        out << text;
    };

    auto mainFile = root / "main.sv";
    writeFile(mainFile, "`define BASE_W 4\n"
                        "module main_top;\n"
                        "    l_0 i0(); l_1 i1(); l_2 i2(); l_3 i3();\n"
                        "endmodule\n");

    std::vector<std::string> baseArgs = {"testfoo", "-Weverything", "--single-unit",
                                         "--libraries-inherit-macros", mainFile.string()};
    for (int i = 0; i < 4; i++) {
        auto unitFile = root / fmt::format("unit_{}.sv", i);
        std::string unitText = fmt::format("module u_{}();\n", i);
        if (i == 0) {
            for (int k = 0; k < 800; k++)
                unitText += fmt::format("    wire [3:0] uw_{} = 4'd1;\n", k);
        }
        unitText += "    wire [1:0] u_trunc = 4'd7;\nendmodule\n";
        writeFile(unitFile, unitText);

        auto unitCmdFile = root / fmt::format("unit_{}.f", i);
        writeFile(unitCmdFile, fmt::format("\"{}\"\n", unitFile.generic_string()));
        baseArgs.push_back("-C");
        baseArgs.push_back(unitCmdFile.string());

        auto libFile = root / fmt::format("lib_{}.sv", i);
        std::string libText = fmt::format("module l_{}();\n", i);
        if (i == 3) {
            for (int k = 0; k < 800; k++)
                libText += fmt::format("    wire [`BASE_W-1:0] lw_{} = 4'd2;\n", k);
        }
        libText += "    wire [1:0] l_trunc = 4'd7;\nendmodule\n";
        writeFile(libFile, libText);
        baseArgs.push_back("-v");
        baseArgs.push_back(libFile.string());
    }

    std::string refStderr;
    for (int threads : {1, 4}) {
        auto guard = OS::captureOutput();

        Driver driver;
        driver.addStandardArgs();

        auto argStrings = baseArgs;
        argStrings.push_back("-j");
        argStrings.push_back(std::to_string(threads));

        std::vector<const char*> argv;
        argv.reserve(argStrings.size());
        for (const auto& s : argStrings)
            argv.push_back(s.c_str());

        REQUIRE(driver.parseCommandLine((int)argv.size(), argv.data()));
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());
        CHECK(driver.reportParseDiags());
        REQUIRE(driver.syntaxTrees.size() == 9);

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, /* quiet */ true);
        CHECK(driver.reportDiagnostics(/* quiet */ true));

        if (threads == 1) {
            refStderr = OS::capturedStderr;
            CHECK(contains(refStderr, "u_trunc"));
        }
        else {
            CHECK(OS::capturedStderr == refStderr);
        }
    }
}

TEST_CASE("SourceLoader handles missing files in parallel dispatch") {
    std::error_code ec;
    auto root = fs::temp_directory_path(ec);
    REQUIRE(!ec);
    root /= fmt::format("slang-missing-par-{}", OS::getpid());
    fs::remove_all(root, ec);
    fs::create_directories(root, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&] { fs::remove_all(root, ec); });

    SourceManager sm;
    SourceLoader loader(sm);
    for (int i = 0; i < 4; i++) {
        auto p = root / fmt::format("ok_{}.sv", i);
        std::ofstream out(p);
        REQUIRE(out.good());
        out << fmt::format("module ok_{}; endmodule\n", i);
        loader.addFiles(p.string());
    }
    loader.addBuffer(sm.assignText("mem.sv", "module mem_mod; endmodule\n"));

    auto missingPath = root / "does_not_exist.sv";
    {
        std::ofstream out(missingPath);
        REQUIRE(out.good());
        out << "module temp_removed; endmodule\n";
    }
    loader.addFiles(missingPath.string());
    fs::remove(missingPath, ec);
    REQUIRE(!ec);

    ThreadPool pool(4);
    auto trees = loader.loadAndParseSources({}, &pool);
    CHECK(trees.size() == 5);
    CHECK(loader.getErrors().size() == 1);
}
#endif
