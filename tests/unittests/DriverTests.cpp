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
        auto name = driver.sourceManager.getFilePath(buffer.id);
        if (auto idx = name.find_last_of("/\\"); idx != name.npos)
            name = name.substr(idx + 1);

        fileNames.push_back(name);
    }

    CHECK(fileNames.size() == 4);
    CHECK(std::ranges::is_sorted(fileNames));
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
        auto name = sm.getBufferName(buf);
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

        auto name = sm.getBufferName(buf);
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
        auto name = sm.getBufferName(buf);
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

TEST_CASE("Driver -F resolves relative include, suppress, and waiver paths") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseTemp = fs::temp_directory_path(ec) /
                        ("slang_driver_F_rel_test-" + std::to_string(OS::getpid()));
    fs::remove_all(baseTemp, ec);
    fs::path cmdDir = baseTemp / "cfg";
    fs::path workDir = baseTemp / "work";
    fs::create_directories(cmdDir / "inc", ec);
    REQUIRE(!ec);
    fs::create_directories(cmdDir / "sys", ec);
    REQUIRE(!ec);
    fs::create_directories(cmdDir / "other", ec);
    REQUIRE(!ec);
    fs::create_directories(workDir, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&]() {
        std::error_code cleanupEc;
        fs::remove_all(baseTemp, cleanupEc);
    });

    {
        std::ofstream(cmdDir / "inc" / "user_inc.svh") << "`define USER_VAL 2'd1\n";
        std::ofstream(cmdDir / "sys" / "sys_inc.svh") << "`define SYS_VAL 2'd2\n";
        std::ofstream(cmdDir / "macro_hdr.svh")
            << "`define BAD_WIDTH_MACRO logic [3:0] msrc; logic [1:0] mdst = "
               "msrc;\n";
        std::ofstream(cmdDir / "supp.sv")
            << "module m_supp; logic [3:0] src; logic [1:0] dst = src; endmodule\n";
        std::ofstream(cmdDir / "other" / "global_supp.sv")
            << "module m_gsupp; logic [3:0] src; logic [1:0] dst = src; "
               "endmodule\n";
        std::ofstream(cmdDir / "waived.sv") << "module m_waived; logic [3:0] src; "
                                               "logic [1:0] dst = src; endmodule\n";
        std::ofstream(cmdDir / "waivers.toml") << "[[waivers]]\n"
                                               << "file = \"**/waived.sv\"\n"
                                               << "diagnostic = \"width-trunc\"\n";
        std::ofstream(cmdDir / "top.sv") << "`include \"user_inc.svh\"\n"
                                         << "`include <sys_inc.svh>\n"
                                         << "`include \"macro_hdr.svh\"\n"
                                         << "module top;\n"
                                         << "  logic [1:0] u = `USER_VAL;\n"
                                         << "  logic [1:0] s = `SYS_VAL;\n"
                                         << "  `BAD_WIDTH_MACRO\n"
                                         << "endmodule\n";
        std::ofstream(cmdDir / "files.f") << "-Wwidth-trunc\n"
                                          << "-I inc\n"
                                          << "--isystem sys\n"
                                          << "--suppress-warnings supp.sv,...global_supp.sv\n"
                                          << "--suppress-macro-warnings macro_hdr.svh\n"
                                          << "--waiver-file waivers.toml\n"
                                          << "--diag-json diag.json\n"
                                          << "--Mall all.d\n"
                                          << "--Minclude inc.d\n"
                                          << "--Mmodule mod.d\n"
                                          << "supp.sv\n"
                                          << "other/global_supp.sv\n"
                                          << "waived.sv\n"
                                          << "top.sv\n";
    }

    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    fs::current_path(workDir, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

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
    REQUIRE(driver.processOptions());
    REQUIRE(driver.parseAllSources());

    auto compilation = driver.createCompilation();
    driver.reportCompilation(*compilation, false);
    CHECK(driver.reportDiagnostics(false));
    CHECK(driver.diagEngine.getNumErrors() == 0);
    CHECK(driver.diagEngine.getNumWarnings() == 0);
    REQUIRE(driver.diagEngine.getWaiverManager() != nullptr);
    CHECK(driver.diagEngine.getWaiverManager()->getAppliedCount() == 1);

    driver.writeDepFiles(depOptions);
    fs::path canonCmdDir = fs::weakly_canonical(cmdDir, ec);
    REQUIRE(!ec);
    CHECK(driver.options.diagJson == getU8Str(canonCmdDir / "diag.json"));
    CHECK(depOptions.allDepfile == getU8Str(canonCmdDir / "all.d"));
    CHECK(depOptions.includeDepfile == getU8Str(canonCmdDir / "inc.d"));
    CHECK(depOptions.moduleDepfile == getU8Str(canonCmdDir / "mod.d"));
    CHECK(fs::exists(canonCmdDir / "diag.json"));
    CHECK(fs::exists(canonCmdDir / "all.d"));
    CHECK(fs::exists(canonCmdDir / "inc.d"));
    CHECK(fs::exists(canonCmdDir / "mod.d"));
    CHECK(!fs::exists(workDir / "diag.json"));
    CHECK(!fs::exists(workDir / "all.d"));
    CHECK(!fs::exists(workDir / "inc.d"));
    CHECK(!fs::exists(workDir / "mod.d"));
}

TEST_CASE("Driver -C resolves relative unit sources, includes, and reports glob "
          "errors") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseTemp = fs::temp_directory_path(ec) /
                        ("slang_driver_C_rel_test-" + std::to_string(OS::getpid()));
    fs::remove_all(baseTemp, ec);
    fs::path unitDir = baseTemp / "unit_cfg";
    fs::path workDir = baseTemp / "work";
    fs::create_directories(unitDir / "uinc", ec);
    REQUIRE(!ec);
    fs::create_directories(workDir, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&]() {
        std::error_code cleanupEc;
        fs::remove_all(baseTemp, cleanupEc);
    });

    {
        std::ofstream(unitDir / "uinc" / "unit_hdr.svh") << "`define UNIT_HDR_CONST 42\n";
        std::ofstream(unitDir / "u_mod.sv") << "`include \"unit_hdr.svh\"\n"
                                            << "module u_mod;\n"
                                            << "  localparam int V = `UNIT_HDR_CONST;\n"
                                            << "endmodule\n";
        std::ofstream(unitDir / "unit.f") << "-I uinc\n"
                                          << "u_mod.sv\n";
        std::ofstream(unitDir / "bad_unit.f") << "-I missing_uinc\n"
                                              << "u_mod.sv\n";
    }

    fs::path origCwd = fs::current_path(ec);
    REQUIRE(!ec);
    fs::current_path(workDir, ec);
    REQUIRE(!ec);
    ScopeGuard restoreCwd([&]() {
        std::error_code restoreEc;
        fs::current_path(origCwd, restoreEc);
    });

    // 1. Valid -C unit resolves relative unit source and -I from another CWD.
    {
        Driver driver;
        driver.addStandardArgs();
        std::string unitFileStr = getU8Str(unitDir / "unit.f");
        const char* argv[] = {"testfoo", "-C", unitFileStr.c_str()};
        REQUIRE(driver.parseCommandLine(3, argv));
        CHECK(driver.sourceLoader.getErrors().empty());
        REQUIRE(driver.processOptions());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, false);
        CHECK(driver.reportDiagnostics(false));
        CHECK(driver.diagEngine.getNumErrors() == 0);
    }

    // 2. Missing -I inside -C unit records an error in SourceLoader.
    {
        Driver driver;
        driver.addStandardArgs();
        std::string badUnitStr = getU8Str(unitDir / "bad_unit.f");
        const char* argv[] = {"testfoo", "-C", badUnitStr.c_str()};
        REQUIRE(driver.parseCommandLine(3, argv));
        auto errors = driver.sourceLoader.getErrors();
        REQUIRE(errors.size() == 1);
        CHECK(errors[0].find("missing_uinc") != std::string::npos);
        CHECK(!driver.processOptions());
        CHECK(driver.diagEngine.getNumErrors() == 1);
    }
}

TEST_CASE("Driver - filesVolatile and evictSourcePages options") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path tempDir = fs::temp_directory_path(ec) /
                       ("slang_driver_volatile_test-" + std::to_string(OS::getpid()));
    fs::remove_all(tempDir, ec);
    fs::create_directories(tempDir, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&]() {
        std::error_code cleanupEc;
        fs::remove_all(tempDir, cleanupEc);
    });

    auto srcPath = tempDir / "top.sv";
    {
        std::ofstream out(srcPath);
        REQUIRE(out.is_open());
        out << "module top; endmodule\n";
    }
    std::string srcStr = srcPath.string();

    // 1. Pre-parseCommandLine setFilesVolatile(true) is preserved when
    // options.filesVolatile is unset.
    {
        Driver driver;
        driver.addStandardArgs();
        driver.sourceManager.setFilesVolatile(true);
        const char* argv[] = {"testfoo", srcStr.c_str()};
        REQUIRE(driver.parseCommandLine(2, argv));
        REQUIRE(driver.processOptions());
        CHECK(driver.sourceManager.getFilesVolatile());

        // Explicit option overrides prior SourceManager setting.
        driver.options.filesVolatile = false;
        REQUIRE(driver.processOptions());
        CHECK(!driver.sourceManager.getFilesVolatile());
    }

    // 2. options.filesVolatile = true and evictSourcePages = false flow cleanly.
    {
        Driver driver;
        driver.addStandardArgs();
        const char* argv[] = {"testfoo", srcStr.c_str()};
        REQUIRE(driver.parseCommandLine(2, argv));
        driver.options.filesVolatile = true;
        driver.options.evictSourcePages = false;
        REQUIRE(driver.processOptions());
        CHECK(driver.sourceManager.getFilesVolatile());
        REQUIRE(driver.parseAllSources());

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, /* quiet */ true);
        CHECK(driver.reportDiagnostics(/* quiet */ true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
    }

    // 3. evictSourcePages = false alone with filesVolatile = false preserves
    // memory-mapped buffers cleanly across reportCompilation().
    {
        auto largePath = tempDir / "large_evict_opt.sv";
        {
            std::ofstream out(largePath, std::ios::binary | std::ios::trunc);
            REQUIRE(out.is_open());
            const std::string pad(65536 + 123, ' ');
            out << "module large_top; endmodule\n// " << pad << "\n";
        }
        std::string largeStr = getU8Str(largePath);

        Driver driver;
        driver.addStandardArgs();
        const char* argv[] = {"testfoo", largeStr.c_str()};
        REQUIRE(driver.parseCommandLine(2, argv));
        driver.options.evictSourcePages = false;
        REQUIRE(driver.processOptions());
        CHECK(!driver.sourceManager.getFilesVolatile());
        REQUIRE(driver.parseAllSources());

#if !defined(_WIN32) && !defined(__wasi__)
        auto largeEntry = driver.sourceManager.getFileManager().lookupCachedFile("", largeStr);
        REQUIRE(largeEntry.has_value());
        REQUIRE(largeEntry->getFileEntry() != nullptr);
        ContentCache* cache = largeEntry->getFileEntry()->getContentCache();
        REQUIRE(cache != nullptr);
        REQUIRE(cache->buffer != nullptr);
        CHECK(cache->buffer->isMemoryMapped());
#endif

        auto compilation = driver.createCompilation();
        driver.reportCompilation(*compilation, /* quiet */ true);
        CHECK(driver.reportDiagnostics(/* quiet */ true));
        CHECK(driver.diagEngine.getNumErrors() == 0);
    }
}

TEST_CASE("Driver --map-keyword-version matches dot-segments and symlinks") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseTemp = fs::temp_directory_path(ec) /
                        ("slang_driver_kw_test-" + std::to_string(OS::getpid()));
    fs::remove_all(baseTemp, ec);
    fs::path legacyDir = baseTemp / "legacy";
    fs::path subDir = baseTemp / "sub";
    fs::create_directories(legacyDir, ec);
    REQUIRE(!ec);
    fs::create_directories(subDir, ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&]() {
        std::error_code cleanupEc;
        fs::remove_all(baseTemp, cleanupEc);
    });

    // In 1364-2001 `logic` is an identifier, whereas in 1800-2017 it is a
    // keyword.
    fs::path legacyFile = legacyDir / "old.vh";
    {
        std::ofstream out(legacyFile);
        REQUIRE(out.is_open());
        out << "wire logic = 1'b0;\n";
    }

    fs::path linkFile = subDir / "linked_old.vh";
    fs::create_symlink(legacyFile, linkFile, ec);
    const bool hasSymlink = !ec;

    fs::path topFile = subDir / "top.sv";
    {
        std::ofstream out(topFile);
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

TEST_CASE("Driver depfiles deduplicate physical headers across path aliases") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseTemp = fs::temp_directory_path(ec) /
                        ("slang_driver_dep_dedup_test-" + std::to_string(OS::getpid()));
    fs::remove_all(baseTemp, ec);
    fs::path incDir = baseTemp / "inc";
    fs::create_directories(incDir / "sub", ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&]() {
        std::error_code cleanupEc;
        fs::remove_all(baseTemp, cleanupEc);
    });

    fs::path hdrFile = incDir / "common.svh";
    {
        std::ofstream out(hdrFile);
        REQUIRE(out.is_open());
        out << "// common header\n";
    }
    fs::path symFile = incDir / "sym_common.svh";
    fs::create_symlink(hdrFile, symFile, ec);
    const bool hasSymlink = !ec;

    fs::path topFile = baseTemp / "top.sv";
    {
        std::ofstream out(topFile);
        REQUIRE(out.is_open());
        out << "`include \"inc/common.svh\"\n";
        out << "`include \"inc/sub/../common.svh\"\n";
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

    auto incLines = readLines(incDep);
    auto allLines = readLines(allDep);
    CHECK(incLines.size() == 1);
    CHECK(allLines.size() == 2);
}

#if !defined(_WIN32) && !defined(__wasi__)
TEST_CASE("Driver pre-parseCommandLine filesVolatile avoids mmap on command files") {
    auto guard = OS::captureOutput();

    std::error_code ec;
    fs::path baseTemp = fs::temp_directory_path(ec) /
                        ("slang_driver_vol_cmd_test-" + std::to_string(OS::getpid()));
    fs::remove_all(baseTemp, ec);
    fs::create_directories(baseTemp / "sub", ec);
    REQUIRE(!ec);
    ScopeGuard cleanup([&]() {
        std::error_code cleanupEc;
        fs::remove_all(baseTemp, cleanupEc);
    });

    auto srcPath = baseTemp / "top.sv";
    {
        std::ofstream out(srcPath);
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
    driver.options.filesVolatile = true;
    const char* argv[] = {"testfoo", "-F", cmdStr.c_str(), "--libmap", libmapStr.c_str()};
    REQUIRE(driver.parseCommandLine(5, argv));
    CHECK(driver.sourceManager.getFilesVolatile());

    for (const auto& filePath : {cmdPath, nestedCmdPath, libmapPath}) {
        auto entry = driver.sourceManager.getFileManager().lookupCachedFile("", getU8Str(filePath));
        REQUIRE(entry.has_value());
        REQUIRE(entry->getFileEntry() != nullptr);
        ContentCache* cache = entry->getFileEntry()->getContentCache();
        REQUIRE(cache != nullptr);
        REQUIRE(cache->buffer != nullptr);
        CHECK(!cache->buffer->isMemoryMapped());
    }
}
#endif
