// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "Test.h"

#include "slang/syntax/CSTSerializer.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/Json.h"
#include "slang/text/SourceManager.h"

TEST_CASE("CSTSerializer scopes source managers to each serialization") {
    SourceManager firstSourceManager;
    SourceManager secondSourceManager;

    // Make foreign buffer ids valid but non-expanded in the first manager so this test
    // catches misclassification instead of relying on a bounds assertion.
    for (int i = 0; i < 64; i++)
        firstSourceManager.assignText("");

    auto secondText = R"(
`define DECL logic value;
module second;
    `DECL
endmodule
)";
    auto firstTree = SyntaxTree::fromText("module first; endmodule", firstSourceManager);
    auto secondTree = SyntaxTree::fromText(secondText, secondSourceManager);

    JsonWriter writer;
    CSTSerializer serializer(writer);
    writer.startArray();
    serializer.serialize(*firstTree);
    serializer.serialize(*secondTree);
    writer.endArray();

    CHECK(contains(writer.view(), "\"fromExpansion\":true"));
}

TEST_CASE("CSTSerializer accepts a source manager for a syntax node") {
    SourceManager sourceManager;
    auto text = R"(
`define DECL logic value;
module m;
    `DECL
endmodule
)";
    auto tree = SyntaxTree::fromText(text, sourceManager);

    JsonWriter writer;
    CSTSerializer serializer(writer);
    serializer.serialize(tree->root(), &sourceManager);

    CHECK(contains(writer.view(), "\"fromExpansion\":true"));
}

TEST_CASE("CSTSerializer includes source info when enabled") {
    SourceManager sourceManager;
    auto text = "module m;\n    int x = 1;\nendmodule\n";
    auto tree = SyntaxTree::fromText(text, sourceManager, "test.sv");

    {
        JsonWriter writer;
        CSTSerializer serializer(writer, CSTJsonMode::SimpleTokens);
        serializer.serialize(*tree);
        CHECK_FALSE(contains(writer.view(), "source_file_start"));
        CHECK_FALSE(contains(writer.view(), "source_line_start"));
    }

    {
        JsonWriter writer;
        writer.setPrettyPrint(true);
        CSTSerializer serializer(writer, CSTJsonMode::SimpleTokens);
        serializer.setIncludeSourceInfo(true);
        serializer.serialize(*tree);

        auto json = std::string(writer.view());
        CHECK(contains(json, R"(
    "kind": "ModuleDeclaration",
    "source_file_start": "test.sv",
    "source_file_end": "test.sv",
    "source_line_start": 1,
    "source_line_end": 3,
    "source_column_start": 1,
    "source_column_end": 10,)"));
        CHECK(contains(json, R"(
        "kind": "DataDeclaration",
        "source_file_start": "test.sv",
        "source_file_end": "test.sv",
        "source_line_start": 2,
        "source_line_end": 2,
        "source_column_start": 5,
        "source_column_end": 15,)"));
    }

    // Without a SourceManager, source info is omitted.
    {
        JsonWriter writer;
        CSTSerializer serializer(writer, CSTJsonMode::Full);
        serializer.setIncludeSourceInfo(true);
        serializer.serialize(tree->root());
        CHECK_FALSE(contains(writer.view(), "source_file_start"));
    }
}

TEST_CASE("CSTSerializer source info tracks included files") {
    SourceManager sourceManager;
    sourceManager.setDisableProximatePaths(true);
    sourceManager.assignText("header.svh", "class hdr_cls;\nendclass\n");

    auto mainText = "`include \"header.svh\"\nmodule top;\nendmodule\n";
    auto tree = SyntaxTree::fromText(mainText, sourceManager, "main.sv");

    JsonWriter writer;
    writer.setPrettyPrint(true);
    CSTSerializer serializer(writer, CSTJsonMode::SimpleTokens);
    serializer.setIncludeSourceInfo(true);
    serializer.serialize(*tree);

    auto json = std::string(writer.view());
    CHECK(contains(json, R"(
        "kind": "ClassDeclaration",
        "source_file_start": "header.svh",
        "source_file_end": "header.svh",
        "source_line_start": 1,
        "source_line_end": 2,
        "source_column_start": 1,
        "source_column_end": 9,)"));
    CHECK(contains(json, R"(
        "kind": "ModuleDeclaration",
        "source_file_start": "main.sv",
        "source_file_end": "main.sv",
        "source_line_start": 2,
        "source_line_end": 3,
        "source_column_start": 1,
        "source_column_end": 10,)"));
}

TEST_CASE("CSTSerializer source info includes macro original locations") {
    SourceManager sourceManager;
    auto text = "`define DECL int val;\nmodule m;\n    `DECL\nendmodule\n";
    auto tree = SyntaxTree::fromText(text, sourceManager, "macro.sv");

    JsonWriter writer;
    writer.setPrettyPrint(true);
    CSTSerializer serializer(writer, CSTJsonMode::SimpleTokens);
    serializer.setIncludeSourceInfo(true);
    serializer.serialize(*tree);

    auto json = std::string(writer.view());
    CHECK(contains(json, R"(
        "kind": "DataDeclaration",
        "source_file_start": "macro.sv",
        "source_file_end": "macro.sv",
        "source_line_start": 3,
        "source_line_end": 3,
        "source_column_start": 5,
        "source_column_end": 10,
        "source_original_file_start": "macro.sv",
        "source_original_file_end": "macro.sv",
        "source_original_line_start": 1,
        "source_original_line_end": 1,
        "source_original_column_start": 14,
        "source_original_column_end": 22,)"));
}

TEST_CASE("CSTSerializer source info handles synthetic and builtin macros") {
    SourceManager sourceManager;
    sourceManager.setDisableProximatePaths(true);

    // Path longer than the buffer exercises original-location offset clamping.
    auto longName = "very/long/directory/path/exceeding/buffer/length/test.sv";
    auto shortTree = SyntaxTree::fromText("module m; string f = `__FILE__; endmodule",
                                          sourceManager, longName);
    {
        JsonWriter writer;
        CSTSerializer serializer(writer, CSTJsonMode::Full);
        serializer.setIncludeSourceInfo(true);
        serializer.serialize(*shortTree);
        CHECK(contains(writer.view(), longName));
    }

    auto text = R"(`define STR(x) `"x`"
`define CAT(a, b) a``b
module m;
    int `CAT(long_prefix_, long_suffix_name) = `__slang__;
    string s = `STR(abcdefghijklmnopqrstuvwxyz0123456789);
    logic broken
endmodule
)";
    auto tree = SyntaxTree::fromText(text, sourceManager, "macros.sv");
    {
        JsonWriter writer;
        CSTSerializer serializer(writer, CSTJsonMode::Full);
        serializer.setIncludeSourceInfo(true);
        serializer.serialize(*tree);

        auto json = std::string(writer.view());
        CHECK_FALSE(contains(json, "\"source_original_file_start\":\"\""));
        CHECK_FALSE(contains(json, "\"source_original_line_start\":0"));
    }
}
