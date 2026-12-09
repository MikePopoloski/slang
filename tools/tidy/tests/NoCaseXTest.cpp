// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("NoCaseX: Use of casex") {
    auto result = runCheckTest("NoCaseX", R"(
module top;
    bit a, b;

    always_comb begin
        casex (a)
            1'b1: b = 1'b1;
            default: b = 1'bx;
        endcase
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoCaseX: Use of casex in pattern case statement") {
    auto result = runCheckTest("NoCaseX", R"(
module top;
    bit a, b;

    always_comb begin
        casex (a) matches
            1'b?: b = 1'b1;
            default: b = 1'bx;
        endcase
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoCaseX: Nested casex inside case") {
    auto result = runCheckTest("NoCaseX", R"(
module top;
    bit a, b, c;

    always_comb begin
        case (a)
            1'b1: casex (b)
                1'b1: c = 1'b1;
                default: c = 1'bx;
            endcase
            default: c = 1'b0;
        endcase
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoCaseX: Use of case and casez") {
    auto result = runCheckTest("NoCaseX", R"(
module top;
    bit a, b;

    always_comb begin
        casez (a)
            1'b1: b = 1'b1;
            default: b = 1'bx;
        endcase

        case (a)
            1'b1: b = 1'b1;
            default: b = 1'bx;
        endcase
    end
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoCaseX: Skip macro expansion and `line override via skip-file") {
    auto runWithSM = [](SourceManager& sm, std::vector<SourceBuffer> buffers, TidyConfig& cfg) {
        auto tree = SyntaxTree::fromBuffers(buffers, sm);
        Compilation compilation;
        compilation.addSyntaxTree(tree);
        compilation.getAllDiagnostics();
        auto& root = compilation.getRoot();
        compilation.freeze();

        analysis::AnalysisManager analysisManager;
        analysisManager.analyze(compilation);

        Registry::setConfig(cfg);
        Registry::setSourceManager(&sm);
        auto check = Registry::create("NoCaseX");
        return check->check(root, analysisManager);
    };

    // 1. Macro expansion inside a skipped file
    {
        SourceManager sm;
        sm.assignText("defs.svh",
                      "`define CASEX_STMT casex (a) 1'b1: b = 1'b1; default: b = 1'bx; endcase\n");
        auto mainBuf = sm.assignText("skipped_macro.sv", R"(
`include "defs.svh"
module m1(input bit a, output bit b);
    always_comb begin
        `CASEX_STMT
    end
endmodule
)");
        TidyConfig cfg;
        cfg.addSkipFile("skipped_macro.sv");
        CHECK(runWithSM(sm, {mainBuf}, cfg));
    }

    // 2. Same buffer with `line directive overriding filename to skipped file
    {
        SourceManager sm;
        auto buf = sm.assignText("active.sv", R"(
module m2(input bit a, output bit b);
    always_comb begin
`line 1 "generated_skip.sv" 0
        casex (a)
            1'b1: b = 1'b1;
            default: b = 1'bx;
        endcase
    end
endmodule
)");
        TidyConfig cfg;
        cfg.addSkipFile("generated_skip.sv");
        CHECK(runWithSM(sm, {buf}, cfg));
    }

    // 3. Diagnostic before `line override in active.sv is still reported
    {
        SourceManager sm;
        auto buf = sm.assignText("active_mixed.sv", R"(
module m3(input bit a, output bit b);
    always_comb begin
        casex (a)
            1'b1: b = 1'b1;
            default: b = 1'bx;
        endcase
`line 1 "generated_skip.sv" 0
        casex (a)
            1'b0: b = 1'b0;
            default: b = 1'bx;
        endcase
    end
endmodule
)");
        TidyConfig cfg;
        cfg.addSkipFile("generated_skip.sv");
        CHECK_FALSE(runWithSM(sm, {buf}, cfg));
    }
}
