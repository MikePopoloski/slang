// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("DpiCallInClockedBlock: plain always @(posedge clk)") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(posedge clk) q <= c_calc(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: always @(negedge clk)") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(negedge clk) q <= c_calc(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: always_ff") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always_ff @(posedge clk) q <= c_calc(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: always_ff with async reset") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input logic rst, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always_ff @(posedge clk or negedge rst) begin
        if (!rst) q <= 0;
        else q <= c_calc(d);
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: DPI task call") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" task c_log(input int a);
    always @(posedge clk) c_log(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: DPI void function statement") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function void c_log(input int a);
    always @(posedge clk) c_log(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: call guarded by if") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input logic valid, input int d);
    import "DPI-C" function void c_log(input int a);
    always @(posedge clk) begin
        if (valid) c_log(d);
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: two calls in one block") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function void c_log(input int a);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(posedge clk) begin
        c_log(d);
        q <= c_calc(d);
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: call nested in an expression") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(posedge clk) q <= c_calc(c_calc(d)) + 1;
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: edge in an event list with a level event") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input logic en, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(posedge clk or en) q <= c_calc(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiCallInClockedBlock: always_comb is not clocked") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always_comb q = c_calc(d);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: always @* is not clocked") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @* q = c_calc(d);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: level-sensitive always is not clocked") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic en, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(en or d) q = c_calc(d);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: initial block is not clocked") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top;
    import "DPI-C" function void c_log(input int a);
    initial c_log(1);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: system call and SV function are not DPI imports") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    function automatic int sv_calc(input int a);
        return a + 1;
    endfunction
    int q;
    always @(posedge clk) q <= sv_calc($clog2(d));
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: clocked block without any call") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(posedge clk) q <= d;
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: call through an SV wrapper is not seen") {
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    function automatic int wrap(input int a);
        return c_calc(a);
    endfunction
    int q;
    always @(posedge clk) q <= wrap(d);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiCallInClockedBlock: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("DpiCallInClockedBlock", R"(
module top(input logic clk, input int d);
    import "DPI-C" function int c_calc(input int a);
    int q;
    always @(posedge clk) q <= c_calc(d);
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:5:32: warning: [DPI-45] DPI import 'c_calc' is called on every clock "
                    "edge; cross the DPI boundary once per transaction instead\n"
                    "    always @(posedge clk) q <= c_calc(d);\n"
                    "                               ^\n");
}
