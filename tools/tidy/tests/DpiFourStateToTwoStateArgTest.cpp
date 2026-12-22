// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("DpiFourStateToTwoStateArg: logic vector into int") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input int a);
    logic [31:0] v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: logic vector into bit vector") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    logic [7:0] v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: scalar logic into bit") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit a);
    logic v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: reg into bit vector") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    reg [7:0] v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: wire into bit vector") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    wire [7:0] v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: integer into int") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input int a);
    integer v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 4-state expression") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    logic [7:0] v;
    initial c(v + 8'd1);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: constant with X bits") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);

    initial c(8'bx0x0x0x0);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: constant with Z bits") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [3:0] a);

    initial c(4'bzzzz);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: unbased unsized X") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);

    initial c('x);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 4-state packed struct") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    struct packed { logic [3:0] hi; logic [3:0] lo; } v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 4-state enum") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [1:0] a);
    enum logic [1:0] { A, B } v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 4-state member select") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [3:0] a);
    struct packed { logic [3:0] hi; logic [3:0] lo; } v;
    initial c(v.hi);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 2-state actual") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input int a);
    int v;
    initial c(v);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 2-state vector actual") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    bit [7:0] v;
    initial c(v);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 4-state formal") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input logic [7:0] a);
    logic [7:0] v;
    initial c(v);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 2-state actual into 4-state formal") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input logic [7:0] a);
    bit [7:0] v;
    initial c(v);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: sized constant with no X or Z") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);

    initial c(8'hFF);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: unbased unsized 1") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);

    initial c('1);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: decimal literal") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input int a);

    initial c(5);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 4-state localparam with known value") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    localparam logic [7:0] P = 8'h12;
    initial c(P);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: 2-state expression") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [7:0] a);
    bit [7:0] v;
    initial c(v + 8'd1);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: Z digits that fit the literal width") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [15:0] a);
    initial c(16'hZZZ0);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: single Z hex digit") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [3:0] a);
    initial c(4'hZ);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: literal truncated so no Z is left") {
    // 4'hZZZ0 has 16 bits of digits; slang keeps the low 4, which are 0.
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input bit [3:0] a);
    initial c(4'hZZZ0);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: DPI task call") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" task c(input bit [7:0] a);
    logic [7:0] v;
    initial c(v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: output argument is not checked") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(output int a);
    logic [31:0] v;
    initial c(v);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: only the 4-state argument is reported") {
    std::string output;
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c(input int a, input bit [7:0] b, input int d);
    int x;
    logic [7:0] v;
    initial c(x, v, x);
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output.find("argument 2 of DPI import 'c'") != std::string::npos);
    CHECK(output.find("argument 1") == std::string::npos);
    CHECK(output.find("argument 3") == std::string::npos);
}

TEST_CASE("DpiFourStateToTwoStateArg: ordinary SV function is not a DPI import") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    function void f(input int a); endfunction
    logic [31:0] v;
    initial f(v);
endmodule
)");
    CHECK(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: call inside a clocked block") {
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top(input logic clk, input logic [7:0] d);
    import "DPI-C" function void c(input bit [7:0] a);
    always_ff @(posedge clk) c(d);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("DpiFourStateToTwoStateArg: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("DpiFourStateToTwoStateArg", R"(
module top;
    import "DPI-C" function void c_put(input bit [7:0] a);
    logic [7:0] v;
    initial c_put(v);
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:5:19: warning: [DPI-47] argument 1 of DPI import 'c_put' is 4-state "
                    "but the formal is 2-state; X and Z bits are silently converted to 0 before "
                    "the call\n"
                    "    initial c_put(v);\n"
                    "                  ^\n");
}
