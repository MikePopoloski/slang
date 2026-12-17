// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("RoseFellOnMultiBitExpression: vector in a named property") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    property p; @(posedge clk) $rose(vec) |-> b; endproperty
    a: assert property (p) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: vector in an inline assert") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(vec) |-> b) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: $fell on a vector") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $fell(vec) |-> b) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: part select wider than one bit") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(vec[3:0]) |-> b) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: integer counter") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    int cnt;
    a: assert property (@(posedge clk) $rose(cnt) |-> b) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: cover property") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    c: cover property (@(posedge clk) $rose(vec));
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: operand of a sequence") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    sequence s; $rose(vec) ##1 b; endsequence
    a: assert property (@(posedge clk) s) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: expression result wider than one bit") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(vec & mask) |-> b) else $error("x");
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: single-bit signal") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(b) |-> b) else $error("x");
endmodule
)");
    CHECK(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: bit select") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(vec[2]) |-> b) else $error("x");
endmodule
)");
    CHECK(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: reduction of a vector") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(|vec) |-> b) else $error("x");
endmodule
)");
    CHECK(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: edge mask pattern") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) |(~$past(vec) & vec) |-> b) else $error("x");
endmodule
)");
    CHECK(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: stable and changed on a vector") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $stable(vec) |-> !$changed(vec)) else $error("x");
endmodule
)");
    CHECK(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: no sampled value function") {
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) vec == 4'h3 |-> b) else $error("x");
endmodule
)");
    CHECK(result);
}

TEST_CASE("RoseFellOnMultiBitExpression: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("RoseFellOnMultiBitExpression", R"(
module top(input logic clk, input logic [3:0] vec, input logic [3:0] mask, input logic b);
    a: assert property (@(posedge clk) $rose(vec) |-> b) else $error("x");
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:3:46: warning: [ASSERTION-44] $rose looks only at bit 0 of this 4-bit "
                    "expression; select the bit you mean, or build an edge mask such as "
                    "~$past(x) & x\n"
                    "    a: assert property (@(posedge clk) $rose(vec) |-> b) else $error(\"x\");\n"
                    "                                             ^~~\n");
}
