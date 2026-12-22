// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("UnboundedDelayInConsequent: one to unbounded in assert") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> ##[1:$] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: non-overlapped implication") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |=> ##[0:$] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: plus shorthand") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> ##[+] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: star shorthand") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> ##[*] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: in the middle of a consequent") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> b ##[1:$] c);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: followed by more sequence") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> ##[1:$] b ##1 c);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: assume property") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assume property (@(posedge clk) a |-> ##[1:$] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: named property") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    property p; @(posedge clk) a |-> ##[1:$] b; endproperty
    assert property (p);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: named sequence") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    sequence s; ##[1:$] b; endsequence
    assert property (@(posedge clk) a |-> s);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: disable iff") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) disable iff (c) a |-> ##[1:$] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: accept_on") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) accept_on(c) a |-> ##[1:$] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: property or") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> (##[1:$] b) or (##1 c));
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: property if else") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> if (c) ##1 b else ##[1:$] b);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: first_match") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> first_match(##[1:$] b));
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("UnboundedDelayInConsequent: bounded range") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> ##[1:8] b);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: strong sequence") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> strong(##[1:$] b));
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: explicit weak") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> weak(##[1:$] b));
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: s_eventually") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> s_eventually b);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: unbounded in antecedent") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a ##[1:$] b |-> c);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: no implication") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a ##[1:$] b);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: cover property") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    cover property (@(posedge clk) a |-> ##[1:$] b);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: restrict property") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    restrict property (@(posedge clk) a |-> ##[1:$] b);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: under not") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) not (a |-> ##[1:$] b));
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: reject_on") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) reject_on(c) a |-> ##[1:$] b);
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: throughout") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> c throughout (##[1:$] b));
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: intersect with bounded") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> (##[1:$] b) intersect (##[1:5] 1));
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: within") {
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b, c);
    assert property (@(posedge clk) a |-> (##[1:$] b) within (##[1:5] 1));
endmodule
)");
    CHECK(result);
}

TEST_CASE("UnboundedDelayInConsequent: named property asserted twice is reported once") {
    std::string output;
    auto result = runCheckTest("UnboundedDelayInConsequent", R"(
module top(input logic clk, a, b);
    property p; @(posedge clk) a |-> ##[1:$] b; endproperty
    a1: assert property (p);
    a2: assert property (p);
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output.find("[ASSERTION") == output.rfind("[ASSERTION"));
}
