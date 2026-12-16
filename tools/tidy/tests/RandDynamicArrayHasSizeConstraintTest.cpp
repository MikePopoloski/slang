// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("RandDynamicArrayHasSizeConstraint: rand dynamic array without size constraint") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[];
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: rand queue without size constraint") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand int q[$];
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size constrained with equality") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[];

    constraint c_size { data.size() == 8; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size constrained with inside") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[];

    constraint c_size { data.size() inside {[1:16]}; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size constrained on a queue") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand int q[$];

    constraint c_size { q.size() < 4; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size constrained through this") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[];

    constraint c_size { this.data.size() == 8; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size constrained inside an implication") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit        big;
    rand bit [7:0] data[];

    constraint c_size { big -> data.size() == 64; !big -> data.size() == 4; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size constrained in a derived class") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class base_c;
    rand bit [7:0] data[];
endclass

class derived_c extends base_c;
    constraint c_size { data.size() == 8; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size of a different array does not count") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] a[];
    rand bit [7:0] b[];

    constraint c_size { a.size() == 8; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: size read outside a constraint does not count") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[];

    function int get_size();
        return data.size();
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: non-rand dynamic array") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    bit [7:0] data[];
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: rand fixed-size array") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[4];
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: rand associative array") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[int];
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: only the unconstrained array is flagged") {
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] a[];
    rand bit [7:0] b[];

    constraint c_size { a.size() == 8; b.size() == 2; }
endclass
)");
    CHECK(result);
}

TEST_CASE("RandDynamicArrayHasSizeConstraint: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("RandDynamicArrayHasSizeConstraint", R"(
class pkt_c;
    rand bit [7:0] data[];
endclass
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:3:20: warning: [CONSTRAINT-38] rand dynamic array or queue 'data' has "
                    "no size() constraint in any constraint block\n"
                    "    rand bit [7:0] data[];\n"
                    "                   ^\n");
}
