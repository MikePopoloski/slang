// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("ArraySumOverflow: narrow sum") {
    auto result = runCheckTest("ArraySumOverflow", R"(
class pkt_c;
    rand bit [7:0] arr[];

    constraint c_sum { arr.sum() < 100; }

endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("ArraySumOverflow: cast around sum is too late") {
    auto result = runCheckTest("ArraySumOverflow", R"(
class pkt_c;
    rand bit [7:0] arr[];

    constraint c_sum { int'(arr.sum()) < 100; }

endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("ArraySumOverflow: elements widened in with clause") {
    auto result = runCheckTest("ArraySumOverflow", R"(
class pkt_c;
    rand bit [7:0] arr[];

    constraint c_sum { arr.sum() with (int'(item)) > 300; }

endclass
)");
    CHECK(result);
}

TEST_CASE("ArraySumOverflow: int elements") {
    auto result = runCheckTest("ArraySumOverflow", R"(
class pkt_c;
    rand int arr[];

    constraint c_sum { arr.sum() < 100; }

endclass
)");
    CHECK(result);
}
