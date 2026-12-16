// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("NoRandomSystemFunctionInConstraint: $urandom_range in constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;

    constraint c_len { len == $urandom_range(1, 16); }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: $random in constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;

    constraint c_len { len == $random % 16; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: $urandom in constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;

    constraint c_len { len == $urandom() % 16; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: $dist_uniform in constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;
    int seed;

    constraint c_len { len == $dist_uniform(seed, 1, 16); }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: call nested in a larger expression") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;

    constraint c_len { len inside {[0 : $urandom_range(8)]}; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: rand variable with range constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;

    constraint c_len { len inside {[1:16]}; }
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: random call in a function body") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;
    function int pick();
        return $urandom_range(1, 16);
    endfunction

    constraint c_len { len > 0; }
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: random call in post_randomize") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;
    function void post_randomize();
        len = $urandom_range(1, 16);
    endfunction

    constraint c_len { len > 0; }
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: other system function in constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;

    constraint c_len { len == $clog2(256); }
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: user function in constraint") {
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;
    function int get();
        return 4;
    endfunction

    constraint c_len { len == get(); }
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomSystemFunctionInConstraint: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("NoRandomSystemFunctionInConstraint", R"(
class pkt_c;
    rand int len;
    constraint c_len { len == $urandom_range(1, 16); }
endclass
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:4:31: warning: [CONSTRAINT-39] $urandom_range in a constraint is "
                    "called once before solving and does not take part in the solve; use a rand "
                    "variable with a range constraint instead\n"
                    "    constraint c_len { len == $urandom_range(1, 16); }\n"
                    "                              ^~~~~~~~~~~~~~~~~~~~~\n");
}
