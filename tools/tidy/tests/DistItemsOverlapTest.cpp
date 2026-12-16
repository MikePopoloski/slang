// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("DistItemsOverlap: overlapping ranges") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { [1:5] :/ 30, [2:1498] :/ 40, [1495:1500] :/ 30 }; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("DistItemsOverlap: value inside an earlier range") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { [0:10] := 1, 5 := 3 }; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("DistItemsOverlap: repeated value") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { 1 := 1, 2 := 1, 1 := 4 }; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("DistItemsOverlap: ranges touching at one value") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { [1:5] := 1, [5:9] := 1 }; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("DistItemsOverlap: reversed range written high to low") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { [10:1] := 1, 5 := 1 }; }
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("DistItemsOverlap: disjoint ranges") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { [1:5] :/ 30, [6:10] :/ 40, 11 := 1 }; }
endclass
)");
    CHECK(result);
}

TEST_CASE("DistItemsOverlap: distinct values") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { 1 := 1, 2 := 2, 3 := 3 }; }
endclass
)");
    CHECK(result);
}

TEST_CASE("DistItemsOverlap: default item") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { len dist { [1:5] := 1, default :/ 2 }; }
endclass
)");
    CHECK(result);
}

TEST_CASE("DistItemsOverlap: non-literal items are not analysed") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;
    int lo;
    int hi;
    constraint c_d { len dist { lo := 1, [lo:hi] := 1 }; }
endclass
)");
    CHECK(result);
}

TEST_CASE("DistItemsOverlap: soft dist with disjoint items") {
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;

    constraint c_d { soft len dist { [0:3] := 1, [4:7] := 1 }; }
endclass
)");
    CHECK(result);
}

TEST_CASE("DistItemsOverlap: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("DistItemsOverlap", R"(
class pkt_c;
    rand int len;
    constraint c_d { len dist { [1:5] :/ 30, [2:9] :/ 40 }; }
endclass
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(
        output ==
        "source:4:46: warning: [CONSTRAINT-40] dist item overlaps an earlier item, so the weights "
        "of the overlapping values add up and the distribution is not what it appears to be\n"
        "    constraint c_d { len dist { [1:5] :/ 30, [2:9] :/ 40 }; }\n"
        "                                             ^~~~~\n");
}
