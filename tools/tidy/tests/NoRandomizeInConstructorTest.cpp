// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("NoRandomizeInConstructor: this.randomize in new") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function new();
        if (!this.randomize())
            $error("failed");
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomizeInConstructor: implicit randomize in new") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function new();
        if (!randomize())
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomizeInConstructor: randomize with inline constraint in new") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function new();
        if (!randomize() with { len > 0; })
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomizeInConstructor: randomize in a derived constructor") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class base_c;
endclass
class pkt_c extends base_c;
    rand int len;

    function new();
        super.new();
        if (!randomize())
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomizeInConstructor: randomize in a regular method") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function void build();
        if (!randomize())
            $error("randomize failed");
    endfunction

    function new();
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: variable argument") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class child_c;
    rand int v;
endclass
class pkt_c;
    rand int len;
    rand child_c child;

    function new();
        if (!randomize(len))
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: handle argument") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class child_c;
    rand int v;
endclass
class pkt_c;
    rand int len;
    rand child_c child;

    function new();
        if (!randomize(child))
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: this.randomize with argument") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class child_c;
    rand int v;
endclass
class pkt_c;
    rand int len;
    rand child_c child;

    function new();
        if (!this.randomize(len))
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: super.randomize in new") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class base_c;
    rand int len;
endclass
class pkt_c extends base_c;
    function new();
        if (!super.randomize())
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoRandomizeInConstructor: randomize on another object in new") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class other_c;
    rand int v;
endclass
class pkt_c;
    rand int len;

    function new();
        // A call on another, fully built object is not what this check targets.
        other_c o = new();
        if (!o.randomize())
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: std::randomize in new") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function new();
        int v;
        if (!std::randomize(v))
            $error("randomize failed");
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: constructor without randomize") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function new();
        len = 1;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: caller randomizes after construction") {
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        if (!p.randomize())
            $error("randomize failed");
    end
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoRandomizeInConstructor: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("NoRandomizeInConstructor", R"(
class pkt_c;
    rand int len;

    function new();
        if (!this.randomize())
            $error("randomize failed");
    endfunction
endclass
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:6:14: warning: [CONSTRAINT-48] randomize() called on this inside a "
                    "constructor; an extended class initializes its properties after super.new() "
                    "returns, overwriting the random values; randomize after construction\n"
                    "        if (!this.randomize())\n"
                    "             ^~~~~~~~~~~~~~\n");
}
