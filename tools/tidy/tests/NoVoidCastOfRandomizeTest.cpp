// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("NoVoidCastOfRandomize: void cast of an object randomize") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        void'(p.randomize());
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoVoidCastOfRandomize: void cast with inline constraints") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        void'(p.randomize() with { len > 0; });
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoVoidCastOfRandomize: void cast of std::randomize") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        int v;
        void'(std::randomize(v));
    end
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoVoidCastOfRandomize: void cast inside a class method") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
    function void build();
        void'(randomize());
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoVoidCastOfRandomize: void cast of this.randomize") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
    function void build();
        void'(this.randomize());
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoVoidCastOfRandomize: result checked in an if") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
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

TEST_CASE("NoVoidCastOfRandomize: result checked with assert") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        assert (p.randomize());
    end
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoVoidCastOfRandomize: result stored") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        int ok;
        ok = p.randomize();
    end
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoVoidCastOfRandomize: void cast of another function") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        void'($urandom());
    end
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoVoidCastOfRandomize: void cast of a user function") {
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

function int f();
    return 1;
endfunction

module top;
    pkt_c p = new();
    initial begin
        void'(f());
    end
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoVoidCastOfRandomize: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("NoVoidCastOfRandomize", R"(
class pkt_c;
    rand int len;
endclass

module top;
    pkt_c p = new();
    initial begin
        void'(p.randomize());
    end
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:9:9: warning: [CONSTRAINT-41] void cast of randomize() discards its "
                    "success status; check the result and report a failure\n"
                    "        void'(p.randomize());\n"
                    "        ^~~~~~~~~~~~~~~~~~~~~\n");
}
