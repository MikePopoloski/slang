// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("NoFourStateDpiArgs: 4-state vector argument") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input logic [7:0] data);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: integer argument") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input integer v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: scalar logic argument") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input logic v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state output argument") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_get(output logic [3:0] v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state inout argument") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_swap(inout reg [3:0] v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state argument of a DPI task") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" task c_wait(input logic [3:0] v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state argument of a typedef") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    typedef logic [3:0] nib_t;
    import "DPI-C" function void c_put(input nib_t v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state element of an unpacked array") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input logic [3:0] v [2]);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state member of an unpacked struct") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
package p;
    typedef struct { int a; logic [3:0] b; } s_t;
endpackage

module top;
    import "DPI-C" function void c_put(input p::s_t v);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state argument of an exported function") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    function void sv_put(input logic [7:0] data);
    endfunction
    export "DPI-C" function sv_put;
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiArgs: 2-state arguments") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input int a, input bit [7:0] b, input byte c, input real d);
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiArgs: string and chandle arguments") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input string s, input chandle h);
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiArgs: 2-state array argument") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input bit [3:0] v [2]);
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiArgs: 4-state argument of a non-DPI function") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    function void sv_put(input logic [7:0] data);
    endfunction
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiArgs: exported function with 2-state arguments") {
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    function void sv_put(input int data);
    endfunction
    export "DPI-C" function sv_put;
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiArgs: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("NoFourStateDpiArgs", R"(
module top;
    import "DPI-C" function void c_put(input logic [7:0] data);
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:3:58: warning: [DPI-42] DPI argument 'data' of 'c_put' has a 4-state "
                    "type; pass only 2-state types across the DPI boundary\n"
                    "    import \"DPI-C\" function void c_put(input logic [7:0] data);\n"
                    "                                                         ^\n");
}
