// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("NoFourStateDpiReturn: 4-state vector return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function logic [7:0] c_get();
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: scalar logic return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function logic c_get();
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: scalar reg return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function reg c_get();
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: integer return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function integer c_get();
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: implicit return type") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function c_get(input int a);
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: typedef return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    typedef logic t_l;
    import "DPI-C" function t_l c_get();
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: context import with 4-state return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" context function logic c_get();
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: 2-state returns") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function int c_a();
    import "DPI-C" function bit c_b();
    import "DPI-C" function byte c_c();
    import "DPI-C" function longint c_d();
    import "DPI-C" function real c_e();
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: void return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function void c_put(input int a);
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: string and chandle returns") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function string c_s();
    import "DPI-C" function chandle c_h();
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: 4-state arguments are not checked") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function int c_put(input logic [7:0] a);
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: DPI task") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" task c_wait(input int a);
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: 4-state return of a non-DPI function") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    function logic f(); return 1'b0; endfunction
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: exported function with 4-state return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    function logic sv_get();
        return 1'b0;
    endfunction
    export "DPI-C" function sv_get;
endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("NoFourStateDpiReturn: exported function with 2-state return") {
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    function int sv_get();
        return 0;
    endfunction
    export "DPI-C" function sv_get;
endmodule
)");
    CHECK(result);
}

TEST_CASE("NoFourStateDpiReturn: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("NoFourStateDpiReturn", R"(
module top;
    import "DPI-C" function logic c_get();
endmodule
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:3:35: warning: [DPI-43] DPI function 'c_get' returns a 4-state type; "
                    "return only 2-state types across the DPI boundary\n"
                    "    import \"DPI-C\" function logic c_get();\n"
                    "                                  ^\n");
}
