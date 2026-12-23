// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("CovergroupNeverSampled: embedded and never sampled") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction

endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: property of a named covergroup") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
covergroup cg_t with function sample(int v); coverpoint v; endgroup
class c; cg_t m_cg; function new(); m_cg = new(); endfunction endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: with function sample never called") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg with function sample(int v); coverpoint v; endgroup
    function new();
        cg = new();
    endfunction

endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: only get_coverage is called") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction
    function real f(); return cg.get_coverage(); endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: only an option is set") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new(); cg.option.weight = 2;
    endfunction

endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: only compared with null") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction
    function bit f(); return cg != null; endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: parameterized class never sampled") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class p_c #(int W = 4); bit [W-1:0] k; covergroup cg; coverpoint k; endgroup function new(); cg = new(); endfunction endclass
module top; p_c #(2) a = new(); p_c #(3) b = new(); endmodule
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNeverSampled: sampled in the same class") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction
    function void f(); cg.sample(); endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: sampled through this") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction
    function void f(); this.cg.sample(); endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: sampled in a subclass") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction

endclass
class ext_c extends sub_c; function void g(); cg.sample(); endfunction endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: sampled from another object") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();
        cg = new();
    endfunction

endclass
module top;
    sub_c m_sub = new();
    initial m_sub.cg.sample();
endmodule
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: sample with arguments") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
covergroup cg_t with function sample(int v); coverpoint v; endgroup
class c; cg_t m_cg; function new(); m_cg = new(); endfunction function void f(); m_cg.sample(1); endfunction endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: handle copied") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
covergroup cg_t with function sample(int v); coverpoint v; endgroup
class c; cg_t m_cg; function new(); m_cg = new(); endfunction function cg_t f(); cg_t h; h = m_cg; return h; endfunction endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: handle returned") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
covergroup cg_t with function sample(int v); coverpoint v; endgroup
class c; cg_t m_cg; function new(); m_cg = new(); endfunction function cg_t get(); return m_cg; endfunction endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: handle passed as argument") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
covergroup cg_t with function sample(int v); coverpoint v; endgroup
class c; cg_t m_cg; function new(); m_cg = new(); use(m_cg); endfunction function void use(cg_t h); h.sample(1); endfunction endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: handle read from another object") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
covergroup cg_t with function sample(int v); coverpoint v; endgroup
class c; cg_t m_cg; function new(); m_cg = new(); endfunction endclass
module top; c o = new(); cg_t h; initial h = o.m_cg; endmodule
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: clocking event") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
module top(input logic clk); class c; int k; covergroup cg @(posedge clk); coverpoint k; endgroup function new(); cg = new(); endfunction endclass endmodule
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: never constructed") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class sub_c;
    int k;
    covergroup cg; coverpoint k; endgroup
    function new();

    endfunction

endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNeverSampled: parameterized class sampled in one specialization") {
    auto result = runCheckTest("CovergroupNeverSampled", R"(
class p_c #(int W = 4); bit [W-1:0] k; covergroup cg; coverpoint k; endgroup function new(); cg = new(); endfunction function void f(); cg.sample(); endfunction endclass
module top; p_c #(2) a = new(); endmodule
)");
    CHECK(result);
}
