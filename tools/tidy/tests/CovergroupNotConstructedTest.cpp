// SPDX-FileCopyrightText: Ajeetha Kumari Venkatesan
// SPDX-License-Identifier: MIT

#include "TidyTest.h"

TEST_CASE("CovergroupNotConstructed: embedded covergroup never constructed") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class c;
    logic [3:0] x;
    covergroup cg_x;
        coverpoint x;
    endgroup
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNotConstructed: embedded covergroup with sample arguments") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class c;
    covergroup cg_x with function sample(logic [3:0] v);
        coverpoint v;
    endgroup
    function void f(logic [3:0] v);
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNotConstructed: covergroup type declared outside the class") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
covergroup cg_t with function sample(logic [3:0] v);
    coverpoint v;
endgroup
class c;
    cg_t m_cg;
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNotConstructed: only the unconstructed one of two is reported") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class c;
    logic [3:0] x, y;
    covergroup cg_x; coverpoint x; endgroup
    covergroup cg_y; coverpoint y; endgroup
    function new();
        cg_x = new;
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNotConstructed: derived class does not construct either") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class base;
    logic [3:0] x;
    covergroup cg_x; coverpoint x; endgroup
endclass
class derived extends base;
    function new();
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNotConstructed: constructed in the constructor") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class c;
    logic [3:0] x;
    covergroup cg_x; coverpoint x; endgroup
    function new();
        cg_x = new;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: constructed through this") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class c;
    logic [3:0] x;
    covergroup cg_x; coverpoint x; endgroup
    function new();
        this.cg_x = new;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: constructed in a method other than the constructor") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
covergroup cg_t with function sample(logic [3:0] v);
    coverpoint v;
endgroup
class c;
    cg_t m_cg;
    function void build();
        m_cg = new;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: constructed by a derived class") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
covergroup cg_t with function sample(logic [3:0] v);
    coverpoint v;
endgroup
class base;
    cg_t m_cg;
endclass
class derived extends base;
    function new();
        m_cg = new;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: property with an initializer") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
covergroup cg_t with function sample(logic [3:0] v);
    coverpoint v;
endgroup
class c;
    cg_t m_cg = new;
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: handle assigned from elsewhere") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
covergroup cg_t with function sample(logic [3:0] v);
    coverpoint v;
endgroup
class c;
    cg_t m_cg;
    function new(cg_t other);
        m_cg = other;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: derived covergroup that extends the base covergroup") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class base;
    logic [3:0] x, y;
    covergroup cg_x; coverpoint x; endgroup
    function new();
        cg_x = new;
    endfunction
endclass
class derived extends base;
    covergroup extends cg_x;
        coverpoint y;
    endgroup
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: LRM 19.4.1 derived covergroup example") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class base;
    enum {red, green, blue} color;
    covergroup g1 (bit [3:0] a) with function sample(bit b);
        option.weight = 10;
        option.per_instance = 1;
        coverpoint a;
        coverpoint b;
        c: coverpoint color;
    endgroup
    function new();
        g1 = new(4'd0);
    endfunction
endclass
class derived extends base;
    bit d;
    covergroup extends g1;
        option.weight = 1;
        c: coverpoint color
        {
            ignore_bins ignore = {blue};
        }
        coverpoint d;
        cross a, d;
    endgroup : g1
    function new();
        super.new();
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: LRM 19.4.1 example with the base construction removed") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class base;
    enum {red, green, blue} color;
    covergroup g1 (bit [3:0] a) with function sample(bit b);
        coverpoint a;
        coverpoint b;
        c: coverpoint color;
    endgroup
    function new();
    endfunction
endclass
class derived extends base;
    bit d;
    covergroup extends g1;
        coverpoint d;
    endgroup : g1
    function new();
        super.new();
    endfunction
endclass
)");
    CHECK_FALSE(result);
}

TEST_CASE("CovergroupNotConstructed: covergroup outside a class is not checked") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
module top;
    logic [3:0] x;
    covergroup cg_x; coverpoint x; endgroup
endmodule
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: class without a covergroup") {
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class c;
    int x;
    function new();
        x = 1;
    endfunction
endclass
)");
    CHECK(result);
}

TEST_CASE("CovergroupNotConstructed: diagnostic text and location") {
    std::string output;
    auto result = runCheckTest("CovergroupNotConstructed", R"(
class mon;
    logic [3:0] x;
    covergroup cg_x;
        coverpoint x;
    endgroup
endclass
)",
                               {}, &output);
    CHECK_FALSE(result);
    CHECK(output == "source:4:16: warning: [COVERAGE-46] covergroup 'cg_x' of class 'mon' is never "
                    "constructed with new, so it collects no coverage\n"
                    "    covergroup cg_x;\n"
                    "               ^\n");
}
