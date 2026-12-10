module unit_warn_include;
    logic [3:0] a;
    logic [2:0] b = a;
    `include "unit_warn_include.svh"
endmodule
