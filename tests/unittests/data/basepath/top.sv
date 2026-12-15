`include "user_inc.svh"
`include <sys_inc.svh>
`include "macro_hdr.svh"
module top;
  logic [1:0] u = `USER_VAL;
  logic [1:0] s = `SYS_VAL;
  `BAD_WIDTH_MACRO
endmodule
