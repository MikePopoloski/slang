`define EMIT_TRUNC(n) logic [3:0] a_``n; logic [1:0] w_``n = a_``n;
module m_lm;
  `EMIT_TRUNC(1)
`line 100 "remapped_name.sv" 0
  logic [3:0] b;
  logic [1:0] wb = b;
endmodule
