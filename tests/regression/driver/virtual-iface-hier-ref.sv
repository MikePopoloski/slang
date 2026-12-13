// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

// The LRM forbids hierarchical references out of a virtual interface; strict mode is an error.
// RUN: %slang %s 2>&1 || true
// CHECK: error: {{.*}}[-Wvirtual-iface-hier-ref]
// CHECK: Build failed

// Some tools accept it; --compat=all keeps it as a warning.
// RUN: %slang %s --compat=all 2>&1
// CHECK: warning: {{.*}}[-Wvirtual-iface-hier-ref]
// CHECK: Build succeeded

// It can also be suppressed entirely.
// RUN: %slang %s -Wno-virtual-iface-hier-ref 2>&1
// CHECK-NOT: -Wvirtual-iface-hier-ref
// CHECK: Build succeeded

module dut;
  logic active = 1'b0;
endmodule

interface monitor_if;
  wire observed = u_dut.active;
endinterface

bind dut monitor_if monitor_i();

package env_pkg;
  class env;
    virtual monitor_if vif;
  endclass
endpackage

module top;
  dut u_dut();
  env_pkg::env env;

  initial begin
    env = new();
    env.vif = u_dut.monitor_i;
    #1;
    if (env.vif.observed !== 1'b0)
      $fatal(1, "Expected observed=0");
  end
endmodule
