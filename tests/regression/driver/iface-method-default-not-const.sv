// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

// The LRM requires interface class method defaults to be constant; strict mode is an error.
// RUN: %slang %s 2>&1 || true
// CHECK: error: {{.*}}[-Wiface-method-default-not-const]
// CHECK: Build failed

// Some tools accept it; --compat=all keeps it as a warning.
// RUN: %slang %s --compat=all 2>&1
// CHECK: warning: {{.*}}[-Wiface-method-default-not-const]
// CHECK: Build succeeded

// It can also be suppressed entirely.
// RUN: %slang %s -Wno-iface-method-default-not-const 2>&1
// CHECK-NOT: -Wiface-method-default-not-const
// CHECK: Build succeeded

class constants;
  const static int ZERO = 10;
endclass

interface class configuration;
  pure virtual function void set_value(int value = constants::ZERO);
endclass

class impl implements configuration;
  virtual function void set_value(int value = constants::ZERO);
    if (value != 10)
      $fatal(1, "Expected value=10");
  endfunction
endclass

module top;
  impl i;
  initial begin
    i = new;
    i.set_value();
  end
endmodule
