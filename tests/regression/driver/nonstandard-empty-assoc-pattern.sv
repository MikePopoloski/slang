// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

// The LRM requires associative array patterns to use key:value pairs; strict mode is an error.
// RUN: %slang %s 2>&1 || true
// CHECK: error: {{.*}}[-Wnonstandard-empty-assoc-pattern]
// CHECK: Build failed

// Some tools accept an empty pattern; --compat modes keep it as a warning.
// RUN: %slang %s --compat=vcs 2>&1
// CHECK: warning: {{.*}}[-Wnonstandard-empty-assoc-pattern]
// CHECK: Build succeeded

// It can also be suppressed entirely.
// RUN: %slang %s -Wno-nonstandard-empty-assoc-pattern 2>&1
// CHECK-NOT: -Wnonstandard-empty-assoc-pattern
// CHECK: Build succeeded

module top;
  int values[int];
  initial begin
    values[1] = 1;
    values = '{};
    if (values.num() != 0)
      $fatal(1, "Expected empty array");
  end
endmodule
