// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

// Verify that --diag-json writes parse diagnostics in --parse-only mode, both
// to a file and to stdout ('-').

// RUN: %slang --parse-only --diag-json %t %s 2>&1 || true
// RUN: %slang --parse-only --diag-json - %s 2>&1 || true
// CHECK-DIAGS: %t
// CHECK: "severity": "error"
// CHECK: "code": "ExpectedToken"
// CHECK-NOT: Build failed

module m;
    logic x
//         ^ ExpectedToken expected ';'
endmodule
