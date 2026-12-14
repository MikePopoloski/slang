// SPDX-FileCopyrightText: Michael Popoloski
// SPDX-License-Identifier: MIT

// Exercises --cst-json-source-info in full and simple-tokens modes, including
// macro original locations and default-off behavior.

// RUN: echo CST-NO-SOURCE-INFO && %slang --cst-json - --cst-json-mode simple-tokens --parse-only %data/cst_serializer_modes.sv || true
// RUN: echo CST-SOURCE-INFO-SIMPLE && %slang --cst-json - --cst-json-mode simple-tokens --cst-json-source-info --parse-only %data/cst_serializer_modes.sv || true
// RUN: echo CST-SOURCE-INFO-FULL && %slang --cst-json - --cst-json-mode full --cst-json-source-info --parse-only %data/cst_serializer_modes.sv || true

// CHECK-LABEL: CST-NO-SOURCE-INFO
// CHECK: "kind": "ModuleDeclaration"
// CHECK-NOT: "source_file_start"

// CHECK-LABEL: CST-SOURCE-INFO-SIMPLE
// CHECK: "kind": "ModuleDeclaration"
// CHECK-NEXT: "source_file_start": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_file_end": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_line_start": 19
// CHECK-NEXT: "source_line_end": 24
// CHECK-NEXT: "source_column_start": 1
// CHECK-NEXT: "source_column_end": 10
// CHECK: "kind": "IntegerLiteralExpression"
// CHECK-NEXT: "source_file_start": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_file_end": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_line_start": 19
// CHECK-NEXT: "source_line_end": 19
// CHECK-NEXT: "source_column_start": 30
// CHECK-NEXT: "source_column_end": 36
// CHECK-NEXT: "source_original_file_start": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_original_file_end": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_original_line_start": 12
// CHECK-NEXT: "source_original_line_end": 12

// CHECK-LABEL: CST-SOURCE-INFO-FULL
// CHECK: "kind": "ModuleDeclaration"
// CHECK-NEXT: "source_file_start": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_file_end": "{{.*}}cst_serializer_modes.sv"
// CHECK-NEXT: "source_line_start": 19
// CHECK-NEXT: "source_line_end": 24
