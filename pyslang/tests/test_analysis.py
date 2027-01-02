# SPDX-FileCopyrightText: Michael Popoloski
# SPDX-License-Identifier: MIT

import pytest
from pyslang.analysis import (
    AnalysisManager,
    DriverFlags,
    DriverKind,
    DriverSource,
    FlowAnalysis,
    SensitivityListKind,
)
from pyslang.ast import (
    Compilation,
    EvalContext,
    ExpressionStatement,
    NetType,
    ProceduralBlockSymbol,
    ValuePath,
)
from pyslang.syntax import SyntaxTree


def test_driver_analysis():
    """Test analysis of variable drivers"""

    tree = SyntaxTree.fromText("""
module m;
    int i;
    always @* i = 1;
endmodule

module top;
    m m1();

    always @* m1.i = 2;
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    i = compilation.getRoot().lookupName("top.m1.i")

    analysisManager = AnalysisManager()
    compilation.freeze()
    analysisManager.analyze(compilation)

    assert i is not None
    drivers = analysisManager.getDrivers(i)
    assert len(drivers) == 2


def test_flow_analysis():
    """Test FlowAnalysis with callbacks"""
    tree = SyntaxTree.fromText("""
module m;
    int a, b, c;
    always_comb begin
        a = 1;
        b = a + 2;
        if (a > 0) begin
            c = b;
        end else begin
            c = 0;
        end
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()
    root = compilation.getRoot()
    m = root.lookupName("m")

    proc_block = None
    for member in m.body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    assignments, var_refs, conditionals = [], [], []

    def on_assignment(expr):
        assignments.append(expr)

    def on_var_ref(expr):
        var_refs.append(expr)

    def on_conditional(stmt):
        conditionals.append(stmt)

    flow = FlowAnalysis(proc_block)
    flow.onAssignment, flow.onVariableRef, flow.onConditionalBegin = (
        on_assignment,
        on_var_ref,
        on_conditional,
    )
    flow.run(proc_block.body)
    assert len(assignments) == 4  # a = 1, b = a + 2, c = b, c = 0
    assert len(conditionals) == 1  # if (a > 0)
    assert "a" in [ref.symbol.name for ref in var_refs], (
        "Should reference 'a' in condition and RHS"
    )
    assert "b" in [ref.symbol.name for ref in var_refs], (
        "Should reference 'b' in RHS of c=b"
    )

    assert not flow.bad


def test_flow_analysis_with_state():
    """Test FlowAnalysis with custom state management"""
    tree = SyntaxTree.fromText("""
module m;
    int x;
    always_comb begin
        if (1) begin
            x = 1;
        end else begin
            x = 2;
        end
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    proc_block = None
    for member in compilation.getRoot().lookupName("m").body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    def create_top_state():
        return set()

    def copy_state(state):
        if state is None:
            return set()
        return set(state)

    def merge_states(state1, state2):
        s1 = state1 if state1 is not None else set()
        s2 = state2 if state2 is not None else set()
        return s1 | s2

    assigned_vars = []

    def on_assignment(expr):
        if hasattr(expr.left, "symbol"):
            assigned_vars.append(expr.left.symbol.name)

    flow = FlowAnalysis(proc_block)
    flow.createTopState = create_top_state
    flow.onStateCopy = copy_state
    flow.onBranchMerge = merge_states
    flow.onAssignment = on_assignment

    flow.run(proc_block.body)
    assert "x" in assigned_vars


def test_value_path_stringify():

    tree = SyntaxTree.fromText("""
module m;
    int arr[10];
    int x;
    always_comb begin
        arr[3] = 1;
        x = arr[5];
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    root = compilation.getRoot()
    m = root.lookupName("m")

    proc_block = None
    for member in m.body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    am = AnalysisManager()
    compilation.freeze()
    am.analyze(compilation)
    compilation.unfreeze()

    arr = root.lookupName("m.arr")
    drivers = am.getDrivers(arr)

    ec = EvalContext(root)

    assert len(drivers) >= 1
    for driver in drivers:
        assert driver.path.toString(ec) == "arr[3]"


def test_value_path_visit_paths():

    tree = SyntaxTree.fromText("""
module m;
    int a, b;
    always_comb begin
        a = b + 1;
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    root = compilation.getRoot()
    m = root.lookupName("m")

    proc_block = None
    for member in m.body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    outer_body = proc_block.body
    assert outer_body is not None
    stmt = outer_body.body
    assert stmt is not None

    values_found = []

    def on_path(path):
        values_found.append(path.rootSymbol.name)

    if isinstance(stmt, ExpressionStatement):
        ValuePath.visitPaths(stmt.expr, EvalContext(root), on_path)

    assert "a" in values_found
    assert "b" in values_found


def test_driver_kind_enum():
    assert hasattr(DriverKind, "Procedural")
    assert hasattr(DriverKind, "Continuous")


def test_value_driver_metadata_enums():
    tree = SyntaxTree.fromText("""
module m(input logic a, b, output logic c);
    assign c = a & b;
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    root = compilation.getRoot()
    c = root.lookupName("m.c")

    am = AnalysisManager()
    compilation.freeze()
    am.analyze(compilation)

    drivers = am.getDrivers(c)
    assert len(drivers) == 1

    driver = drivers[0]
    assert driver.kind == DriverKind.Continuous
    assert driver.source == DriverSource.Other
    assert driver.flags == DriverFlags["None_"]


def test_value_path_bounds():
    """Test value path bounds return correct bit ranges"""

    tree = SyntaxTree.fromText("""
module m;
    logic [31:0] data;
    logic [7:0] arr[4];
    always_comb begin
        data[15:8] = 8'hFF;
        arr[2] = 8'h00;
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    root = compilation.getRoot()

    am = AnalysisManager()
    compilation.freeze()
    am.analyze(compilation)
    compilation.unfreeze()

    data = root.lookupName("m.data")
    data_drivers = am.getDrivers(data)
    assert len(data_drivers) >= 1

    for driver in data_drivers:
        lower, upper = driver.bounds
        assert lower == 8, f"Expected lower bound 8, got {lower}"
        assert upper == 15, f"Expected upper bound 15, got {upper}"


def test_flow_analysis_loop_callbacks():
    """Test that loop callbacks fire for various loop types"""

    tree = SyntaxTree.fromText("""
module m;
    int i, j, sum;
    int arr[10];
    always_comb begin
        sum = 0;
        for (i = 0; i < 10; i++) begin
            sum = sum + i;
        end
        j = 0;
        while (j < 5) begin
            j = j + 1;
        end
        foreach (arr[k]) begin
            arr[k] = k;
        end
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    root = compilation.getRoot()
    m = root.lookupName("m")

    proc_block = None
    for member in m.body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    loops_found = []

    def on_loop(stmt):
        loops_found.append(type(stmt).__name__)

    flow = FlowAnalysis(proc_block)
    flow.onLoopBegin = on_loop

    flow.run(proc_block.body)

    assert len(loops_found) == 3, f"Expected 3 loops, found {len(loops_found)}"
    assert "ForLoopStatement" in loops_found, "Should find for loop"
    assert "WhileLoopStatement" in loops_found, "Should find while loop"
    assert "ForeachLoopStatement" in loops_found, "Should find foreach loop"


def test_flow_analysis_empty_body():
    """Test that empty procedure body works without error"""

    tree = SyntaxTree.fromText("""
module m;
    always_comb begin
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    proc_block = None
    for member in compilation.getRoot().lookupName("m").body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    assignments = []

    def on_assignment(expr):
        assignments.append(expr)

    flow = FlowAnalysis(proc_block)
    flow.onAssignment = on_assignment
    flow.run(proc_block.body)

    assert len(assignments) == 0, "Empty body should have no assignments"
    assert not flow.bad, "Empty body should not set bad flag"


def test_flow_analysis_call_expression():
    """Test that function calls trigger the onCallExpression callback"""

    tree = SyntaxTree.fromText("""
module m;
    function int add(int a, int b);
        return a + b;
    endfunction

    int x, y, result;
    always_comb begin
        x = 5;
        y = 10;
        result = add(x, y);
    end
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    proc_block = None
    for member in compilation.getRoot().lookupName("m").body:
        if isinstance(member, ProceduralBlockSymbol):
            proc_block = member
            break

    assert proc_block is not None

    calls_found = []

    def on_call(expr):
        if hasattr(expr, "subroutine"):
            calls_found.append(expr.subroutine.name)

    flow = FlowAnalysis(proc_block)
    flow.onCallExpression = on_call
    flow.run(proc_block.body)

    assert "add" in calls_found, f"Should find call to 'add', found: {calls_found}"


# ---------------------------------------------------------------------------
# SensitivityList / ReadRange tests
# ---------------------------------------------------------------------------


def _get_proc_block(code):
    """Compile *code*, return the first ProceduralBlockSymbol found in module m."""
    tree = SyntaxTree.fromText(code)
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()
    m = compilation.getRoot().lookupName("m")
    for member in m.body:
        if isinstance(member, ProceduralBlockSymbol):
            return compilation, member
    raise AssertionError("No procedural block found")


def _analyze(code):
    """Compile *code* and return AnalyzedProcedure for module m."""
    compilation, proc_block = _get_proc_block(code)
    am = AnalysisManager()
    compilation.freeze()
    am.analyze(compilation)
    scope = am.getAnalyzedScope(proc_block.parentScope)
    if scope and scope.procedures:
        return scope.procedures[0]
    raise AssertionError("No AnalyzedProcedure for a ProceduralBlockSymbol found")


def test_sensitivity_list_always_comb_implicit():
    """always_comb produces an Implicit sensitivity list over the read signals."""
    proc = _analyze("""
module m;
    logic a, b, y;
    always_comb y = a & b;
endmodule
""")
    sl = proc.sensitivityList
    assert sl.kind == SensitivityListKind.Implicit
    assert sl.timingControl is None
    names = {rr.symbol.name for rr in sl.reads}
    assert names == {"a", "b"}


def test_sensitivity_list_read_range_type():
    """Each entry in SensitivityList.reads is a ReadRange with the right fields."""
    proc = _analyze("""
module m;
    logic [7:0] vec;
    logic y;
    always_comb y = vec[5];
endmodule
""")
    sl = proc.sensitivityList
    assert sl.kind == SensitivityListKind.Implicit
    rrs = list(sl.reads)
    assert len(rrs) == 1
    rr = rrs[0]
    assert rr.symbol.name == "vec"
    lo, hi = rr.bitRange
    # always_comb uses LSPs by default so bit range is [5, 5]
    assert lo == 5
    assert hi == 5


def test_sensitivity_list_always_ff_explicit():
    """always_ff produces an Explicit sensitivity list with a timingControl."""
    proc = _analyze("""
module m(input logic clk);
    logic [7:0] count;
    always_ff @(posedge clk) count <= count + 1;
endmodule
""")
    sl = proc.sensitivityList
    assert sl.kind == SensitivityListKind.Explicit
    assert sl.timingControl is not None
    names = {rr.symbol.name for rr in sl.reads}
    assert {"clk"} == names


def test_sensitivity_list_initial_none():
    """initial blocks have no event-based sensitivity (Kind.None_)."""
    proc = _analyze("""
module m;
    logic a;
    initial a = 1;
endmodule
""")
    sl = proc.sensitivityList
    assert sl.kind == SensitivityListKind.None_
    assert list(sl.reads) == []


def test_sensitivity_list_always_star_implicit():
    """always @* derives an Implicit sensitivity like always_comb."""
    proc = _analyze("""
module m;
    logic a, b, y;
    always @(*) y = a | b;
endmodule
""")
    sl = proc.sensitivityList
    assert sl.kind == SensitivityListKind.Implicit
    names = {rr.symbol.name for rr in sl.reads}
    assert names == {"a", "b"}


def test_sensitivity_list_always_comb_partially_driven():
    """Bits of a vector that are also written are excluded from the sensitivity."""
    proc = _analyze("""
module m;
    logic [7:0] vec;
    logic [3:0] y;
    always_comb begin
        vec[3:0] = 4'h0;
        y = vec[7:4];
    end
endmodule
""")
    sl = proc.sensitivityList
    assert sl.kind == SensitivityListKind.Implicit
    rrs = list(sl.reads)
    vec_entries = [rr for rr in rrs if rr.symbol.name == "vec"]
    assert len(vec_entries) == 1
    lo, hi = vec_entries[0].bitRange
    assert lo == 4
    assert hi == 7


def test_analyzed_procedure_read_set():
    """AnalyzedProcedure.readSet contains all symbols read in the procedure."""
    proc = _analyze("""
module m;
    logic a, b, y;
    always_comb y = a & b;
endmodule
""")
    names = {rr.symbol.name for rr in proc.readSet}
    assert {"a", "b"} == names


def test_analyzed_procedure_implicit_event_read_sets():
    """ImplicitEventReadSet is populated for always @* blocks."""
    proc = _analyze("""
module m;
    logic a, b, y;
    always @(*) y = a ^ b;
endmodule
""")
    iers = list(proc.implicitEventReadSets)
    assert len(iers) == 1
    ier = iers[0]
    assert ier.statement is not None
    names = {rr.symbol.name for rr in ier.reads}
    assert names == {"a", "b"}


def test_listener_lifetime_retention():
    """Test that keeping a yielded AnalyzedProcedure keeps AnalysisManager alive without crashing."""
    import gc

    tree = SyntaxTree.fromText("""
module m;
    logic a, b, y;
    always_comb y = a & b;
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    procedures = []

    def run_analysis(comp, procs):
        am = AnalysisManager()
        am.addProcListener(lambda proc: procs.append(proc))
        comp.freeze()
        am.analyze(comp)

    run_analysis(compilation, procedures)
    gc.collect()

    assert len(procedures) == 1
    assert procedures[0].analyzedSymbol is not None

    del procedures, compilation, tree
    gc.collect()


def test_listener_cyclic_gc():
    """Test that cyclic references involving AnalysisManager and Python listeners can be collected."""
    import gc

    tree = SyntaxTree.fromText("""
module m;
    logic a, b, y;
    always_comb y = a & b;
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    compilation.getAllDiagnostics()

    class ListenerOwner:
        def __init__(self, manager):
            self.manager = manager
            self.procs = []
            manager.addProcListener(self.on_proc)

        def on_proc(self, proc):
            self.procs.append(proc)

    owner = ListenerOwner(AnalysisManager())
    compilation.freeze()
    owner.manager.analyze(compilation)
    assert len(owner.procs) == 1

    del owner, compilation, tree
    gc.collect()


def test_simulated_net_types():
    """Test getting net types after net collapsing, for instances that share a body"""
    import gc

    tree = SyntaxTree.fromText("""
module leaf(inout wire [3:0] p);
endmodule

module top;
    wand [1:0] a;
    wire [1:0] b;
    wire [3:0] c;
    leaf l1({a, b});
    leaf l2(c);
endmodule
""")
    compilation = Compilation()
    compilation.addSyntaxTree(tree)
    assert not compilation.getAllDiagnostics()

    root = compilation.getRoot()
    top = root.lookupName("top")
    a = root.lookupName("top.a")
    l1 = root.lookupName("top.l1")
    l2 = root.lookupName("top.l2")
    p1 = l1.body.lookupName("p")
    p2 = l2.body.lookupName("p")

    manager = AnalysisManager()
    compilation.freeze()
    manager.analyze(compilation)
    assert l2.canonicalBody == l1.body

    def describe(ranges):
        return [(r.bounds, r.netType.netKind, r.dominatingNet) for r in ranges]

    collapsed = [
        ((0, 1), NetType.NetKind.Wire, None),
        ((2, 3), NetType.NetKind.WAnd, a),
    ]
    declared = [((0, 3), NetType.NetKind.Wire, None)]
    assert describe(manager.getSimulatedNetTypes(p1)) == collapsed
    assert describe(manager.getSimulatedNetTypes(p2)) == declared

    # The path picks the instance, no matter which one the symbol comes from.
    assert describe(manager.getSimulatedNetTypes(p1, [top, l2])) == declared
    assert (
        describe(manager.getSimulatedNetTypes(p2, instancePath=[top, l1])) == collapsed
    )

    with pytest.raises(ValueError):
        manager.getSimulatedNetTypes(p1, [top, None])

    # The results keep the manager and compilation alive.
    result = manager.getSimulatedNetTypes(p1)[1]
    del manager, compilation, tree, root, top, a, l1, l2, p1, p2, collapsed, declared
    gc.collect()
    assert result.netType.name == "wand"
    assert result.dominatingNet.name == "a"
