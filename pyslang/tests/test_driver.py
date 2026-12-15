# SPDX-FileCopyrightText: Michael Popoloski
# SPDX-License-Identifier: MIT

import os
from pathlib import Path

import pytest
from pyslang.analysis import AnalysisManager
from pyslang.driver import CommandLineOptions, Driver, SourceLoader

from pyslang import Bag, BufferID, SourceLocation, SourceManager


def _write_driver_sources(tmp_path):
    header = tmp_path / "included.svh"
    top = tmp_path / "top.sv"

    header.write_text(
        """`ifndef INCLUDED_SVH
`define INCLUDED_SVH
logic included_signal;
`endif
"""
    )
    top.write_text(
        """module m;
`include "included.svh"
`include "included.svh"
endmodule
"""
    )

    return top


def _create_driver(top):
    driver = Driver()
    driver.addStandardArgs()

    # Use a quoted POSIX-style path so backslashes in Windows paths aren't
    # treated as escape characters by the command-line tokenizer.
    assert driver.parseCommandLine(
        f'slang "{Path(top).as_posix()}"', CommandLineOptions()
    )
    assert driver.processOptions()

    return driver


def test_parse_all_sources_buffer_change_cb(tmp_path):
    top = _write_driver_sources(tmp_path)
    driver = _create_driver(top)

    events = []

    def buffer_change_cb(buffer, is_back, is_skip):
        events.append((buffer, is_back, is_skip))

    assert driver.parseAllSources(buffer_change_cb)
    assert len(driver.syntaxTrees) == 1

    normalized_events = []
    for buffer, is_back, is_skip in events:
        assert isinstance(buffer, BufferID)
        assert isinstance(is_back, bool)
        assert isinstance(is_skip, bool)

        normalized_events.append(
            (
                Path(driver.sourceManager.getFullPath(buffer)).name,
                driver.sourceManager.getBufferKind(buffer).name,
                is_back,
                is_skip,
            )
        )

    assert normalized_events == [
        ("top.sv", "DesignFile", False, False),
        ("included.svh", "IncludeFile", False, False),
        ("top.sv", "DesignFile", True, False),
        ("included.svh", "IncludeFile", False, True),
    ]


def test_parse_all_sources_without_buffer_change_cb(tmp_path):
    top = _write_driver_sources(tmp_path)
    driver = _create_driver(top)

    assert driver.parseAllSources()
    assert len(driver.syntaxTrees) == 1
    assert list(driver.sourceLoader.errors) == []


def test_run_analysis(tmp_path):
    top = tmp_path / "top.sv"
    top.write_text("module m; int i; always_comb i = 1; endmodule\n")
    driver = _create_driver(top)

    assert driver.parseAllSources()
    compilation = driver.createCompilation()
    driver.reportCompilation(compilation, True)

    am = driver.runAnalysis(compilation)
    assert isinstance(am, AnalysisManager)
    assert am.options is not None

    i = compilation.getRoot().lookupName("m.i")
    drivers = am.getDrivers(i)
    assert len(drivers) == 1


def test_command_line_options_base_path(tmp_path, monkeypatch):
    opts = CommandLineOptions()
    assert opts.basePath is None

    base_dir = tmp_path / "cfg"
    work_dir = tmp_path / "work"
    (base_dir / "inc").mkdir(parents=True)
    work_dir.mkdir()

    (base_dir / "inc" / "hdr.svh").write_text("`define PY_BASE_VAL 7\n")
    (base_dir / "top.sv").write_text(
        '`include "hdr.svh"\nmodule top; localparam int V = `PY_BASE_VAL; endmodule\n'
    )

    opts.basePath = base_dir
    assert opts.basePath == base_dir
    opts.basePath = str(base_dir)
    assert opts.basePath == base_dir
    opts.basePath = None
    assert opts.basePath is None

    monkeypatch.chdir(work_dir)
    orig_cwd = os.getcwd()

    driver = Driver()
    driver.addStandardArgs()
    opts.ignoreProgramName = True
    opts.basePath = base_dir
    assert driver.parseCommandLine("-I inc --diag-json diag.json top.sv", opts)
    assert driver.processOptions()
    assert driver.parseAllSources()

    compilation = driver.createCompilation()
    driver.reportCompilation(compilation, False)
    assert driver.reportDiagnostics(False)
    assert driver.diagEngine.numErrors == 0
    assert (base_dir / "diag.json").exists()
    assert not (work_dir / "diag.json").exists()
    assert os.getcwd() == orig_cwd


def test_default_empty_base_path_bindings(tmp_path, monkeypatch):
    work_dir = tmp_path / "work"
    (work_dir / "uinc").mkdir(parents=True)
    (work_dir / "ydir").mkdir()
    (work_dir / "cwd_hdr.svh").write_text("`define CWD_HDR 1\n")
    (work_dir / "uinc" / "u_hdr.svh").write_text("`define U_HDR 2\n")
    (work_dir / "top.sv").write_text("module top; y_leaf u_leaf(); endmodule\n")
    (work_dir / "lib_mod.sv").write_text("module lib_mod; endmodule\n")
    (work_dir / "ydir" / "y_leaf.sv").write_text("module y_leaf; endmodule\n")
    (work_dir / "unit_mod.sv").write_text(
        '`include "u_hdr.svh"\nmodule unit_mod; localparam int V = `U_HDR; endmodule\n'
    )
    (work_dir / "cmd.f").write_text("top.sv\n")

    monkeypatch.chdir(work_dir)

    # Empty patterns with omitted basePath must not add CWD (guards against
    # std::filesystem::path{} round-tripping through pathlib.Path('.') in nanobind).
    sm = SourceManager()
    sm.addUserDirectories("")
    sm.addSystemDirectories("")
    with pytest.raises(OSError):
        sm.readHeader("cwd_hdr.svh", SourceLocation(), None, False)
    with pytest.raises(OSError):
        sm.readHeader("cwd_hdr.svh", SourceLocation(), None, True)

    driver = Driver()
    driver.addStandardArgs()
    assert driver.processCommandFiles("cmd.f", False, False)
    assert driver.processOptions()
    assert driver.parseAllSources()
    assert len(driver.syntaxTrees) == 1
    assert list(driver.sourceLoader.errors) == []

    loader_sm = SourceManager()
    loader = SourceLoader(loader_sm)
    loader.addFiles("top.sv")
    loader.addLibraryFiles("mylib", "lib_mod.sv")
    loader.addSearchDirectories("ydir")
    loader.addSeparateUnit(["unit_mod.sv"], ["uinc"], [], "", [])
    trees = loader.loadAndParseSources(Bag())
    assert len(trees) == 4
    assert all(len(t.diagnostics) == 0 for t in trees)
    assert list(loader.errors) == []


@pytest.mark.parametrize("as_path", [False, True])
def test_explicit_base_path_str_and_path(tmp_path, monkeypatch, as_path):
    base_dir = tmp_path / "proj"
    work_dir = tmp_path / "work"
    (base_dir / "sub").mkdir(parents=True)
    (base_dir / "uinc").mkdir()
    (base_dir / "sinc").mkdir()
    (base_dir / "ydir").mkdir()
    work_dir.mkdir()

    (base_dir / "base_hdr.svh").write_text("`define BASE_HDR 1\n")
    (base_dir / "uinc" / "u_hdr.svh").write_text("`define U_VAL 10\n")
    (base_dir / "sinc" / "s_hdr.svh").write_text("`define S_VAL 20\n")
    (base_dir / "plain.sv").write_text("module plain_mod; endmodule\n")
    (base_dir / "sub" / "plain.f").write_text("plain.sv\n")
    (base_dir / "top.sv").write_text("module top_mod; y_leaf u_leaf(); endmodule\n")
    (base_dir / "lib_mod.sv").write_text("module lib_mod; endmodule\n")
    (base_dir / "ydir" / "y_leaf.sv").write_text("module y_leaf; endmodule\n")
    (base_dir / "unit_mod.sv").write_text(
        '`include "u_hdr.svh"\nmodule unit_mod; localparam int V = `U_VAL; endmodule\n'
    )

    monkeypatch.chdir(work_dir)
    orig_cwd = os.getcwd()
    bp = base_dir if as_path else str(base_dir)

    driver = Driver()
    driver.addStandardArgs()
    assert driver.processCommandFiles("sub/plain.f", False, False, basePath=bp)
    assert driver.processOptions()
    assert driver.parseAllSources()
    assert len(driver.syntaxTrees) == 1
    assert list(driver.sourceLoader.errors) == []

    sm = SourceManager()
    sm.addUserDirectories("", basePath=bp)
    sm.addSystemDirectories("", basePath=bp)
    with pytest.raises(OSError):
        sm.readHeader("base_hdr.svh", SourceLocation(), None, False)
    with pytest.raises(OSError):
        sm.readHeader("base_hdr.svh", SourceLocation(), None, True)
    sm.addUserDirectories("uinc", basePath=bp)
    sm.addSystemDirectories("sinc", basePath=bp)
    assert sm.readHeader("u_hdr.svh", SourceLocation(), None, False)
    assert sm.readHeader("s_hdr.svh", SourceLocation(), None, True)

    loader_sm = SourceManager()
    loader = SourceLoader(loader_sm)
    loader.addFiles("top.sv", basePath=bp)
    loader.addLibraryFiles("mylib", "lib_mod.sv", basePath=bp)
    loader.addSearchDirectories("ydir", basePath=bp)
    loader.addSeparateUnit(["unit_mod.sv"], ["uinc"], [], "", [], basePath=bp)
    trees = loader.loadAndParseSources(Bag())
    assert len(trees) == 4
    assert all(len(t.diagnostics) == 0 for t in trees)
    assert list(loader.errors) == []
    assert os.getcwd() == orig_cwd
