"""D16: Cert.lean emission. Python-side checks run always; Lean builds of the generated
certificates run with DYNACERT_LEAN_TESTS=1 (through scripts/lean-capped.sh)."""

from __future__ import annotations

import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from dynacert.claim.problem import Expr  # noqa: E402
from dynacert.emit import bridge, emit_with_bounds, handbuilt as H, normal, project  # noqa: E402
from dynacert.emit.expr import from_sympy, lin, range_  # noqa: E402
from dynacert.methods.lmi import METHOD as LMI  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
V1 = H.V1 / "certs" / "Certs"
LEAN = os.environ.get("DYNACERT_LEAN_TESTS") == "1"


def audit(tmp: Path, spec: str, cert: str) -> subprocess.CompletedProcess:
    (tmp / "Spec.lean").write_text(spec)
    mods = project.write(tmp, cert)
    return subprocess.run([sys.executable, str(REPO / "scripts/audit_cert.py"), "--strict",
                           str(tmp / "Spec.lean"), *(str(tmp / f"{m}.lean") for m in mods)],
                          capture_output=True, text=True)


def build(tmp: Path, spec: str, cert: str) -> str:
    f = tmp / "All.lean"
    f.write_text(project.single_file(spec, cert) + "\n#print axioms certified\n")
    rc, out, _ = project.check(f)
    assert rc == 0, out[-3000:]
    return out


# ---- expressions ---------------------------------------------------------------------------

def test_from_sympy_roundtrip():
    x, y = sp.symbols("x y", real=True)
    e = 3 * x - y ** 2 / 5 + sp.sqrt(1 - x ** 2)
    leaf = {x: Expr.state(0), y: Expr.state(1)}.__getitem__
    E = from_sympy(e, leaf)
    assert sp.simplify(E.to_sympy([x, y], [], []) - e) == 0


def test_lin_and_range_mirror():
    e = Expr("sub", (Expr("mul", (Expr.const(2), Expr.state(0))), Expr.state(1)))
    assert lin(e, 2) == ([Fraction(2), Fraction(-1)], Fraction(0))
    assert range_(e, [(Fraction(-1), Fraction(1)), (Fraction(0), Fraction(3))]) == (-5, 2)
    sq = Expr("pow", (Expr.state(0),), 2)
    assert range_(sq, [(Fraction(-2), Fraction(1))]) == (0, 4)


# ---- lmi -----------------------------------------------------------------------------------

@pytest.fixture(scope="module")
def closed_loop():
    P = H.closed_loop_regulation()
    m, s = bridge.to_model_spec(P)
    c = LMI.search(m, s)
    return P, c


def test_lmi_link_and_bounds(closed_loop, tmp_path):
    P, c = closed_loop
    assert c.bounds == {"REQ-x": Fraction(5649, 6695), "REQ-v": Fraction(7281, 5089)}
    cert, b = emit_with_bounds(c, P)
    assert b["REQ-x"] <= 1 and b["REQ-v"] <= 2
    assert cert.rstrip().endswith("theorem certified : problem.Claim := Cert.main")
    r = audit(tmp_path, project.spec_lean(P), cert)
    assert r.returncode == 0, r.stdout


@pytest.mark.skipif(not LEAN, reason="set DYNACERT_LEAN_TESTS=1 to build with Lean")
def test_lmi_builds(closed_loop, tmp_path):
    P, c = closed_loop
    cert, _ = emit_with_bounds(c, P)
    out = build(tmp_path, project.spec_lean(P), cert)
    assert "[propext, Classical.choice, Quot.sound]" in out


# ---- sector / compose ----------------------------------------------------------------------

needs_v1 = pytest.mark.skipif(not V1.is_dir(), reason="DynaCert 1 checkout not found")


def _v1(name, method):
    from dynacert.methods.sector import COMPOSE, SECTOR
    P, m, s = H.from_v1(name)
    c = (SECTOR if method == "sector" else COMPOSE).search(m, s)
    return P, m, c


@needs_v1
@pytest.mark.parametrize("name,method", [("InvertedPendulumHold", "sector"),
                                         ("CraneHoistSwing", "compose")])
def test_sector_emit(name, method, tmp_path):
    P, m, c = _v1(name, method)
    cert, b = emit_with_bounds(c, P, model=m)
    for g in P.guar:     # read at the member level: within 0.1 % of DynaCert 1's bound
        assert b[g.id] <= c.bounds[g.id] * Fraction(1001, 1000)
    r = audit(tmp_path, project.spec_lean(P), cert)
    assert r.returncode == 0, r.stdout
    if LEAN:
        out = build(tmp_path, project.spec_lean(P), cert)
        assert "[propext, Classical.choice, Quot.sound]" in out


@needs_v1
def test_rdd2hover_link_exact():
    """The v1 compose decomposition is an exact identity against the claim-built Problem."""
    from dynacert.claim.build import build as claim_build
    from dynacert.emit.mapping import ModelMap
    from dynacert.methods.sector import sector_problem
    ex = REPO / "examples" / "aerospace"
    cl = claim_build(ex / "Rdd2HoverSpec.mo", ex / "Rdd2Hover.mo")
    m, s = H.rdd2hover_model_spec()
    sp_ = sector_problem(m, s)
    M = ModelMap(cl.problem, m)
    sig = [normal.Signal("residual", expr=M.conv(ch.expr)) for ch in sp_.channels]
    sig += [normal.Signal("input", index=M.input_index[d]) for d in sp_.dists]
    I = [[int(i == j) for j in range(12)] for i in range(12)]
    L = normal.link(cl.problem, I, sig, A=sp_.A, B=None)
    assert L.A == [[Fraction(a) for a in r] for r in sp_.A]


# ---- standalone project: multi-module certificates -----------------------------------------

def test_libs_sequential_order(tmp_path):
    """Spec, Model, CertCommon, CertM0 … CertM11 (numeric order), Cert: the order the CLI
    builds them in, one capped `lake build <lib>` each."""
    from dynacert.claim import project as cp
    from dynacert.emit.sector import CertText
    for f in ("Spec", "Model"):
        (tmp_path / f"{f}.lean").write_text("")
    mods = {"CertCommon": ""} | {f"CertM{k}": "" for k in (0, 1, 2, 10, 11)}
    assert cp.write_cert(tmp_path, CertText("theorem certified", mods)) == [*mods, "Cert"]
    assert cp.libs(tmp_path) == ["Spec", "Model", "CertCommon", "CertM0", "CertM1", "CertM2",
                                 "CertM10", "CertM11", "Cert"]
    # a later single-file certificate removes the stale modules
    cp.write_cert(tmp_path, "theorem certified")
    assert cp.libs(tmp_path) == ["Spec", "Model", "Cert"]


def test_cli_builds_one_lib_at_a_time(tmp_path, monkeypatch):
    from dynacert import cli
    from dynacert.claim import project as cp
    for f in ("Spec", "CertCommon", "CertM0", "CertM1", "Cert"):
        (tmp_path / f"{f}.lean").write_text("")
    calls = []

    def fake(args, out, memory, timeout, say):
        calls.append(args)
        return cp.Run(True, 0, "", 1.0), 0.0
    monkeypatch.setattr(cli, "_lake_timed", fake)
    r, _ = cli._lake_build_seq(tmp_path, "8G", None, print)
    assert r.ok and calls == [["build", t] for t in
                              ("Spec", "CertCommon", "CertM0", "CertM1", "Cert")]


@pytest.mark.skipif(not __import__("dynacert.claim.project", fromlist=["x"]).have_systemd_user(),
                    reason="needs a systemd user session")
def test_cap_kill_is_detected():
    from dynacert.claim import project as cp
    u = cp.scope_unit()
    hog = "x = bytearray(400 * 1024 * 1024); x[::4096] = b'1' * len(x[::4096])"
    r = subprocess.run(cp.capped([sys.executable, "-c", hog], "64M", lock=False, unit=u),
                       capture_output=True, text=True)
    assert r.returncode != 0 and cp.cap_killed(u, 1, "")      # from the scope's Result
    u2 = cp.scope_unit()
    r = subprocess.run(cp.capped(["false"], "64M", lock=False, unit=u2), capture_output=True)
    assert not cp.cap_killed(u2, r.returncode, "")


# ---- --check modes ---------------------------------------------------------------------------

def test_verdict_labels_per_check_mode():
    from dynacert import verdict as V
    assert V.proved_label("kernel") == "proved"
    assert V.proved_label(None) == "proved"
    assert V.proved_label("native") == "proved (native)"
    assert V.proved_label("none") == "certified (not kernel-checked)"
    assert "proved" not in {V.proved_label("native"), V.proved_label("none")}


@pytest.mark.parametrize("mode", ["kernel", "native", "none"])
def test_record_verdict_follows_check_mode(mode):
    from dynacert.record import core
    g = {"id": "G", "name": "g", "kind": "Bound", "target": "x", "limit": "1",
         "tolerance": "1", "verdict": "undecided", "margin": {"lo": None, "hi": None},
         "unchecked_margin_lo": None, "kept": None, "built": ["lmi"],
         "candidates": [{"method": "lmi", "bound": "1/2", "built": True, "stub": False}],
         "evidence": None}
    rec = core.recompute({"theorem": {"check": mode}, "guarantees": [g]})
    assert rec["guarantees"][0]["verdict"] == {"kernel": "proved", "native": "proved (native)",
                                               "none": "certified (not kernel-checked)"}[mode]


def test_native_rendering_and_audit(closed_loop, tmp_path):
    from dynacert import emit as E
    P, c = closed_loop
    kern, _ = E.emit_with_bounds(c, P)
    nat, _ = E.emit_with_bounds(c, P, check="native")
    assert "decide +kernel" not in nat and "native_decide" in nat
    assert nat == E.native(kern)
    r = audit(tmp_path, project.spec_lean(P), nat)                     # strict: refused
    assert r.returncode != 0 and "native_decide" in r.stdout
    r = subprocess.run([sys.executable, str(REPO / "scripts/audit_cert.py"), "--strict",
                        "--allow-native", str(tmp_path / "Spec.lean"),
                        str(tmp_path / "Cert.lean")], capture_output=True, text=True)
    assert r.returncode == 0 and "native_decide allowed" in r.stdout, r.stdout
    # native_decide never passes in Spec.lean (model profile), even with --allow-native
    (tmp_path / "Spec.lean").write_text(project.spec_lean(P) + "\nexample : 1 = 1 := by native_decide\n")
    r = subprocess.run([sys.executable, str(REPO / "scripts/audit_cert.py"), "--allow-native",
                        str(tmp_path / "Spec.lean")], capture_output=True, text=True)
    assert r.returncode != 0


def test_native_axiom_patterns():
    import re
    from dynacert.cli import native_patterns
    pats = native_patterns(["native_probe._native.native_decide.ax_1_1"])
    ok = lambda x: any(re.fullmatch(p, x) for p in pats)  # noqa: E731
    assert ok("Cert.B0._native.native_decide.ax_1") and ok("Cert.link._native.native_decide.ax_1_3")
    assert not ok("sorryAx") and not ok("Cert.B0._native.native_decide.bogus")


def test_check_flag_parses():
    from dynacert.cli import parser
    for verb in ("prove", "check", "maximize"):
        args = [verb, "a.mo", "b.mo", "--check", "native"] + (
            ["--scale", "d"] if verb == "maximize" else [])
        assert parser().parse_args(args).check == "native"
    assert parser().parse_args(["prove", "a.mo", "b.mo"]).check == "kernel"
