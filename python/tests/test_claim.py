"""D15: the claim generator (plant + spec -> Problem -> Spec.lean), recognition by rumoca's
class provenance (decision 5, R4), and the plant's model from rumoca's dynacert-sem export with
the claim generator's substitution as the cross-check."""

from __future__ import annotations

import os
import shutil
import subprocess
from fractions import Fraction as F
from pathlib import Path

import pytest

W = Path("/home/micah/Research/development/rumoca/rumoca-dynacert-up")
os.environ.setdefault("DYNACERT_RUMOCA_V2", str(W))
if not (Path(os.environ["DYNACERT_RUMOCA_V2"]) / "target" / "dynacert-py").is_dir():
    pytest.skip("needs DynaCert 2's rumoca build (DYNACERT_RUMOCA_V2)", allow_module_level=True)

from dynacert import claim  # noqa: E402
from dynacert.claim import provenance, sem  # noqa: E402
from dynacert.claim.build import ClaimError, cross_check  # noqa: E402
from dynacert.claim.problem import Expr  # noqa: E402
from dynacert.spec.read import SpecError  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
EX = REPO / "examples"
RDD2 = (EX / "aerospace" / "Rdd2HoverSpec.mo", EX / "aerospace" / "Rdd2Hover.mo")
MSD = (EX / "tutorial" / "MassSpringDamperSpec.mo", EX / "tutorial" / "MassSpringDamper.mo")
CLT = (EX / "ClosedLoop" / "ClosedLoopTracking.mo", EX / "ClosedLoop" / "ClosedLoop.mo")
LIB = REPO / "modelica" / "DynaCert" / "package.mo"
CAPPED = REPO / "scripts" / "lean-capped.sh"


@pytest.fixture(scope="module")
def rdd2():
    return claim.build(*RDD2)


@pytest.fixture(scope="module")
def msd():
    return claim.build(*MSD)


def _write(tmp_path, name, text, plant=True):
    d = tmp_path / "m"
    d.mkdir(exist_ok=True)
    if plant:
        (d / "Plant.mo").write_text(
            "model Plant\n  parameter Real a = 2;\n  input Real d;\n"
            "  Real x(start = 0, fixed = true);\n  Real y;\nequation\n  y = a*x;\n"
            "  der(x) = -y + d;\nend Plant;\n")
    p = d / f"{name}.mo"
    p.write_text(text)
    return p


# ---- the library -----------------------------------------------------------------------------

def test_library_has_no_annotations_and_final_internals():
    t = LIB.read_text()
    assert "__Dynacert" not in t
    for decl in ("final DynaCert.Interfaces.RealOutput y", "final DynaCert.Interfaces.RealInput u",
                 "final output Real margin", "final parameter Real value", "final Real r[order]"):
        assert decl in t


def test_block_internals_cannot_be_modified(tmp_path):
    p = _write(tmp_path, "S", "model S\n  DynaCert.Assume.PeakBounded w(bound = 1, y(start = 1));\n"
               "  Plant plant;\nequation\n  plant.d = w.y;\nend S;\n")
    with pytest.raises(SpecError, match="final|not a parameter"):
        claim.build(p)


# ---- recognition (R4) ------------------------------------------------------------------------

def test_recognition_is_by_rumoca_provenance(msd):
    kinds = {i.name: i.cls for i in provenance.recognize(msd.compiled)}
    assert kinds == {"d": "DynaCert.Assume.PeakBounded", "x": "DynaCert.Guarantee.Bound"}
    assert provenance.RECOGNIZER == "rumoca provenance"
    assert msd.compiled.provenance and {"path", "class_name", "modified_class"} <= set(
        msd.compiled.provenance[0])


@pytest.mark.parametrize("text", [
    "block MyPeak\n  extends DynaCert.Assume.PeakBounded(bound = 2);\nend MyPeak;\n"
    "model S\n  MyPeak w;\n  Plant plant;\nequation\n  plant.d = w.y;\nend S;\n",
    "block MyPeak = DynaCert.Assume.PeakBounded(bound = 2);\n"
    "model S\n  MyPeak w;\n  Plant plant;\nequation\n  plant.d = w.y;\nend S;\n",
    "block MyPeak\n  extends DynaCert.Assume.PeakBounded;\n  parameter Real extra = 1;\n"
    "end MyPeak;\nmodel S\n  MyPeak w(bound = 1);\n  Plant plant;\nequation\n  plant.d = w.y;\n"
    "end S;\n",
])
def test_extending_or_aliasing_a_block_is_rejected(tmp_path, text):
    with pytest.raises(SpecError, match="R4"):
        claim.build(_write(tmp_path, "S", text))


def test_guarantee_must_be_input_free(tmp_path):
    p = _write(tmp_path, "S", "model S\n  DynaCert.Assume.PeakBounded w(bound = 1);\n"
               "  Plant plant;\n  DynaCert.Guarantee.Bound g(limit = 1, id = \"G-1\");\nequation\n"
               "  plant.d = w.y;\n  g.u = plant.x + plant.d;\nend S;\n")
    with pytest.raises(ClaimError, match="input-free"):
        claim.build(p)


def test_unbound_plant_input_is_reported(tmp_path):
    p = _write(tmp_path, "S", "model S\n  Plant plant;\n"
               "  DynaCert.Guarantee.Bound g(limit = 1, id = \"G-1\");\nequation\n"
               "  g.u = plant.x;\nend S;\n")
    with pytest.raises(SpecError, match="unbalanced|assumption"):   # rumoca, or the builder
        claim.build(p)


def test_plant_file_must_define_the_plant():
    with pytest.raises(ClaimError, match="not defined"):
        claim.build(MSD[0], RDD2[1])


def test_algebraics_substituted_and_params_exact(tmp_path):
    p = _write(tmp_path, "S", "model S\n  DynaCert.Assume.PeakBounded w(bound = 0.5);\n"
               "  Plant plant;\n  DynaCert.Guarantee.Upper g(limit = 3, id = \"G-1\");\n"
               "equation\n  plant.d = w.y;\n  g.u = plant.y;\nend S;\n")
    P = claim.build(p).problem
    a, x, d = Expr.param(0), Expr.state(0), Expr.input(0)
    assert P.f == [Expr("add", (Expr("neg", (Expr("mul", (a, x)),)), d))]
    assert P.params == [(F(2), F(2))] and P.init == [(F(0), F(0))]
    assert P.peak == [(0, F(1, 2))] and P.guar[0].e == Expr("mul", (a, x))
    assert P.guar[0].kind == "upper" and P.model_ref == "Plant.Sem.model"


def test_interval_on_a_parameter_with_dependents_substitutes_the_binding(tmp_path):
    d = tmp_path / "m"
    d.mkdir()
    (d / "P2.mo").write_text(
        "model P2\n  parameter Real m = 2;\n  parameter Real c = 0.5/m;\n  input Real d;\n"
        "  Real x(start = 0, fixed = true);\nequation\n  der(x) = -c*x + d;\nend P2;\n")
    (d / "S2.mo").write_text(
        "model S2\n  DynaCert.Assume.Interval mI(min = 1, max = 3);\n"
        "  DynaCert.Assume.PeakBounded w(bound = 1);\n  P2 plant(m = mI.value);\n"
        "  DynaCert.Guarantee.Bound g(limit = 1, id = \"G\");\nequation\n  plant.d = w.y;\n"
        "  g.u = plant.x;\nend S2;\n")
    c = claim.build(d / "S2.mo", d / "P2.mo")
    P = c.problem
    assert P.params[0] == (F(1), F(3)) and c.substituted == ["c"] and P.model_ref is None
    assert "(.div (.const 0.5) (.param 0))" in P.to_lean()      # bind_c, rumoca's literal


# ---- the examples ----------------------------------------------------------------------------

def test_tutorial_problem(msd):
    P = msd.problem
    assert (P.n, P.m, P.k, P.g) == (2, 1, 5, 1)
    assert P.state_names == ["plant.x", "plant.v"] and P.input_names == ["plant.d"]
    assert P.param_names == ["plant.m", "plant.c", "plant.k", "plant.kp", "plant.kd"]
    assert P.params[1] == (F(1, 5), F(1, 5)) and P.init == [(F(0), F(0))] * 2
    assert P.peak == [(0, F(1))] and P.guar[0].e == Expr.state(0)
    assert msd.sem.agrees and msd.sem.alg.keys() == {"F"}
    assert P.f == msd.sem.f                                    # rumoca's trees


def test_rdd2hover_problem(rdd2):
    P = rdd2.problem
    assert (P.n, P.m, P.k, P.g) == (12, 6, 18, 5)              # every Real parameter (rumoca)
    assert P.init == [(F(0), F(0))] * 12                        # the plant's fixed starts
    assert P.peak == [(j, F(3, 100)) for j in range(3)] + [(j, F(3, 20)) for j in range(3, 6)]
    assert [(g.id, g.limit) for g in P.guar] == [
        ("RDD2-1", F(3, 20)), ("RDD2-2", F(3, 20)), ("RDD2-3", F(1, 20)),
        ("RDD2-4", F(1, 50)), ("RDD2-5", F(1, 50))]
    assert [g.e for g in P.guar] == [Expr.state(i) for i in (0, 1, 2, 6, 7)]
    assert P.params[0] == (F(980665, 100000),) * 2 and P.params[13] == (F(3, 50),) * 2
    assert P.model_ref == "Rdd2Hover.Sem.model" and rdd2.sem.agrees
    assert P.horizon is None and not P.ref


def test_closed_loop_tracking_problem():
    c = claim.build(*CLT)
    P = c.problem
    assert (P.n, P.m, P.k, P.g) == (2, 4, 5, 1)
    assert P.state_names == ["plant.x", "plant.v"]
    assert P.input_names == ["plant.x_ref", "plant.v_ref", "plant.a_ref", "plant.d"]  # rumoca's
    assert P.params[1] == (F(1, 10), F(3, 10))                  # Interval c
    assert P.init == [(F(-1, 10), F(1, 10))] * 2                # Box x0
    assert P.peak == [(3, F(1))] and P.ref == [([0, 1, 2], [F(0), F(0)])]
    g = P.guar[0]
    assert (g.id, g.kind, g.limit) == ("REQ-12", "bound", F(1))
    assert g.e == Expr("sub", (Expr.state(0), Expr.input(0)))   # x - x_ref (continuous input)
    assert P.model_ref == "ClosedLoop.Sem.model" and c.sem.agrees


def test_spec_lean_is_deterministic_and_states_the_claim(rdd2):
    a, b = claim.spec_lean(rdd2), claim.spec_lean(claim.build(*RDD2))
    assert a == b
    assert a.startswith("import Dynacert.Sem.Spec\nimport Dynacert.Sem.Notation\nimport Model.Sem\n")
    assert "def problem : Dynacert.Sem.Problem 12 6 18 5 where" in a
    assert "theorem problem_model : problem.model = Rdd2Hover.Sem.model := rfl" in a
    assert "sem% 0.5 * (q0 * p" in a                            # rumoca's literals, verbatim
    for rid in ("RDD2-1", "RDD2-2", "RDD2-3", "RDD2-4", "RDD2-5"):
        assert f"**{rid}**" in a
    assert "1 - plant.qx(t)^2 - plant.qy(t)^2 - plant.qz(t)^2 > 0  (domain of √)" in a
    assert "|plant.w_ax(t)| ≤ 0.03 for almost every t" in a and "Rdd2Hover.Sem.agrees" in a
    assert str(REPO) not in a                                   # no absolute paths


def test_cross_check(msd):
    P = msd.problem
    cross_check(P, list(P.f), P.params)
    with pytest.raises(ClaimError, match="differs"):
        cross_check(P, [P.f[1], P.f[0]])


def test_sem_parser_expands_definitions(rdd2):
    s = sem.parse(rdd2.sem.files["Rdd2Hover/Sem.lean"], "Rdd2Hover")
    assert s.params[13] == "dxy" and s.values[13] == F(3, 50)
    assert sem.same(s.bindings["dxy"], Expr("div", (Expr.const(F(3, 25)), Expr.param(1))))
    assert s.bindings["dxy"].args[0].to_lean() == "(.const 0.12)"     # rumoca's literal
    q0 = s.alg["q0"]
    assert q0.op == "sqrt" and len(s.alg) == 11

    def has(e, sub):
        return e == sub or any(has(a, sub) for a in e.args)
    assert has(s.f[6], q0) and not any(has(e, Expr.param(13)) for e in s.f[:3])


def _lean_ok():
    return shutil.which("lake") and (REPO / "lean" / ".lake" / "build").is_dir()


@pytest.mark.skipif(not _lean_ok(), reason="needs the built Lean library")
@pytest.mark.parametrize("which", ["rdd2", "msd", "clt"])
def test_golden_spec_lean_typechecks(which, tmp_path):
    """Spec.lean + Model.lean + Model/Sem.lean (rumoca's, with `agrees`) build as OUT does,
    and every expression's indices are in range (`decide`)."""
    from dynacert import cli
    spec, plant = {"rdd2": RDD2, "msd": MSD, "clt": CLT}[which]
    out = tmp_path / "out"
    cli.main(["prove", str(plant), str(spec), "-o", str(out), "-q", "--stubs"])
    log = (out / "backend" / "lake-build.log").read_text()
    assert "Build completed successfully" in log, log[-3000:]
    P = claim.build(spec, plant).problem
    wf = out / "backend" / "WF.lean"
    wf.write_text(f"import Spec\nexample : ∀ i, (problem.model.f i).WF {P.n} {P.m} {P.k} := "
                  f"by decide\nexample : ∀ i, (problem.guar i).e.WF {P.n} {P.m} {P.k} := "
                  "by decide\n")
    r = subprocess.run([str(CAPPED), "-m", "8G", "lake", "env", "lean", "backend/WF.lean"],
                       cwd=out, capture_output=True, text=True, timeout=3600)
    assert r.returncode == 0, r.stdout + r.stderr


# ---- readable Spec.lean (render.READABLE / DYNACERT_READABLE_SPEC=1) ---------------------------

GOLDEN = Path(__file__).parent / "fixtures" / "readable" / "MassSpringDamperSpec.Spec.lean"


@pytest.fixture
def readable(monkeypatch):
    monkeypatch.setenv("DYNACERT_READABLE_SPEC", "1")


def test_readable_is_on_by_default(msd, monkeypatch):
    monkeypatch.delenv("DYNACERT_READABLE_SPEC", raising=False)
    assert "sem%" in claim.spec_lean(msd)
    monkeypatch.setenv("DYNACERT_READABLE_SPEC", "0")
    assert "sem%" not in claim.spec_lean(msd)


def test_readable_golden_render(msd, readable):
    t = claim.spec_lean(msd)
    assert t == GOLDEN.read_text(), "regenerate the golden file if the change is intended"
    assert "abbrev F : Dynacert.Sem.Expr := sem% -(kp * x) - kd * v  -- plant.F  Control force" in t
    assert "model := ⟨![sem% v,\n      sem% (F + d - c * v - k * x) / m]⟩" in t
    assert "theorem problem_model : problem.model = MassSpringDamper.Sem.model := rfl" in t


def test_readable_precedence_and_escapes():
    from dynacert.claim.readable import ident, show
    x, y, z = Expr.state(0), Expr.state(1), Expr.state(2)
    nm = lambda op, i: ["x", "y", "fun"][i]       # noqa: E731
    s = lambda e: show(e, nm)[0]                   # noqa: E731
    assert s(Expr("sub", (x, Expr("sub", (y, x))))) == "x - (y - x)"
    assert s(Expr("sub", (Expr("sub", (x, y)), x))) == "x - y - x"
    assert s(Expr("mul", (Expr("neg", (x,)), y))) == "-x * y"
    assert s(Expr("neg", (Expr("mul", (x, y)),))) == "-(x * y)"
    assert s(Expr("mul", (x, Expr("neg", (y,))))) == "x * (-y)"
    assert s(Expr("pow", (Expr("neg", (x,)),), value=2)) == "(-x) ^ 2"
    assert s(Expr("neg", (Expr("pow", (x,), value=2),))) == "-x ^ 2"
    assert s(Expr("div", (x, Expr("mul", (y, x))))) == "x / (y * x)"
    assert s(Expr("sqrt", (Expr("add", (x, y)),))) == "sqrt(x + y)"
    assert s(Expr("add", (z, Expr.const(F(1, 3))))) == "«fun» + ⟪(.const (1/3 : ℚ))⟫"
    assert ident("p") == "p" and ident("end") == "«end»" and ident("a.b") == "«a.b»"


@pytest.mark.skipif(not _lean_ok(), reason="needs the built Lean library")
def test_readable_problem_is_the_same_term(tmp_path, monkeypatch):
    """The readable `problem` elaborates to exactly the constructor term `Problem.to_lean`
    writes (`rfl`), and `problem_model` still holds (the OUT build)."""
    from dynacert import cli
    monkeypatch.setenv("DYNACERT_READABLE_SPEC", "1")
    out = tmp_path / "out"
    cli.main(["prove", str(MSD[1]), str(MSD[0]), "-o", str(out), "-q", "--stubs"])
    log = (out / "backend" / "lake-build.log").read_text()
    assert "Build completed successfully" in log, log[-3000:]
    assert "sem%" in (out / "Spec.lean").read_text()
    P = claim.build(*MSD).problem
    chk = out / "backend" / "Same.lean"
    chk.write_text("import Spec\n\n" + P.to_lean("problem_raw", by_reference=False) +
                   "\n\nexample : problem = problem_raw := rfl\n")
    r = subprocess.run([str(CAPPED), "-m", "8G", "lake", "env", "lean", "backend/Same.lean"],
                       cwd=out, capture_output=True, text=True, timeout=3600)
    assert r.returncode == 0, r.stdout + r.stderr
