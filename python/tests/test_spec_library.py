"""D2: the DynaCert Modelica library, the spec reader and the front end.

Run: PYTEST_DISABLE_PLUGIN_AUTOLOAD=1 /usr/bin/python3 -m pytest python/tests/test_spec_library.py
"""

from __future__ import annotations

import math
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from dynacert import frontend
from dynacert.spec import read as rd
from dynacert.spec import sets

REPO = Path(__file__).resolve().parents[2]
LIB = REPO / "modelica" / "DynaCert"
EX = REPO / "examples" / "ClosedLoop"
FIX = REPO / "python" / "tests" / "fixtures" / "ClosedLoop"
BLOCK_TESTS = ["IntervalTest", "VaryingIntervalTest", "BoxTest", "PeakBoundedTest",
               "BallBoundedTest", "ReferenceTest", "GuaranteeTest"]

rumoca = pytest.importorskip("rumoca")


def _sim(file, model, roots, T=2.0):
    s = rumoca.Session(roots=[str(r) for r in roots])
    m = s.load(str(file), model=model)
    return m.simulate((0.0, T), dt=0.01)


def col(r, n):
    return np.asarray(r[n], float)


# ---- the library simulates in rumoca ---------------------------------------------------------

@pytest.fixture(scope="module")
def sims():
    return {m: _sim(LIB / "package.mo", f"DynaCert.Examples.{m}", []) for m in BLOCK_TESTS}


def test_interval_values(sims):
    r = sims["IntervalTest"]
    t, x = np.asarray(r.time), col(r, "x")
    # nominal 0.2 (midpoint), min 0.1, max 0.3
    assert np.allclose(x, np.exp(-0.6 * t), atol=1e-4)


def test_varying_interval_signals(sims):
    r = sims["VaryingIntervalTest"]
    for n in ("nom.y", "step.y", "sine.y", "square.y"):
        y = col(r, n)
        assert y.min() >= -1 - 1e-9 and y.max() <= 2 + 1e-9, n
    assert np.allclose(col(r, "nom.y"), 0.5)
    assert set(np.round(col(r, "square.y"), 9)) == {-1.0, 2.0}


def test_box_corners(sims):
    r = sims["BoxTest"]
    first = lambda n: col(r, n)[0]   # noqa: E731
    assert [first("x[1]"), first("x[2]")] == [0, 0]
    assert [first("y[1]"), first("y[2]")] == [-1, -2]
    assert [first("z[1]"), first("z[2]")] == [1, 2]


def test_peak_bounded_signals(sims):
    r = sims["PeakBoundedTest"]
    for n, b in (("nom.y", 0.5), ("step.y", 0.5), ("sine.y", 0.5), ("square.y", 0.5),
                 ("w[1].y", 0.1), ("w[2].y", 0.2)):
        assert np.abs(col(r, n)).max() <= b + 1e-9, n
    assert np.abs(col(r, "sine.y")).max() > 0.49
    assert np.allclose(col(r, "nom.y"), 0)


def test_ball_bounded_norm(sims):
    r = sims["BallBoundedTest"]
    for n, k in (("step", 2), ("sine", 3), ("square", 1)):
        y = np.stack([col(r, f"{n}.y[{i}]") for i in range(1, k + 1)])
        assert np.linalg.norm(y, axis=0).max() <= 1 + 1e-9, n


def test_reference_chain(sims):
    r = sims["ReferenceTest"]
    t = np.asarray(r.time)
    y1, y2, y3 = (col(r, f"sine.y[{k}]") for k in (1, 2, 3))
    assert y1[0] == 0 and y2[0] == 1                 # start, derStart
    # each output is the derivative of the previous one: y_k(t) = y_k(0) + int_0^t y_{k+1}
    integral = lambda y: np.concatenate([[0], np.cumsum(np.diff(t) * (y[1:] + y[:-1]) / 2)])  # noqa: E731
    assert np.allclose(y1, y1[0] + integral(y2), atol=1e-3)
    assert np.allclose(y2, y2[0] + integral(y3), atol=1e-3)
    assert np.allclose(col(r, "nom.y[1]"), 1)
    assert np.allclose(col(r, "env.margin[2]"), 2 - np.abs(y2))


def test_guarantee_margins(sims):
    r = sims["GuaranteeTest"]
    x = col(r, "x")
    assert np.allclose(col(r, "b.margin"), 1 - np.abs(x))
    assert np.allclose(col(r, "up.margin"), 1 - x)
    assert np.allclose(col(r, "low.margin"), x + 1)


def test_closed_loop_tracking_simulates_in_rumoca():
    r = _sim(EX / "ClosedLoopTracking.mo", "ClosedLoopTracking",
             [LIB, EX / "ClosedLoop.mo", EX / "ClosedLoopEnvelope.mo"], T=10)
    assert np.allclose(col(r, "e.u"), col(r, "plant.x") - col(r, "ref.y[1]"))
    assert (col(r, "e.margin") >= 0).all()


# ---- and in OpenModelica ---------------------------------------------------------------------

@pytest.mark.skipif(shutil.which("omc") is None, reason="omc not installed")
def test_openmodelica(tmp_path):
    models = [f"DynaCert.Examples.{m}" for m in BLOCK_TESTS] + ["ClosedLoopEnvelope",
                                                                 "ClosedLoopTracking"]
    lines = [f'loadFile("{LIB / "package.mo"}"); getErrorString();']
    lines += [f'loadFile("{EX / f}"); getErrorString();'
              for f in ("ClosedLoop.mo", "ClosedLoopEnvelope.mo", "ClosedLoopTracking.mo")]
    lines += [f'r := simulate({m}, stopTime=2.0, outputFormat="csv"); r.resultFile; '
              'getErrorString();' for m in models]
    (tmp_path / "run.mos").write_text("\n".join(lines))
    out = subprocess.run(["omc", "run.mos"], cwd=tmp_path, capture_output=True, text=True,
                         timeout=900).stdout
    assert "Error" not in out, out
    for m in models:
        assert (tmp_path / f"{m}_res.csv").exists(), m


# ---- the reader ------------------------------------------------------------------------------

def test_reader_closed_loop_tracking():
    s = rd.load(EX / "ClosedLoopTracking.mo")
    assert (s.model, s.plant, s.plant_class, s.library_version) == \
        ("ClosedLoopTracking", "plant", "ClosedLoop", "0.1.0")
    assert s.horizon is None
    c, x0, d, ref = s.assumptions
    assert c == sets.Interval("c", "plant.c", Fraction(1, 10), Fraction(3, 10), Fraction(1, 5))
    assert x0 == sets.Box("x0", ("plant.x", "plant.v"), (Fraction(-1, 10),) * 2,
                          (Fraction(1, 10),) * 2, (0, 0))
    assert d == sets.PeakBounded("d", ("plant.d",), (1,))
    assert ref == sets.Reference("ref", ("plant.x_ref", "plant.v_ref", "plant.a_ref"), 2,
                                 (0, 0))
    assert s.guarantees == [sets.Bound("e", "e.u", 1, "REQ-12")]
    assert s.expressions == {"e.u": "plant.x - plant.x_ref"}
    assert s.sampling == {"c": "Uniform", "x0": "Uniform", "d": "Uniform"}


def test_reader_connect_form():
    """The spec text's `connect(d.y, plant.d)` (rumoca accepts it; OMC needs a connector)."""
    s = rd.load(FIX / "ClosedLoopTracking.mo")
    assert s.of(sets.PeakBounded) == [sets.PeakBounded("d", ("plant.d",), (1,))]


VPLANT = """model VPlant
  parameter Real a = 1;
  input Real w[2];
  input Real u;
  input Real b[2];
  input Real r;
  input Real dr;
  Real x[2](each start = 0, each fixed = true);
  Real s "sum";
equation
  s = x[1] + x[2];
  der(x[1]) = -a*x[1] + w[1] + u + b[1];
  der(x[2]) = -x[2] + w[2] + r + dr + b[2];
end VPlant;
"""

VSPEC = """model VSpec
  DynaCert.Assume.PeakBounded w[2](bound = {0.1, 0.2});
  DynaCert.Assume.VaryingInterval u(min = -1, max = 1);
  DynaCert.Assume.BallBounded ball(n = 2, radius = 0.5);
  DynaCert.Assume.Interval a(min = 0.5, max = 2, distribution = DynaCert.Types.Distribution.Vertices);
  DynaCert.Assume.Box x0(min = {-1, -1}, max = {1, 1});
  DynaCert.Assume.Reference ref(order = 1, start = 0.5);
  DynaCert.Assume.ReferenceEnvelope env(bounds = {1, 0.5});
  DynaCert.Horizon horizon(T = 5);
  VPlant plant(a = a.value, x(start = x0.value), w = w.y);
  DynaCert.Guarantee.Upper up(limit = 3, id = "U1");
  DynaCert.Guarantee.Lower lo(limit = -3, id = "L1");
  DynaCert.Guarantee.Bound sum(limit = 4, id = "B1");
equation
  plant.u = 2 * u.y;
  connect(ball.y, plant.b);
  plant.r = ref.y[1];
  plant.dr = ref.y[2];
  connect(ref.y, env.u);
  up.u = plant.x[1] + ref.y[1];
  lo.u = plant.x[2];
  connect(plant.s, sum.u);
end VSpec;
"""


@pytest.fixture
def vspec(tmp_path):
    (tmp_path / "VPlant.mo").write_text(VPLANT)
    (tmp_path / "VSpec.mo").write_text(VSPEC)
    return tmp_path / "VSpec.mo"


def test_reader_every_block(vspec):
    s = rd.load(vspec)
    A = {type(a).__name__: a for a in s.assumptions}
    assert A["PeakBounded"] == sets.PeakBounded("w", ("plant.w[1]", "plant.w[2]"),
                                                (Fraction(1, 10), Fraction(1, 5)))
    assert A["VaryingInterval"] == sets.VaryingInterval("u", "u.y", -1, 1)   # not an alias
    assert A["BallBounded"] == sets.BallBounded("ball", ("plant.b[1]", "plant.b[2]"),
                                                Fraction(1, 2))
    assert A["Interval"] == sets.Interval("a", "plant.a", Fraction(1, 2), 2, Fraction(5, 4))
    assert A["Box"].targets == ("plant.x[1]", "plant.x[2]")
    assert A["Reference"] == sets.Reference("ref", ("plant.r", "plant.dr"), 1, (Fraction(1, 2),))
    assert A["ReferenceEnvelope"] == sets.ReferenceEnvelope("env", "ref", (1, Fraction(1, 2)))
    assert s.horizon == 5
    assert s.sampling["a"] == "Vertices"
    G = {g.name: g for g in s.guarantees}
    assert G["up"] == sets.Upper("up", "up.u", 3, "U1")
    assert G["lo"] == sets.Lower("lo", "plant.x[2]", -3, "L1")
    assert G["sum"] == sets.Bound("sum", "plant.s", 4, "B1")
    assert s.expressions == {"up.u": "plant.x[1] + plant.r"}


def test_reader_errors(tmp_path):
    (tmp_path / "VPlant.mo").write_text(VPLANT)
    bad = VSPEC.replace("x(start = x0.value), ", "")
    (tmp_path / "Bad.mo").write_text(bad.replace("model VSpec", "model Bad")
                                     .replace("end VSpec", "end Bad"))
    with pytest.raises(rd.SpecError, match="x0.*start"):
        rd.load(tmp_path / "Bad.mo")
    bad2 = VSPEC.replace("  lo.u = plant.x[2];\n", "")
    (tmp_path / "Bad2.mo").write_text(bad2.replace("model VSpec", "model Bad2")
                                      .replace("end VSpec", "end Bad2"))
    # an unset guarantee input leaves the model unbalanced: rumoca rejects it
    with pytest.raises(rd.SpecError, match="unbalanced"):
        rd.load(tmp_path / "Bad2.mo")


def test_parser_and_helpers():
    flat = rd.parse_flat("class M\n  parameter Real[2] 'p.v' = {(-0.1), 2/4};\n"
                         "  parameter Real 'p.s' = sum({'p.v'[i] * 2 for i in 1:2});\n"
                         "  Real x(start = 0, fixed = true);\nequation\n"
                         "  for k in 1:2 loop\n    der(x) = -x;\n  end for;\n"
                         "  if 'p.s' > 0 then\n    x = 1;\n  else\n    x = 2;\n  end if;\n"
                         "end M;\n")
    ev = rd.Evaluator(flat)
    assert ev.name("p.v") == [Fraction(-1, 10), Fraction(1, 2)]
    assert ev.name("p.s") == Fraction(4, 5)
    assert [e[0] for e in flat.equations] == ["for", "ifeq"]
    text = "package P\n  model A\n    Real x;\n  end A;\nend P;\n"
    assert rd.enclosing_class(text, text.index("Real")) == "P.A"
    assert rd.infer_model(EX / "ClosedLoopTracking.mo") == "ClosedLoopTracking"


# ---- the front end ---------------------------------------------------------------------------

def test_frontend_closed_loop_tracking():
    p = frontend.load(EX / "ClosedLoopTracking.mo")
    m = p.model
    roles = {v.name: v.role for v in m.variables}
    assert roles == {"plant.m": "parameter", "plant.c": "parameter", "plant.k": "parameter",
                     "plant.kp": "parameter", "plant.kd": "parameter",
                     "plant.x_ref": "input", "plant.v_ref": "input", "plant.a_ref": "input",
                     "plant.d": "input", "plant.x": "state", "plant.v": "state",
                     "plant.u_ff": "algebraic", "plant.F": "algebraic", "plant.e": "algebraic",
                     "plant.ev": "algebraic", "e.u": "output"}
    assert m.var("plant.c").binding == Fraction(1, 5)
    assert p.outputs == {"e": "e.u"}
    eq = m.equations[-1]
    assert str(eq.lhs) == "e.u" and str(eq.rhs) == "plant.x - plant.x_ref"
    for t in [*p.spec.assumptions[0:1]]:
        assert m.find(t.target) is not None


def test_frontend_every_block(vspec):
    p = frontend.load(vspec)
    roles = {v.name: v.role for v in p.model.variables}
    for n in ("plant.w", "plant.b", "plant.r", "plant.dr", "u.y"):
        assert roles[n] == "input", n
    assert roles["plant.u"] == "algebraic" and roles["up.u"] == "output"
    assert "sum.u" not in roles and "lo.u" not in roles      # aliases of plant variables
    assert p.model.var("plant.a").binding == Fraction(5, 4)
    assert not any(n.startswith(("ref.", "env.", "ball.", "w[", "x0.", "horizon."))
                   for n in roles)


def test_frontend_feeds_a_method(tmp_path):
    """End to end: the LMI method certifies tracking and velocity error under the envelope."""
    for f in ("ClosedLoop.mo", "ClosedLoopEnvelope.mo"):
        shutil.copy(EX / f, tmp_path / f)
    (tmp_path / "Both.mo").write_text(
        "model Both\n  extends ClosedLoopEnvelope;\n"
        '  DynaCert.Guarantee.Bound e(limit = 1.0, id = "REQ-12");\n'
        '  DynaCert.Guarantee.Bound ev(limit = 2.0, id = "REQ-13");\nequation\n'
        "  e.u = plant.x - ref.y[1];\n  connect(plant.ev, ev.u);\nend Both;\n")
    p = frontend.load(tmp_path / "Both.mo")
    try:
        from dynacert.methods import contract
        import dynacert.methods  # noqa: F401
        lmi = next(m for m in contract.portfolio() if m.name == "lmi")
    except (ImportError, StopIteration):
        pytest.skip("the lmi method is not available")
    assert lmi.applies(p.model, p.spec).ok
    c = lmi.search(p.model, p.spec)
    assert c.bounds["REQ-12"] <= 1 and c.bounds["REQ-13"] <= 2
