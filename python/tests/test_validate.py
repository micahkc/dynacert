"""Validators (D4): DynaCert 1 defects 7-12 as regressions, MA-HS-CSV, and the sampling sets.

Problems are the converted DynaCert 1 examples (`examples/converted/<Model>/`, plant + envelope +
guarantees) loaded through the normal front end (`dynacert.frontend`). Where a regression needs
a particular limit, the spec's guarantee limit is replaced. Simulations are short: small n,
coarse grids, wall-clock budgets.
"""

from __future__ import annotations

import dataclasses
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

from dynacert.spec import sets as S
from dynacert.validate import DEFAULT_T, mahscsv, replay, run, tightest
from dynacert.validate import collocation as col_mod
from dynacert.validate.sim import SympyBackend, backend as make_backend
from dynacert.validate.space import Distribution, ScenarioSpace
from dynacert.validate.symbolic import ScalarModel
from dynacert.validate.worstcase import Adjoint

CONVERTED = Path(__file__).resolve().parents[2] / "examples" / "converted"


def _rumoca():
    try:
        from dynacert.claim import rumoca_env
        rumoca_env.ensure()
        return True
    except Exception:  # noqa: BLE001
        return False


needs_rumoca = pytest.mark.skipif(not _rumoca(), reason="DynaCert 2's rumoca missing")

_cache: dict = {}


def problem(name, tmp_path_factory=None, limits=None):
    """The converted model `name` through the front end; `limits` replaces guarantee limits
    by target (`{"plant.T": 3}`)."""
    from dynacert import frontend
    if name not in _cache:
        _cache[name] = frontend.load(str(CONVERTED / name / f"{name}Guarantees.mo"))
    p = _cache[name]
    if limits:
        gs = [dataclasses.replace(g, limit=Fraction(limits[g.target]))
              if g.target in limits else g for g in p.spec.guarantees]
        p = dataclasses.replace(p, spec=dataclasses.replace(p.spec, guarantees=gs))
    return p


def with_spec(p, spec):
    return dataclasses.replace(p, spec=spec)


@pytest.fixture(autouse=True)
def _no_checkout_writes(monkeypatch, tmp_path):
    """The converted specs live in this checkout: keep `run`'s default output directory
    (`<checkout>/certs/Certs/<Spec>`) out of it."""
    import dynacert.validate as v
    monkeypatch.setattr(v, "cert_dir", lambda spec: tmp_path / "certs" / spec.model)


def space_of(p, T=None, segments=20):
    T = T if T is not None else (float(p.spec.horizon) if p.spec.horizon else 5.0)
    return ScenarioSpace(ScalarModel(p.model), p.spec, T, Distribution(segments=segments))


# ---- defect 7: initial boxes are sampled ------------------------------------------------------

@needs_rumoca
def test_defect7_initial_box_sampled(tmp_path_factory, tmp_path):
    """OvenWarmStartFunnel: T(0) in [-2, 2], xi(0) in [-1, 1]. DynaCert 1 started every run at
    rest, so its peaks (~0.17 from the disturbance) left the box unexercised."""
    p = problem("OvenWarmStartFunnel", tmp_path_factory, limits={"plant.T": 3})
    sp_ = space_of(p, T=4)
    assert [n for n, _, _ in sp_.box] == ["plant.T", "plant.xi"]
    rng = np.random.default_rng(0)
    scns = [sp_.sample(rng) for _ in range(200)]
    assert all(sp_.admissible(s) for s in scns)
    t0 = np.array([s.x0["plant.T"] for s in scns])
    assert t0.min() >= -2 and t0.max() <= 2 and np.ptp(t0) > 3.5   # spread over the box
    ev = run(p, n=20, T=4, methods=("montecarlo",), backend="sympy", out_dir=tmp_path)
    (e,) = ev.values()
    assert e.worst >= 2 - 1e-9          # the box vertex is reached (|T(0)| = 2)
    # falsification puts the start at the vertex given by the adjoint
    ev = run(p, n=0, T=4, methods=("falsify",), backend="sympy", out_dir=tmp_path,
             budget_s=60)
    (e,) = ev.values()
    assert e.worst == pytest.approx(2.0, abs=1e-9)


# ---- defect 8: the spec horizon, never a fixed default -------------------------------------

@needs_rumoca
def test_defect8_spec_horizon(tmp_path_factory, tmp_path):
    """RobotArmSwingFunnel claims [0, 2]; DynaCert 1 simulated [0, 10] (peak far larger)."""
    p = problem("RobotArmSwingFunnel", tmp_path_factory, limits={"plant.e": 1})
    ev = run(p, n=10, methods=("montecarlo",), backend="sympy", out_dir=tmp_path)
    (e,) = ev.values()
    assert e.T == 2.0 and "spec horizon" in e.horizon
    assert 0 < e.worst < 0.0057          # DynaCert 1 (fixed): 0.0056 on [0, 2]
    # explicit T overrides; "every T" uses the documented default and says so
    (e2,) = run(p, n=2, T=1.0, methods=("montecarlo",), backend="sympy").values()
    assert e2.T == 1.0 and "caller" in e2.horizon
    q = with_spec(p, dataclasses.replace(p.spec, horizon=None))
    (e3,) = run(q, n=1, methods=("montecarlo",), backend="sympy", samples=0).values()
    assert e3.T == DEFAULT_T and "every horizon" in e3.horizon and "default" in e3.horizon


# ---- defect 9: the kept (tightest) bound, whichever method produced it -----------------------

@needs_rumoca
def test_defect9_tightest_kept_bound(tmp_path_factory, tmp_path):
    p = problem("ThreeZoneRadiant", tmp_path_factory, limits={"plant.z1.T": 1})
    g = p.spec.guarantees[0]
    kept = {g.id: {"lmi": Fraction(2), "layered": Fraction(9, 10)}}
    ev = run(p, kept=kept, n=5, T=3, methods=("montecarlo",), backend="sympy", out_dir=tmp_path)
    e = ev[g.id]
    assert e.bound == Fraction(9, 10) and e.bound_source == "layered"
    assert e.margin.lo == pytest.approx((1 - 0.9) / 1)
    assert e.margin.hi == pytest.approx(1 - e.worst)
    # a kept bound below an achieved value is flagged and exported, not hidden by a looser one
    low = e.worst / 2
    kept = {g.id: {"lmi": Fraction(5), "other": Fraction(low)}}
    e = run(p, kept=kept, n=5, T=3, methods=("montecarlo",), backend="sympy",
            out_dir=tmp_path)[g.id]
    assert e.exceeds_bound and e.counterexample is not None and e.counterexample.is_file()
    # Lower guarantees: the tightest is the largest
    assert tightest("lower", {"a": 1, "b": 2}) == (Fraction(2), "b")
    assert tightest("bound", [3, Fraction(1, 2)]) == (Fraction(1, 2), None)


# ---- defect 10: collocation on array disturbances ------------------------------------------

@needs_rumoca
@pytest.mark.skipif(col_mod.available() is not None, reason="casadi/ipopt missing")
def test_defect10_collocation_array_inputs(tmp_path_factory):
    """GimbalThreeAxis has `input Real d[3]`. rumoca's to_casadi() gives rhs a 1x1 u for it;
    the scalar wrapper makes collocation work (DynaCert 1 skipped it)."""
    p = problem("GimbalThreeAxis", tmp_path_factory)
    sp_ = space_of(p, T=3, segments=12)
    fwd = SympyBackend(p, sp_)
    col = col_mod.Collocation(p, sp_, fwd)
    assert col.rhs.size1_in(2) == 3
    gid = p.spec.guarantees[0].id
    s0 = sp_.nominal_scenario()
    r0 = fwd.run(s0)
    c = col.solve(gid, 3.0, 1.0, s0, r0)
    assert c.status == "solved"
    assert sp_.admissible(c.scenario)
    y = fwd.run(c.scenario).outputs[gid]
    assert np.max(np.abs(y)) == pytest.approx(c.value, rel=0.05)
    adj = Adjoint(fwd, {gid: "bound"})
    assert adj.applicable() is None
    assert c.value >= 0.9 * adj.search(gid, tstars=4, iters=3).value
    # QuaternionAttitudeReport (array input, nonlinear): the falsifier runs collocation
    q = problem("QuaternionAttitudeReport", tmp_path_factory)
    (e,) = run(q, n=0, T=2, methods=("falsify",), backend="sympy", budget_s=90,
               segments=10).values()
    cands = [m for m, _ in e.methods["falsify"]["candidates"]]
    assert any(m.startswith("collocation") for m in cands), e.notes
    assert not any("collocation skipped" in n for n in e.notes)


# ---- defect 11: explicit `time` in the sympy simulator -------------------------------------

@needs_rumoca
def test_defect11_explicit_time(tmp_path_factory):
    p = problem("RobotArmSwingFunnel", tmp_path_factory)
    sp_ = space_of(p, segments=10)
    scn = sp_.sample(np.random.default_rng(3))
    a = SympyBackend(p, sp_).run(scn)
    gid = p.spec.guarantees[0].id
    b = make_backend(p, sp_, "rumoca").run(scn)
    ya, yb = np.max(np.abs(a.outputs[gid])), np.max(np.abs(b.outputs[gid]))
    assert ya == pytest.approx(yb, rel=1e-3)          # the two paths agree
    # the adjoint no longer refuses time-varying models
    assert Adjoint(SympyBackend(p, sp_), {gid: "bound"}).applicable() is None


# ---- defect 12: budgets finish with a partial result ---------------------------------------

@needs_rumoca
@pytest.mark.parametrize("name", ["ValveGainTwoSwitches", "GeoServicerTracking"])
def test_defect12_budget_partial_result(tmp_path_factory, name):
    p = problem(name, tmp_path_factory)
    budget = 20.0
    t0 = time.time()
    ev = run(p, n=200, seed=1, budget_s=budget, samples=0)
    spent = time.time() - t0
    assert spent < budget + 10           # finishes; DynaCert 1 ran past 500 s
    for e in ev.values():
        assert e.worst is not None and e.runs > 0
        if not e.complete:
            assert any("partial result" in n for n in e.notes)


# ---- MA-HS-CSV -------------------------------------------------------------------------------

def test_mahscsv_round_trip(tmp_path):
    t = np.array([0.0, 0.5, 0.5, 1.0])
    cols = {"time": t, "d[1]": [0.1, 0.1, -0.1, -0.1], "a b": [1e-300, math.inf, -math.inf,
                                                               math.nan],
            'q"x': [0.1 + 0.2, -0.0, 1 / 3, 2.0 ** 60]}
    f = mahscsv.write(tmp_path / "r.csv", cols)
    text = f.read_text()
    assert text.splitlines()[0] == 'time,d[1],"a b","q""x"'
    assert "INF" in text and "-INF" in text and "NaN" in text
    back = mahscsv.read(f)
    assert list(back) == list(cols)
    for k, v in cols.items():
        v = np.asarray(v, float)
        assert np.array_equal(back[k].view(np.uint64)[~np.isnan(v)],
                              v.view(np.uint64)[~np.isnan(v)])    # bit-identical
    sig, ev = mahscsv.signals(back, ["d[1]"])
    assert ev == [0.5]
    assert sig["d[1]"](0.49) == 0.1 and sig["d[1]"](0.5) == -0.1   # right-continuous
    with pytest.raises(ValueError):
        mahscsv.write(tmp_path / "bad.csv", {"time": [1.0, 0.0], "x": [0, 0]})


@needs_rumoca
def test_counterexample_replays(tmp_path_factory, tmp_path):
    """A violating run is exported and replays to the same peak from the file alone."""
    p = problem("ThreeZoneRadiant", tmp_path_factory, limits={"plant.z1.T": Fraction(1, 10)})
    ev = run(p, n=8, T=3, methods=("montecarlo",), backend="sympy", out_dir=tmp_path,
             runs_dir=tmp_path / "runs", samples=2)
    g = p.spec.guarantees[0]
    e = ev[g.id]
    assert e.margin.hi < 0 and e.verdict.value == "violated"
    cols = mahscsv.read(e.counterexample)
    assert list(cols)[0] == "time" and f"{g.name}.u" in cols and "plant.d1" in cols
    t = cols["time"]
    assert np.all(np.diff(t) >= 0) and np.any(np.diff(t) == 0)    # event rows
    r = replay(p, e.counterexample)
    assert np.max(np.abs(r.outputs[g.id])) == pytest.approx(e.worst, rel=1e-9)
    assert sorted(x.name for x in (tmp_path / "runs").glob("*.csv")) == \
        ["sample_1.csv", "sample_2.csv"]


# ---- the sets ---------------------------------------------------------------------------------

@needs_rumoca
def test_sets_ball_varying_reference(tmp_path_factory):
    """BallBounded, VaryingInterval and ReferenceEnvelope samples stay in their sets."""
    p = problem("GimbalThreeAxis", tmp_path_factory)
    spec = dataclasses.replace(p.spec, assumptions=[
        S.BallBounded("dball", tuple(f"plant.d[{i}]" for i in (1, 2, 3)), Fraction(1, 5))])
    sp_ = space_of(with_spec(p, spec), T=2)
    rng = np.random.default_rng(1)
    for _ in range(50):
        s = sp_.sample(rng)
        Z = np.column_stack([s.levels[f"plant.d[{i}]"] for i in (1, 2, 3)])
        assert np.max(np.linalg.norm(Z, axis=1)) <= 1 + 1e-12
        assert sp_.admissible(s)
    z = sp_.encode(s) * 5                                # outside, then projected back
    assert sp_.admissible(sp_.decode(z))
    ra = problem("RobotArmSwingFunnel", tmp_path_factory)
    spec = dataclasses.replace(ra.spec, assumptions=[
        S.VaryingInterval("wv", "plant.w", Fraction(1, 10), Fraction(3, 10))])
    ra2 = with_spec(ra, spec)
    sp2 = space_of(ra2)
    s = sp2.sample(rng)
    r = SympyBackend(ra2, sp2).run(s)
    assert 0.1 - 1e-12 <= r.inputs["plant.w"].min() and r.inputs["plant.w"].max() <= 0.3 + 1e-12
    # a reference with an envelope: every derivative within its bound
    ref = S.Reference("r", ("plant.w",), 0, (0,))
    env = S.ReferenceEnvelope("renv", "r", (Fraction(1, 20),))
    ra3 = with_spec(ra, dataclasses.replace(ra.spec, assumptions=[ref, env]))
    sp3 = space_of(ra3)
    for _ in range(10):
        s = sp3.sample(rng)
        assert sp3.admissible(s)
        r = SympyBackend(ra3, sp3).run(s)
        assert np.max(np.abs(r.inputs["plant.w"])) <= 0.05 + 1e-9 and r.inputs["plant.w"][0] == 0


# ---- the front end's problems (D2) ------------------------------------------------------------

REPO = Path(__file__).resolve().parents[2]


def _frontend(rel):
    from dynacert import frontend
    path = REPO / rel
    if not path.is_file():
        pytest.skip(f"{rel} not present")
    return frontend.load(str(path))


@needs_rumoca
def test_frontend_closed_loop_tracking(tmp_path):
    """The flat problem model (quoted names, inputs bound by the harness) simulates in rumoca
    and agrees with the sympy export; run() reports every guarantee and writes sample runs."""
    p = _frontend("examples/ClosedLoop/ClosedLoopTracking.mo")
    sp_ = ScenarioSpace(ScalarModel(p.model), p.spec, 2.0, Distribution(segments=8))
    assert sp_.box and sp_.params and sp_.channels and sp_.refs
    scn = sp_.sample(np.random.default_rng(0))
    a = SympyBackend(p, sp_).run(scn)
    b = make_backend(p, sp_, "rumoca").run(scn)
    for gid in a.outputs:
        assert np.max(np.abs(a.outputs[gid])) == pytest.approx(np.max(np.abs(b.outputs[gid])),
                                                              rel=1e-3)
    ev = run(p, n=8, seed=0, budget_s=25, out_dir=tmp_path / "cx", runs_dir=tmp_path / "runs",
             samples=2)
    assert set(ev) == {g.id for g in p.spec.guarantees}
    for g in p.spec.guarantees:
        e = ev[g.id]
        assert e.worst is not None and e.runs > 0 and e.backend == "rumoca"
        assert "every horizon" in e.horizon
    runs = sorted((tmp_path / "runs").glob("*.csv"))
    assert [f.name for f in runs] == ["sample_1.csv", "sample_2.csv"]
    head = mahscsv.read(runs[0])
    assert all(f"{g.name}.u" in head for g in p.spec.guarantees)


@needs_rumoca
def test_frontend_converted_box(tmp_path):
    """A D3-converted model (OvenWarmStartFunnel): the Box is sampled from the spec."""
    p = _frontend("examples/converted/OvenWarmStartFunnel/OvenWarmStartFunnelGuarantees.mo")
    (e,) = run(p, n=12, T=4, methods=("montecarlo",), out_dir=tmp_path, samples=0).values()
    assert e.backend == "rumoca" and e.worst >= 2 - 1e-9
