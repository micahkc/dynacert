"""D3: DynaCert 1 annotated models -> plant + envelope + guarantees (dynacert.convert)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import pytest

from dynacert.convert import check, convert_model, dc1, strip
from dynacert.convert.emit import mo_num

DC1 = Path("/home/micah/Research/development/dynacert")
EX = DC1 / "examples"

needs_dc1 = pytest.mark.skipif(not (EX / "ClosedLoop.mo").exists(),
                               reason="DynaCert 1 checkout not found")


def _src(name: str) -> Path:
    return next(EX.rglob(f"{name}.mo"))


# ---- pieces --------------------------------------------------------------------------------

def test_strip_keeps_everything_else():
    src = ('model M "doc" // a comment: annotation(__Dynacert(certify))\n'
           '  input Real d "dist"\n    annotation(__Dynacert(disturbance(bound = 1.0)));\n'
           '  Real e "s;x" annotation(__Dynacert(certify), Dialog(group = "a"));\n'
           'equation\n  e = d;\n'
           '  annotation(__Dynacert(horizon = 4), experiment(StopTime = 4));\n'
           'end M;\n')
    out, n = strip.strip_dynacert(src)
    assert n == 3
    assert out == ('model M "doc" // a comment: annotation(__Dynacert(certify))\n'
                   '  input Real d "dist";\n'
                   '  Real e "s;x" annotation(Dialog(group = "a"));\n'
                   'equation\n  e = d;\n'
                   '  annotation(experiment(StopTime = 4));\n'
                   'end M;\n')


def test_strip_standalone_class_annotation():
    src = "model M\n  Real x;\nequation\n  x = 1;\n  annotation(__Dynacert(horizon = 2));\nend M;\n"
    out, n = strip.strip_dynacert(src)
    assert n == 1 and out == "model M\n  Real x;\nequation\n  x = 1;\nend M;\n"


def test_exact_literals():
    assert mo_num(Fraction(828123, 1000000)) == "0.828123"
    assert mo_num(Fraction(5649, 6695)) == "5649/6695"
    assert mo_num(Fraction(-1, 4)) == "-0.25"
    assert mo_num(Fraction(3)) == "3"


# ---- the spec's running example ------------------------------------------------------------

@needs_dc1
def test_closedloop_shape(tmp_path):
    r = convert_model(EX / "ClosedLoop.mo", "ClosedLoop", tmp_path)
    assert r.ok, r.error
    d = r.outdir
    assert sorted(p.name for p in d.iterdir()) == [
        "ClosedLoop.mo", "ClosedLoopEnvelope.mo", "ClosedLoopTracking.mo", "PROVENANCE.md"]
    env = (d / "ClosedLoopEnvelope.mo").read_text()
    for line in ["model ClosedLoopEnvelope",
                 "DynaCert.Assume.PeakBounded d(bound = 1);",
                 "DynaCert.Assume.Reference ref(order = 2, start = 0, derStart = {0});",
                 "ClosedLoop plant;",
                 "plant.d = d.y;",
                 "plant.x_ref = ref.y[1];", "plant.v_ref = ref.y[2];", "plant.a_ref = ref.y[3];",
                 "end ClosedLoopEnvelope;"]:
        assert line in env
    gua = (d / "ClosedLoopTracking.mo").read_text()
    assert "model ClosedLoopTracking" in gua and "extends ClosedLoopEnvelope;" in gua
    assert 'DynaCert.Guarantee.Bound e(limit = 0.828123, id = "REQ-ClosedLoop-e")' in gua
    assert "e.u = plant.e;" in gua and "ev.u = plant.ev;" in gua
    # the plant is the original minus its annotations, and carries no DynaCert 1 spec any more
    plant = (d / "ClosedLoop.mo").read_text()
    assert "__Dynacert" not in plant
    assert plant == strip.strip_dynacert((EX / "ClosedLoop.mo").read_text())[0]
    sp = dc1.load(d / "ClosedLoop.mo", "ClosedLoop").spec
    assert not (sp.disturbances or sp.certify or sp.references or sp.uncertain or sp.initial)


@needs_dc1
def test_all_assumption_kinds_in_plant_modifier(tmp_path):
    """uncertain -> `plant(c = c.value)`, initialSet -> `x(start = x0.value[i])`."""
    r = convert_model(_src("DockingAllAnnotations"), "DockingAllAnnotations", tmp_path)
    env = (r.outdir / "DockingAllAnnotationsEnvelope.mo").read_text()
    assert "DynaCert.Assume.Interval c(nominal = 0.4, min = 0.2, max = 0.6);" in env
    assert ("DynaCert.Assume.Box x0(nominal = {0, 0}, min = {-0.1, -0.05}, max = {0.1, 0.05});"
            in env)
    assert ("DockingAllAnnotations plant(c = c.value, x(start = x0.value[1]), "
            "v(start = x0.value[2]));") in env


@needs_dc1
def test_closedloop_compiles_in_rumoca(tmp_path):
    r = convert_model(EX / "ClosedLoop.mo", "ClosedLoop", tmp_path)
    ok, msg = check.rumoca_check(r.outdir, "ClosedLoopTracking")
    assert ok, msg


@needs_dc1
def test_placeholder_is_marked(tmp_path):
    r = convert_model(_src("UnstablePlantRejected"), "UnstablePlantRejected", tmp_path)
    gua = (r.outdir / "UnstablePlantRejectedGuarantees.mo").read_text()
    assert "limit = 1000000000 /* PLACEHOLDER */" in gua and "PLACEHOLDER limit" in gua
    assert any(n.kind == "placeholder" for n in r.conversion.notes)


# ---- round trip: the 2.0 spec reader recovers DynaCert 1's assumption set ------------------

def _norm(spec, strip_plant: bool):
    """Assumptions and guarantee targets as comparable per-component facts."""
    def t(x):
        return x[len("plant."):] if strip_plant and x.startswith("plant.") else x
    F = lambda x: Fraction(x)  # noqa: E731
    out = set()
    for a in spec.assumptions:
        k = type(a).__name__
        if k == "Interval":
            out.add((k, t(a.target), F(a.min), F(a.max), F(a.nominal)))
        elif k == "Box":
            for i, tg in enumerate(a.targets):
                out.add((k, t(tg), F(a.min[i]), F(a.max[i]), F(a.nominal[i])))
        elif k == "PeakBounded":
            for tg, b in zip(a.targets, a.bound):
                out.add((k, t(tg), F(b)))
        elif k == "BallBounded":
            out.add((k, tuple(map(t, a.targets)), F(a.radius)))
        elif k == "Reference":
            out.add((k, tuple(map(t, a.targets)), a.order, tuple(F(s) for s in a.start)))
        else:
            out.add((k, repr(a)))
    for g in spec.guarantees:
        out.add(("guarantee", type(g).__name__, t(g.target)))
    out.add(("horizon", None if spec.horizon is None else F(spec.horizon)))
    return out


SAMPLE = ["ClosedLoop", "ClosedLoopUncertain", "ClosedLoopInitial", "DockingAllAnnotations",
          "GimbalThreeAxis", "PlotterXYTracking", "PendulumPID", "ThreeZoneRadiant",
          "EuclideanBallRejected", "CartRingUncertain", "OvenWarmStartFunnel"]


@needs_dc1
@pytest.mark.parametrize("name", SAMPLE)
def test_round_trip(name, tmp_path):
    legacy = pytest.importorskip("dynacert.methods.legacy")
    from dynacert.spec import read
    src = _src(name)
    r = convert_model(src, name, tmp_path)
    assert r.ok, r.error
    new = read.load(r.outdir / f"{r.conversion.guarantees_name}.mo", r.conversion.guarantees_name)
    assert new.plant == "plant" and new.plant_class == name
    _, old = legacy.load(src, name)
    assert _norm(new, True) == _norm(old, False)
    # limits are DynaCert 1's certified bounds where a certificate exists
    for g in new.guarantees:
        lim, ob = r.conversion.limits[g.target[len("plant."):]]
        if ob is not None:
            assert Fraction(g.limit) == ob.bound
