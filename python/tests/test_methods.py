"""D7: the ported searches against DynaCert 1's certificates (the oracle).

Inputs come from `methods.dc1_oracle` on each DynaCert 1 certificate's own sympy export
(`../dynacert/certs/Certs/<Model>/model_sympy.py`); expected bounds are the ones recorded in
its `certificates.json`. Skipped when the DynaCert 1 checkout is absent.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))   # this checkout, not DynaCert 1's

from dynacert import methods  # noqa: E402
from dynacert.methods import dc1_oracle  # noqa: E402
from dynacert.methods.common import clear_cache  # noqa: E402
from dynacert.spec import sets  # noqa: E402

CERTS = Path(__file__).resolve().parents[3] / "dynacert" / "certs" / "Certs"
pytestmark = pytest.mark.skipif(not CERTS.is_dir(), reason="DynaCert 1 checkout not found")


def problem(name):
    d = CERTS / name
    return dc1_oracle.from_sympy(d / "model_sympy.py", str(d / "source.mo"))


def old_bounds(name, method):
    idx = json.loads((CERTS / name / "certificates.json").read_text())
    (c,) = [c for c in idx["certificates"] if c["method"] == method]
    return {k: Fraction(v) for k, v in c["bounds"].items()}


def run(name, method):
    m, s = problem(name)
    meth = methods.REGISTRY[method]
    ok = meth.applies(m, s)
    assert ok, ok.reason
    cand = meth.search(m, s)
    assert cand is not None and cand.method == method
    clear_cache()
    return cand


@pytest.mark.parametrize("name,method", [
    ("ClosedLoop", "lmi"),
    ("ClosedLoop", "polyhedral"),
    ("AsymmetricDamper", "switched"),
    ("InvertedPendulumHold", "sector"),
])
def test_matches_dynacert1(name, method):
    assert run(name, method).bounds == old_bounds(name, method)


def test_symmetry_reduction_cart_ring():
    cand = run("CartRingUncertain", "lmi")
    assert cand.bounds == old_bounds("CartRingUncertain", "lmi")
    sym = cand.data["symmetry"]
    assert sym["vertices"] == len(cand.data["vertices"]) and sym["generators"]
    assert len(sym["representatives"]) < sym["vertices"]


def test_portfolio_order_and_emit():
    names = [m.name for m in methods.portfolio()]
    assert names == ["lmi", "polyhedral", "switched", "sector", "compose"]
    m, s = problem("ClosedLoop")
    with pytest.raises(NotImplementedError):
        methods.REGISTRY["lmi"].emit(None, m, s)


def test_refusals_are_readable():
    m, s = problem("ClosedLoop")
    sw = methods.REGISTRY["switched"].applies(m, s)
    assert not sw and "not a switched model" in sw.reason
    sec = methods.REGISTRY["sector"].applies(m, s)
    assert not sec and "references are not supported" in sec.reason
    m, s = problem("InvertedPendulumHold")
    lin = methods.REGISTRY["lmi"].applies(m, s)
    assert not lin and "not linear" in lin.reason
    clear_cache()


def test_dc1_oracle_spec_mapping():
    m, s = problem("ClosedLoop")
    (d,) = s.of(sets.PeakBounded)
    assert d.targets == ("d",) and d.bound == (Fraction(1),)
    (r,) = s.of(sets.Reference)
    assert r.targets == ("x_ref", "v_ref", "a_ref") and r.order == 2
    assert [g.id for g in s.guarantees] == ["e", "ev"]
    m, s = problem("CartRingUncertain")
    assert s.of(sets.Interval)


def test_bounds_follow_guarantee_kind():
    """Upper keeps b, Lower gets -b, ids are the spec's (not the output names)."""
    m, s = problem("ClosedLoop")
    s.guarantees = [sets.Upper("u", "e", 10, "e_up"), sets.Lower("l", "e", -10, "e_lo"),
                    sets.Bound("b", "ev", 1, "ev_peak")]
    cand = methods.REGISTRY["lmi"].search(m, s)
    old = old_bounds("ClosedLoop", "lmi")
    assert cand.bounds == {"e_up": old["e"], "e_lo": -old["e"], "ev_peak": old["ev"]}
    assert any("ev_peak" in n for n in cand.notes)     # 1.43 > limit 1
    clear_cache()


# --- automatic coordinate closure (DynaCert 2) ----------------------------------------------

EXAMPLES = Path(__file__).resolve().parents[2] / "examples"


def test_closure_matches_explicit_frame():
    """Guaranteeing only e: the frame closes with der(e) = v - v_ref, the coordinate DynaCert 1
    needed `certify ev` for; the e bound is DynaCert 1's."""
    m, s = problem("ClosedLoop")
    s.guarantees = [g for g in s.guarantees if g.id == "e"]
    cand = methods.REGISTRY["lmi"].search(m, s)
    assert cand.data["coords"] == ["e", "der(e)"]
    assert cand.bounds == {"e": old_bounds("ClosedLoop", "lmi")["e"]}
    clear_cache()


def test_closure_refuses_with_reason():
    """y = x - x_ref/2 is no tracking error: its second derivative keeps a_ref/2, which nothing
    bounds, so the frame cannot close."""
    import dataclasses

    import sympy as sp

    m, s = problem("ClosedLoop")
    y = sp.Symbol("y")
    e = m.var("e")
    m = dataclasses.replace(
        m, variables=m.variables + [dataclasses.replace(e, name="y", symbol=y, annotations={})],
        equations=m.equations + [sp.Eq(y, m.var("x").symbol - m.var("x_ref").symbol / 2)])
    s.guarantees = [sets.Bound("y", "y", INF, "y")]
    ok = methods.REGISTRY["lmi"].applies(m, s)
    assert not ok and "y's derivatives depend on the free reference input a_ref" in ok.reason
    clear_cache()


INF = float("inf")


@pytest.mark.skipif(not (EXAMPLES / "ClosedLoop" / "ClosedLoopTracking.mo").exists(),
                    reason="example not present")
def test_closed_loop_tracking_frontend():
    from dynacert import frontend

    p = frontend.load(EXAMPLES / "ClosedLoop" / "ClosedLoopTracking.mo")
    lmi = methods.REGISTRY["lmi"]
    assert lmi.applies(p.model, p.spec)
    cand = lmi.search(p.model, p.spec)
    assert cand.data["coords"] == ["e.u", "der(e.u)"]
    assert cand.bounds == {"REQ-12": Fraction(1349, 1445)}      # within limit 1.0
    poly = methods.REGISTRY["polyhedral"].applies(p.model, p.spec)
    assert not poly and "uncertain parameters" in poly.reason
    clear_cache()
