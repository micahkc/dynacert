"""Fast tests for benchmarks/arch (SpaceEx exporter) and benchmarks/scaling (model family)."""

from __future__ import annotations

import itertools
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]
ARCH = ROOT / "benchmarks" / "arch"
SCALING = ROOT / "benchmarks" / "scaling"
sys.path.insert(0, str(ARCH))
sys.path.insert(0, str(SCALING))

import family  # noqa: E402
import spaceex as sx  # noqa: E402


def _random_model(seed=0, params=0, tv=False):
    rng = np.random.default_rng(seed)
    n, m, p = 5, 2, 2
    A = np.round(rng.normal(size=(n, n)), 6) - 3 * np.eye(n)
    A[0, 1] = 0.0
    B = np.round(rng.normal(size=(n, m)), 6)
    C = np.round(rng.normal(size=(p, n)), 6)
    ps = [(f"th{i}", -0.5 + i, 1.25 + i, np.round(rng.normal(size=(n, n)), 6) * (rng.random((n, n)) < 0.3))
          for i in range(params)]
    return sx.LinearModel("rnd", A, B, C, -np.ones(n) * 0.1, np.ones(n) * 0.2, [-1, 0.5],
                          [1, 2.5], c=np.round(rng.normal(size=n), 6), params=ps, T=7.5,
                          time_varying_params=tv)


@pytest.mark.parametrize("params,tv", [(0, False), (2, False), (1, True)])
def test_spaceex_roundtrip(params, tv):
    mdl = _random_model(params=params, tv=tv)
    text = sx.to_xml(mdl)
    root = ET.fromstring(text)            # well-formed
    assert root.tag.endswith("sspaceex")
    comps = [c.get("id") for c in root]
    assert comps == ["core_component", "system"]
    back = sx.parse_xml(text, param_ranges={p[0]: (p[1], p[2]) for p in mdl.params})
    assert back.states == mdl.states and back.inputs == mdl.inputs and back.outputs == mdl.outputs
    np.testing.assert_array_equal(back.A, mdl.A)
    np.testing.assert_array_equal(back.B, mdl.B)
    np.testing.assert_array_equal(back.C, mdl.C)
    np.testing.assert_array_equal(back.c, mdl.c)
    np.testing.assert_array_equal(back.u_lo, mdl.u_lo)
    np.testing.assert_array_equal(back.u_hi, mdl.u_hi)
    for (n1, _, _, A1), (n2, _, _, A2) in zip(mdl.params, back.params):
        assert n1 == n2
        np.testing.assert_array_equal(A1, A2)


def test_spaceex_cfg():
    mdl = _random_model(params=1)
    cfg = sx.to_cfg(mdl)
    init = re.search(r'initially = "(.*)"', cfg).group(1)
    assert "-0.1 <= x1 <= 0.2" in init and "stoptime == 7.5" in init
    assert "-0.5 <= th0 <= 1.25" in init            # constant parameter: in the initial set
    assert "time-horizon = 7.5" in cfg


def test_parse_linear():
    assert sx.parse_linear("x1 - 2.5e-3*x2 + 3*u1*1") == {("x1",): 1.0, ("x2",): -2.5e-3, ("u1",): 3.0}
    assert sx.parse_linear("-x1 + 0.5") == {("x1",): -1.0, (): 0.5}
    with pytest.raises(ValueError):
        sx.parse_linear("sin(x1)")


def test_affine_from_vertices():
    rng = np.random.default_rng(1)
    A0, A1, A2 = (rng.normal(size=(3, 3)) for _ in range(3))
    ranges = [(0.5, 1.5), (-1.0, 2.0)]
    verts = [A0 + a * A1 + b * A2 for a, b in itertools.product(*ranges)]
    base, terms = sx.affine_from_vertices(verts, ranges)
    assert sorted(S for S, _ in terms) == [(0,), (1,)]
    M = dict(terms)
    np.testing.assert_allclose(M[(0,)], A1, atol=1e-12)
    np.testing.assert_allclose(M[(1,)], A2, atol=1e-12)
    np.testing.assert_allclose(base, A0 + 0.5 * A1 - 1.0 * A2, atol=1e-12)


def test_published_building_agrees_with_model():
    pub = ARCH / "models" / "published" / "build_48.xml"
    ours = ARCH / "models" / "building48.xml"
    if not (pub.exists() and ours.exists()):
        pytest.skip("run benchmarks/arch/fetch.py first")
    a = sx.parse_xml(pub.read_text(encoding="iso-8859-1"))
    b = sx.parse_xml(ours.read_text(encoding="iso-8859-1"))
    assert a.n == b.n == 48 and a.inputs == b.inputs == ["u1"]
    # the published file rounds to 5 significant digits
    assert np.abs(a.A - b.A).max() <= 2e-5 * np.abs(b.A).max()
    np.testing.assert_allclose(a.C, b.C)


def test_benchmark_definitions():
    if not (ARCH / "models" / "iss270.xml").exists():
        pytest.skip("run benchmarks/arch/fetch.py first")
    import benchmarks as bm
    bs = {b.name: b for b in bm.all_benches(include_dc1=False)}
    assert set(bs) == {"BLDF01", "BLDC01", "ISSF01", "HEAT01", "PLAN01"}
    assert bs["ISSF01"].model.n == 270 and bs["HEAT01"].model.n == 125
    assert bs["HEAT01"].model.x0_hi.sum() == pytest.approx(1.1 * 12)   # 3 x 2 x 2 hot block
    assert len(bs["PLAN01"].model.vertices()) == 2
    np.testing.assert_allclose(bs["PLAN01"].model.vertices()[1], bm.PLATOON_AC)
    j = bm.bench_json(bs["BLDF01"])
    assert j["C"][0][24] == 1.0 and len(j["x0_lo"]) == 48


# --- the scaling family --------------------------------------------------------------------

def _matrices_from_mo(src: str):
    """A and B from the generated equations (independent of rumoca)."""
    import sympy as sp

    params = dict(re.findall(r"parameter Real (\w+) = ([\d.eE+-]+)", src))
    states = re.findall(r"^  Real (\w+)\(start", src, re.M)
    inputs = re.findall(r"^  input Real (\w+)", src, re.M)
    rows = dict(re.findall(r"der\((\w+)\) = (.*);", src))
    syms = {s: sp.Symbol(s) for s in states + inputs + list(params)}
    A = np.zeros((len(states), len(states)))
    B = np.zeros((len(states), len(inputs)))
    for i, x in enumerate(states):
        e = sp.sympify(rows[x], locals=syms).subs({syms[k]: float(v) for k, v in params.items()})
        e = sp.expand(e)
        for j, y in enumerate(states):
            A[i, j] = float(e.coeff(syms[y]))
        for j, u in enumerate(inputs):
            B[i, j] = float(e.coeff(syms[u]))
    return A, B


@pytest.mark.parametrize("N", [1, 2, 5])
def test_chain_family(N):
    name, src = family.chain(N)
    assert name == f"ScaleChain{N}"
    assert src.count("__Dynacert(certify)") == 1 and src.count("disturbance(bound") == 1
    A, B = _matrices_from_mo(src)
    A_ref, B_ref = family.matrices("chain", N)
    np.testing.assert_allclose(A, A_ref)
    np.testing.assert_allclose(B, B_ref)
    assert max(np.linalg.eigvals(A).real) < 0


def test_chain_conditioning():
    _, src = family.chain(4, stiffness_spread=100.0)
    A, _ = _matrices_from_mo(src)
    np.testing.assert_allclose(A, family.matrices("chain", 4, stiffness_spread=100.0)[0])
    assert np.linalg.cond(A) > np.linalg.cond(family.matrices("chain", 4)[0])


@pytest.mark.parametrize("N,k", [(3, 0), (4, 2), (5, 5)])
def test_ring_family(N, k):
    name, src = family.ring(N, k)
    assert src.count("uncertain(min") == k
    A, B = _matrices_from_mo(src)
    A_ref, B_ref = family.matrices("ring", N, k)
    np.testing.assert_allclose(A, A_ref)
    np.testing.assert_allclose(B, B_ref)
    # identical carts: A commutes with the cyclic shift of the carts
    perm = np.roll(np.eye(N), 1, axis=0)
    Pm = np.kron(np.eye(2), perm)
    np.testing.assert_allclose(Pm @ A @ Pm.T, A)


def test_ring_rejects_bad_sizes():
    with pytest.raises(ValueError):
        family.ring(2, 0)
    with pytest.raises(ValueError):
        family.ring(4, 5)
