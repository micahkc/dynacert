"""Hand-built `Problem`s, standing in for the claim generator (D15) until it lands.

`from_model(model, spec)` builds the `Problem` the claim generator is expected to emit for a
DynaCert 1/2 `Model` (rumoca's sympy export) and a `sets.Spec`: algebraic variables are
substituted into the right-hand sides (decisions, 2026-11-18), every parameter stays a `.param`
with its evaluated binding as the range `(v, v)` (or the `Interval` of the spec), inputs keep the
model's order, and each guarantee's target becomes an `Expr` in states, inputs and parameters.

The examples (`closed_loop_regulation`, `rdd2hover`, ...) fix the specs this package is tested on.
"""

from __future__ import annotations

import dataclasses
from fractions import Fraction
from pathlib import Path

import sympy as sp

from ..claim.problem import Expr, Guarantee, Problem
from ..spec import sets
from .expr import from_sympy

V1 = Path("/home/micah/Research/development/dynacert")
V2 = Path(__file__).resolve().parents[3]


def _frac(x) -> Fraction:
    x = sp.nsimplify(sp.sympify(x), rational=True)
    if not x.is_Rational:
        raise ValueError(f"not a rational constant: {x}")
    return Fraction(int(x.p), int(x.q))


def param_values(model) -> dict[str, Fraction]:
    """Parameter name -> exact value of its binding (bindings may use other parameters)."""
    vals = {v.symbol: sp.sympify(v.binding) for v in model.params
            if v.binding is not None and v.scalar}
    for _ in range(len(vals) + 1):
        new = {s: sp.nsimplify(sp.sympify(b).xreplace(vals), rational=True)
               for s, b in vals.items()}
        if new == vals:
            break
        vals = new
    return {v.name: _frac(vals[v.symbol]) for v in model.params if v.symbol in vals}


def _local(name: str, spec) -> str:
    p = getattr(spec, "plant", "")
    return name[len(p) + 1:] if p and name.startswith(p + ".") else name


def from_model(model, spec, *, guarantees: dict[str, tuple[str, Fraction]] | None = None,
               ) -> Problem:
    """The `Problem` for `model` under `spec`. `guarantees` overrides kind/limit per id
    (legacy specs carry `limit = inf`)."""
    states = [v for v in model.states]
    inputs = [v for v in model.inputs]
    params = [v for v in model.params if v.scalar]
    sidx = {v.symbol: i for i, v in enumerate(states)}
    widx = {v.symbol: j for j, v in enumerate(inputs)}
    pidx = {v.symbol: l for l, v in enumerate(params)}
    pval = param_values(model)
    alg_rhs = {}
    der_rhs = {}
    dsym = {d: n for n, d in model.der.items()}
    algs = {v.symbol for v in model.algebraics}
    for e in model.equations_flat():
        if e.lhs in dsym:
            der_rhs[dsym[e.lhs]] = e.rhs
        elif e.lhs in algs:
            alg_rhs[e.lhs] = e.rhs
        else:
            raise ValueError(f"equation {e} is not explicit")
    alg_expr: dict = {}

    def leaf(s):
        if s in sidx:
            return Expr.state(sidx[s])
        if s in widx:
            return Expr.input(widx[s])
        if s in pidx:
            return Expr.param(pidx[s])
        if s in alg_rhs:
            if s not in alg_expr:
                alg_expr[s] = from_sympy(alg_rhs[s], leaf)
            return alg_expr[s]
        raise ValueError(f"unknown symbol {s}")

    f = [from_sympy(der_rhs[v.name], leaf) for v in states]
    ranges = []
    unc = {_local(a.target, spec): a for a in spec.assumptions if isinstance(a, sets.Interval)}
    for v in params:
        if v.name in unc:
            a = unc[v.name]
            ranges.append((Fraction(a.min), Fraction(a.max)))
        else:
            ranges.append((pval[v.name], pval[v.name]))
    # initial states: fixed start values, or a Box
    init: list = []
    box = {}
    for a in spec.assumptions:
        if isinstance(a, sets.Box):
            for t, lo, hi in zip(a.targets, a.min, a.max):
                box[_local(t, spec)] = (Fraction(lo), Fraction(hi))
    for v in states:
        if v.name in box:
            init.append(box[v.name])
        elif v.fixed and v.start is not None:
            s0 = _frac(sp.sympify(v.start).xreplace(
                {p.symbol: sp.Rational(pval[p.name].numerator, pval[p.name].denominator)
                 for p in params if p.name in pval}))
            init.append((s0, s0))
        else:
            init.append(None)
    peak = []
    for a in spec.assumptions:
        if isinstance(a, sets.PeakBounded):
            bs = a.bound if isinstance(a.bound, (tuple, list)) else (a.bound,) * len(a.targets)
            for t, b in zip(a.targets, bs):
                peak.append((widx[model.var(_local(t, spec)).symbol], Fraction(b)))
    guar = []
    for g in spec.guarantees:
        name = _local(g.target, spec)
        v = model.var(name)
        e = leaf(v.symbol)
        kind = {"Bound": "bound", "Upper": "upper", "Lower": "lower"}[type(g).__name__]
        lim = g.limit
        if guarantees and g.id in guarantees:
            kind, lim = guarantees[g.id]
        guar.append(Guarantee(e, kind, Fraction(lim), id=g.id, name=g.name))
    P = Problem(len(states), len(inputs), len(params), f, ranges, init, guar, peak=peak,
                horizon=None if spec.horizon is None else Fraction(spec.horizon),
                state_names=[v.name for v in states], input_names=[v.name for v in inputs],
                param_names=[v.name for v in params])
    P.check()
    return P


# ------------------------------------------------------------------------------------------
# Examples
# ------------------------------------------------------------------------------------------

def _with_limits(spec, limits):
    """A copy of `spec` whose guarantees carry the given limits (`Bound` kept as is)."""
    out = dataclasses.replace(spec)
    out.guarantees = [dataclasses.replace(g, limit=float(limits[g.id][1]))
                      if g.id in limits else g for g in spec.guarantees]
    return out


def rdd2hover_model_spec():
    """DynaCert 1's Rdd2Hover export with the spec of docs/decisions.md (`methods.dc1_oracle`)."""
    from ..methods import dc1_oracle
    return dc1_oracle.from_sympy(V1 / "certs/Certs/Rdd2Hover/model_sympy.py",
                             str(V1 / "examples/aerospace/Rdd2Hover.mo"))


RDD2_LIMITS = {"e_x": ("bound", Fraction(15, 100)), "e_y": ("bound", Fraction(15, 100)),
               "e_z": ("bound", Fraction(5, 100)), "qx": ("bound", Fraction(2, 100)),
               "qy": ("bound", Fraction(2, 100))}


def rdd2hover():
    """`(Problem, Model, Spec)` for Rdd2Hover: 12 states, 6 peak-bounded inputs (0.03 / 0.15),
    zero initial state, guarantees |e_x|,|e_y| ≤ 0.15, |e_z| ≤ 0.05, |qx|,|qy| ≤ 0.02."""
    m, s = rdd2hover_model_spec()
    s = _with_limits(s, RDD2_LIMITS)
    return from_model(m, s, guarantees=RDD2_LIMITS), m, s


def from_v1(name: str, limits: dict | None = None):
    """`(Problem, Model, Spec)` from a DynaCert 1 certificate directory's sympy export.
    `limits`: guarantee id -> (kind, limit); default: each guarantee `bound` with limit 10⁶."""
    from ..methods import dc1_oracle
    d = V1 / "certs/Certs" / name
    m, s = dc1_oracle.from_sympy(d / "model_sympy.py", str(d / "source.mo"))
    lim = {g.id: ("bound", Fraction(10**6)) for g in s.guarantees}
    lim.update(limits or {})
    s = _with_limits(s, lim)
    return from_model(m, s, guarantees=lim), m, s


def closed_loop_regulation() -> Problem:
    """examples/ClosedLoop/ClosedLoop.mo regulated at rest (x_ref = v_ref = a_ref = 0, so the
    reference inputs drop out): states (x, v), input d with |d| ≤ 1, parameters
    (m, c, k, kp, kd) = (1, 0.2, 1, 2, 0.8) fixed, x(0) = v(0) = 0, guarantees |x| ≤ 1 and
    |v| ≤ 2 (ids REQ-x, REQ-v). der(v) = (u_ff − kp e − kd ev + d − c v − k x) / m with
    e = x, ev = v, u_ff = 0."""
    x, v, d = Expr.state(0), Expr.state(1), Expr.input(0)
    m_, c, k, kp, kd = (Expr.param(i) for i in range(5))
    F = Expr("sub", (Expr("neg", (Expr("mul", (kp, x)),)), Expr("mul", (kd, v))))
    dv = Expr("div", (Expr("sub", (Expr("sub", (Expr("add", (F, d)), Expr("mul", (c, v)))),
                                   Expr("mul", (k, x)))), m_))
    q = Fraction
    return Problem(
        2, 1, 5, [v, dv],
        [(q(1), q(1)), (q(1, 5), q(1, 5)), (q(1), q(1)), (q(2), q(2)), (q(4, 5), q(4, 5))],
        [(q(0), q(0)), (q(0), q(0))],
        [Guarantee(x, "bound", q(1), id="REQ-x", name="ex"),
         Guarantee(v, "bound", q(2), id="REQ-v", name="ev")],
        peak=[(0, q(1))],
        state_names=["x", "v"], input_names=["d"], param_names=["m", "c", "k", "kp", "kd"])
