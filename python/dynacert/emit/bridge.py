"""`Problem` -> `(Model, Spec)`: run the method searches on exactly the claim's dynamics.

The searches read a `Model` (rumoca's sympy export) and a `sets.Spec`. For a Problem built
without one (hand-built, or from the claim generator), this builds a synthetic export: one state
per `x i` with `der(x_i) = f_i`, one input per `w j`, one parameter per `p l` (bound to `lo` when
fixed, else nominal at the midpoint with an `Interval`), and one algebraic `y_i = e_i` per
guarantee whose expression is not a state. Untrusted, like the search it feeds.

Algebraic variables are already substituted in a Problem, so a nonlinear method that recognizes
atoms through algebraics (sector's `√(1 − Σx²)`) should search on the rumoca `Model` instead.
"""

from __future__ import annotations

from fractions import Fraction

import sympy as sp

from ..claim.problem import Problem
from ..model import Model, Var
from ..spec import sets
from .expr import rat


def _names(P: Problem):
    xs = P.state_names or [f"x{i}" for i in range(P.n)]
    ws = P.input_names or [f"w{j}" for j in range(P.m)]
    ps = P.param_names or [f"p{l}" for l in range(P.k)]
    return list(xs), list(ws), list(ps)


def to_model_spec(P: Problem, name: str = "Problem") -> tuple[Model, sets.Spec]:
    xn, wn, pn = _names(P)
    X = [sp.Symbol(s, real=True) for s in xn]
    W = [sp.Symbol(s, real=True) for s in wn]
    Pp = [sp.Symbol(s, real=True) for s in pn]
    D = {s: sp.Symbol(f"der_{s}", real=True) for s in xn}
    variables, eqs = [], []
    assumptions: list = []
    for l, (s, (lo, hi)) in enumerate(zip(pn, P.params)):
        lo, hi = Fraction(lo), Fraction(hi)
        mid = (lo + hi) / 2
        variables.append(Var(s, "parameter", (), Pp[l], rat(mid), None, None, None, None, None))
        if lo != hi:
            assumptions.append(sets.Interval(s, s, float(lo), float(hi), float(mid)))
    for j, s in enumerate(wn):
        variables.append(Var(s, "input", (), W[j], None, None, None, None, None, None))
    box_t, box_lo, box_hi, box_nom = [], [], [], []
    for i, s in enumerate(xn):
        b = P.init[i]
        start, fixed = None, None
        if b is not None and Fraction(b[0]) == Fraction(b[1]):
            start, fixed = rat(b[0]), True
        elif b is not None:
            start, fixed = rat((Fraction(b[0]) + Fraction(b[1])) / 2), False
            box_t.append(s)
            box_lo.append(float(b[0]))
            box_hi.append(float(b[1]))
            box_nom.append(float((Fraction(b[0]) + Fraction(b[1])) / 2))
        variables.append(Var(s, "state", (), X[i], None, start, fixed, None, None, None))
    if box_t:
        assumptions.append(sets.Box("x0", tuple(box_t), tuple(box_lo), tuple(box_hi),
                                    tuple(box_nom)))
    for i, e in enumerate(P.f):
        eqs.append(sp.Eq(D[xn[i]], e.to_sympy(X, W, Pp), evaluate=False))
    by_bound: dict = {}
    for j, b in P.peak:
        by_bound.setdefault(Fraction(b), []).append(wn[j])
    for b, ts in by_bound.items():
        assumptions.append(sets.PeakBounded(f"d_{ts[0]}", tuple(ts), (float(b),) * len(ts)))
    guarantees = []
    for i, g in enumerate(P.guar):
        if g.e.op == "state":
            target = xn[g.e.value]
        else:
            target = f"y_{g.id or i}"
            ysym = sp.Symbol(target, real=True)
            variables.append(Var(target, "algebraic", (), ysym, None, None, None, None, None,
                                 None))
            eqs.append(sp.Eq(ysym, g.e.to_sympy(X, W, Pp), evaluate=False))
        cls = {"bound": sets.Bound, "upper": sets.Upper, "lower": sets.Lower}[g.kind]
        guarantees.append(cls(g.name or target, target, float(g.limit), g.id or target))
    model = Model(name, variables, eqs, D, None, None)
    spec = sets.Spec(name, "", "", name, assumptions, guarantees,
                     None if P.horizon is None else float(P.horizon))
    return model, spec
