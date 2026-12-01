"""The normal-form link: a `Problem`'s right-hand side, in coordinates, as `ż = A z + B ω`.

Coordinates are `z = C x` (rows of `C` over the problem's states). The signal vector `ω` lists
residual channels (sympy expressions in the problem's symbols: states `x i`, inputs `w j`; fixed
parameters substituted) followed by, or interleaved with, inputs. `link` checks the identity

    C f(p, x, w) = A (C x) + B ω(x, w)

exactly (sympy `expand`, with `√`, `sin`, `cos`, `exp` as atoms) and returns the data the Lean
link proof needs. Everything here is untrusted; the kernel re-checks the identity.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction

import sympy as sp

from ..claim.problem import Problem
from .expr import fixed_params, rat, symbols


class LinkError(Exception):
    pass


@dataclass
class Signal:
    kind: str                  # "input" | "residual"
    index: int | None = None   # input index for "input"
    expr: object = None        # sympy expression (problem symbols) for "residual"
    label: str = ""            # kind of residual ("sector", "bounded", ...), docstring only
    note: str = ""


@dataclass
class Link:
    n: int                     # states
    nz: int                    # coordinates
    C: list                    # nz × n Fractions
    A: list                    # nz × nz Fractions
    B: list                    # nz × len(signals) Fractions
    signals: list              # Signal
    xs: list = field(default_factory=list)
    ws: list = field(default_factory=list)
    ps: list = field(default_factory=list)
    zdot: list = field(default_factory=list)     # C f, sympy

    def sig_exprs(self):
        return [self.ws[s.index] if s.kind == "input" else s.expr for s in self.signals]


def _F(x) -> Fraction:
    x = sp.nsimplify(sp.sympify(x), rational=True)
    if not x.is_Rational:
        raise LinkError(f"not rational: {x}")
    return Fraction(int(x.p), int(x.q))


def rhs_sympy(P: Problem):
    xs, ws, ps = symbols(P.n, P.m, P.k)
    pv = list(ps)
    for l, v in fixed_params(P).items():
        pv[l] = rat(v)
    return xs, ws, ps, [e.to_sympy(xs, ws, pv) for e in P.f]


def link(P: Problem, C, signals: list[Signal], A=None, B=None) -> Link:
    """The link for coordinates `C` and `signals`. `A`, `B` (e.g. from the candidate) are
    checked; when absent or wrong they are solved for (coefficient matching)."""
    xs, ws, ps, f = rhs_sympy(P)
    C = [[Fraction(c) for c in row] for row in C]
    nz = len(C)
    z = [sum((rat(c) * x for c, x in zip(row, xs)), sp.Integer(0)) for row in C]
    zdot = [sp.expand(sum((rat(c) * fi for c, fi in zip(row, f)), sp.Integer(0))) for row in C]
    L = Link(P.n, nz, C, [], [], signals, xs, ws, ps, zdot)
    sig = L.sig_exprs()
    sig = [sp.expand(s) for s in sig]

    def residual(i, Ai, Bi):
        return sp.expand(zdot[i] - sum((rat(a) * zz for a, zz in zip(Ai, z)), sp.Integer(0))
                         - sum((rat(b) * s for b, s in zip(Bi, sig)), sp.Integer(0)))

    if A is not None and B is not None:
        A = [[Fraction(a) for a in r] for r in A]
        B = [[Fraction(b) for b in r] for r in B]
        if all(residual(i, A[i], B[i]) == 0 for i in range(nz)):
            L.A, L.B = A, B
            return L
    # solve row by row
    As = sp.symbols(f"_a0:{nz}")
    Bs = sp.symbols(f"_b0:{len(sig)}") if sig else ()
    A_, B_ = [], []
    for i in range(nz):
        r = sp.expand(zdot[i] - sum((a * zz for a, zz in zip(As, z)), sp.Integer(0))
                      - sum((b * s for b, s in zip(Bs, sig)), sp.Integer(0)))
        gens = sorted(r.free_symbols - set(As) - set(Bs), key=str)
        # treat function applications (sqrt, sin, ...) as generators too
        atoms = sorted(r.atoms(sp.Pow, sp.Function) - {a for a in r.atoms(sp.Pow)
                                                          if a.exp.is_Integer}, key=sp.srepr)
        poly = sp.Poly(r, *(list(gens) + atoms)) if gens or atoms else None
        eqs = poly.coeffs() if poly is not None else [r]
        sol = sp.linsolve(eqs, list(As) + list(Bs))
        if not sol:
            raise LinkError(f"coordinate {i}: C f is not A z + B ω for these signals")
        (vals,) = sol
        free = {s: 0 for v in vals for s in sp.sympify(v).free_symbols}
        vals = [_F(sp.sympify(v).subs(free)) for v in vals]
        A_.append(vals[:nz])
        B_.append(vals[nz:])
        if residual(i, A_[i], B_[i]) != 0:
            raise LinkError(f"coordinate {i}: no exact A, B")
    L.A, L.B = A_, B_
    return L


def link_multipliers(L: Link):
    """Per coordinate i, the identity to prove is `zdot_i = Σ A z + Σ B ω` with ω's definitions
    unfolded; it is a ring identity (`ring`), so no multipliers are needed. Kept for symmetry
    with DynaCert 1's `linear_combination` links over rumoca's equations."""
    return [[] for _ in range(L.nz)]
