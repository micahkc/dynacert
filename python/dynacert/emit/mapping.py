"""From the search's `Model` (rumoca sympy export, with algebraics) to the `Problem`'s symbols.

The searches return channels and coordinates as sympy expressions in the model's symbols
(states, inputs, algebraic variables such as `s_z` or `q0`). The Problem has algebraics
substituted and its own index order. `ModelMap.conv(e)` inlines the model's algebraic
definitions and renames states/inputs to the Problem's `x i` / `w j`, with parameters replaced
by their values; it is the same substitution the claim generator performs, so the emitted link
identity is checked against exactly the Problem's right-hand side.
"""

from __future__ import annotations

from fractions import Fraction

import sympy as sp

from ..claim.problem import Problem
from .expr import symbols
from .handbuilt import param_values


def _local(name: str, prefix: str) -> str:
    return name[len(prefix) + 1:] if prefix and name.startswith(prefix + ".") else name


class ModelMap:
    def __init__(self, P: Problem, model, prefix: str | None = None):
        self.P, self.model = P, model
        if prefix is None:   # infer: the common `plant.` prefix of the Problem's state names
            heads = {s.split(".", 1)[0] for s in P.state_names if "." in s}
            prefix = heads.pop() if len(heads) == 1 and all("." in s for s in P.state_names) \
                else ""
        self.prefix = prefix
        self.xs, self.ws, self.ps = symbols(P.n, P.m, P.k)
        sidx = {_local(s, prefix): i for i, s in enumerate(P.state_names)}
        widx = {_local(s, prefix): j for j, s in enumerate(P.input_names)}
        sidx.update({s: i for i, s in enumerate(P.state_names)})     # exact names first
        widx.update({s: j for j, s in enumerate(P.input_names)})
        sub = {}
        for v in model.states:
            if v.name not in sidx:
                raise KeyError(f"model state {v.name} is not a Problem state")
            sub[v.symbol] = self.xs[sidx[v.name]]
        for v in model.inputs:
            if v.name in widx:
                sub[v.symbol] = self.ws[widx[v.name]]
        pv = param_values(model)
        for v in model.params:
            if v.name in pv:
                q = pv[v.name]
                sub[v.symbol] = sp.Rational(q.numerator, q.denominator)
        self.sub = sub
        algs = {a.symbol for a in model.algebraics}
        self.alg = {e.lhs: e.rhs for e in model.equations_flat() if e.lhs in algs}
        self.state_index = {v.name: sidx[v.name] for v in model.states}
        self.input_index = {v.name: widx[v.name] for v in model.inputs if v.name in widx}

    def conv(self, e):
        e = sp.sympify(e)
        for _ in range(len(self.alg) + 2):
            e2 = e.xreplace(self.alg)
            if e2 == e:
                break
            e = e2
        e = e.xreplace(self.sub)
        return e.replace(lambda a: a.is_Float, lambda a: sp.nsimplify(a, rational=True))

    def row(self, e) -> list[Fraction]:
        """Coefficients over the Problem's states of an expression linear in them."""
        e = sp.expand(self.conv(e))
        out = []
        for x in self.xs:
            c = sp.diff(e, x)
            if c.free_symbols:
                raise ValueError(f"{e} is not linear in the states")
            out.append(Fraction(int(sp.Rational(c).p), int(sp.Rational(c).q)))
        rest = sp.expand(e - sum(sp.Rational(c.numerator, c.denominator) * x
                                 for c, x in zip(out, self.xs)))
        if rest != 0:
            raise ValueError(f"{e} is not linear (constant {rest})")
        return out
