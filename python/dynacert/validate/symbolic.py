"""The model as an explicit ODE for simulation, from rumoca's sympy export (untrusted).

`ScalarModel` lists every array element as its own scalar (`d[1]`, `K[1,2]`, the symbols
rumoca's export already uses), and `explicit` eliminates derivatives and algebraic variables:

    ẋ = f(t, x, u, θ),    y = g(t, x, u, θ)

with the parameters of `Assume.Interval` blocks (θ) kept symbolic, so one elimination serves
every sampled parameter value. Elimination first solves equations one unknown at a time
(rumoca's equations are almost always `der(x) = …` / `y = …`), and falls back to a joint
solve, with `if`-expressions split into modes, for the rest. Adapted from DynaCert 1's
`analysis.py`; nothing here is part of a proof.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass, field

import sympy as sp

from ..model import Model


def _entries(x) -> list:
    return list(x) if isinstance(x, sp.MatrixBase) else [x]


@dataclass
class Scalar:
    """One scalar coordinate of a model variable."""
    name: str            # `x`, `d[2]`, `K[1,2]`
    base: str            # the variable's Modelica name
    index: tuple         # 1-based index into the array (empty for a scalar)
    symbol: object
    role: str


def _elements(v) -> list[Scalar]:
    sym = v.symbol
    if not isinstance(sym, sp.MatrixBase):
        return [Scalar(v.name, v.name, (), sym, v.role)]
    out = []
    rows, cols = sym.shape
    vector = len(v.shape) == 1
    for i in range(rows):
        for j in range(cols):
            idx = (i + 1,) if vector else (i + 1, j + 1)
            name = f"{v.name}[{','.join(map(str, idx))}]"
            out.append(Scalar(name, v.name, idx, sym[i, j], v.role))
    return out


@dataclass
class ScalarModel:
    """Scalar view of a `dynacert.model.Model`."""
    model: Model
    states: list = field(default_factory=list)
    inputs: list = field(default_factory=list)
    params: list = field(default_factory=list)
    algebraics: list = field(default_factory=list)

    def __post_init__(self):
        m = self.model
        self.states = [e for v in m.states for e in _elements(v)]
        self.inputs = [e for v in m.inputs for e in _elements(v)]
        self.params = [e for v in m.params for e in _elements(v)]
        self.algebraics = [e for v in m.algebraics for e in _elements(v)]
        self.ders = [d for v in m.states for d in _entries(m.der[v.name])]
        self.by_name = {e.name: e for e in (*self.states, *self.inputs, *self.params,
                                              *self.algebraics)}

    @property
    def time(self):
        return self.model.time

    def find(self, name: str) -> Scalar | None:
        return self.by_name.get(name)

    def residuals(self) -> list:
        out = []
        for eq in self.model.equations_flat():
            if isinstance(eq, sp.Equality):
                lhs, rhs = eq.lhs, eq.rhs
                if isinstance(lhs, sp.MatrixBase) or isinstance(rhs, sp.MatrixBase):
                    out.extend(_entries(sp.Matrix(lhs) - sp.Matrix(rhs)))
                else:
                    out.append(lhs - rhs)
            else:
                out.extend(_entries(sp.sympify(eq)))
        return out

    def param_values(self, keep=()) -> dict:
        """Parameter symbol -> value, resolved through bindings to other parameters; the symbols
        in `keep` stay free."""
        keep = set(keep)
        vals = {k: v for k, v in self.model.param_values().items() if k not in keep}
        for _ in range(len(vals) + 1):
            changed = False
            for k, v in vals.items():
                nv = sp.sympify(v).xreplace(vals)
                if nv != v:
                    vals[k], changed = nv, True
            if not changed:
                break
        return vals

    def starts(self) -> list:
        """Start value expression per scalar state (0 where none is given)."""
        out = []
        for v in self.model.states:
            n = len(_elements(v))
            st = v.start
            if st is None:
                out += [sp.Integer(0)] * n
            elif isinstance(st, sp.MatrixBase):
                out += list(st)
            elif isinstance(st, (list, tuple)):
                out += [sp.sympify(s) for s in st]
            else:
                out += [sp.sympify(st)] * n
        return out


# ---- elimination ---------------------------------------------------------------------------

@dataclass
class Explicit:
    der: dict          # derivative symbol -> expression in t, states, inputs, kept params
    alg: dict          # algebraic symbol -> expression


def _sequential(residuals, unknowns):
    """Solve residuals that are linear in a single remaining unknown, one at a time. Returns
    (solutions, unsolved residuals)."""
    U = set(unknowns)
    sol: dict = {}
    pending = list(residuals)
    progress = True
    while pending and progress:
        progress = False
        rest = []
        for r in pending:
            r = sp.sympify(r).xreplace(sol) if sol else sp.sympify(r)
            us = r.free_symbols & U
            if len(us) == 1:
                (u,) = us
                c = sp.diff(r, u)
                if not (c.free_symbols & U) and c != 0:
                    val = -(r - c * u) / c
                    if val.has(u):
                        val = sp.expand(val)
                    if not val.has(u):
                        sol = {k: v.xreplace({u: val}) for k, v in sol.items()}
                        sol[u] = val
                        progress = True
                        continue
            if not us:
                continue          # already satisfied (or an identity in knowns)
            rest.append(r)
        pending = rest
    return sol, pending


def _solve_linear(residuals, unknowns):
    U = set(unknowns)
    rows, rhs = [], []
    for r in residuals:
        r = sp.expand(r)
        coeffs = [sp.diff(r, u) for u in unknowns]
        if any(c.free_symbols & U for c in coeffs):
            return None
        rest = sp.expand(r - sum(c * u for c, u in zip(coeffs, unknowns)))
        if rest.free_symbols & U:
            return None
        rows.append(coeffs)
        rhs.append(-rest)
    M = sp.Matrix(rows)
    if M.shape[0] < len(unknowns) or M.rank() < len(unknowns):
        return None
    sol = sp.linsolve((M, sp.Matrix(rhs)), unknowns)
    if not sol:
        return None
    (vals,) = sol
    return dict(zip(unknowns, vals))


def _joint(residuals, unknowns) -> dict:
    sol = _solve_linear(residuals, unknowns)
    if sol is None:
        sols = sp.solve(residuals, unknowns, dict=True, check=False, simplify=False)
        if len(sols) != 1:
            raise ValueError("equations do not determine derivatives and algebraics uniquely")
        sol = sols[0]
    missing = [u for u in unknowns if u not in sol]
    if missing:
        raise ValueError(f"underdetermined: {missing}")
    return sol


MAX_MODES = 64


def _piecewise_atoms(residuals) -> list:
    found = []
    for r in residuals:
        for pw in sp.preorder_traversal(sp.sympify(r)):
            if isinstance(pw, sp.Piecewise) and pw not in found:
                found.append(pw)
    return found


def _joint_modes(residuals, unknowns) -> dict:
    """Joint solve; an `if`-expression that hides an unknown is split into modes and merged
    back into one Piecewise per unknown."""
    U = set(unknowns)
    atoms = [pw for pw in _piecewise_atoms(residuals)
             if any(c.free_symbols & U for _, c in pw.args)]
    if not atoms:
        return _joint(residuals, unknowns)
    combos = list(itertools.product(*[range(len(pw.args)) for pw in atoms]))
    if len(combos) > MAX_MODES:
        raise ValueError(f"{len(combos)} switching modes (more than {MAX_MODES})")
    parts = []
    for choice in combos:
        rep = {pw: pw.args[k][0] for pw, k in zip(atoms, choice)}
        s = _joint([sp.sympify(r).xreplace(rep) for r in residuals], unknowns)
        conds = []
        for pw, k in zip(atoms, choice):
            cs = [c for _, c in pw.args]
            conds.append(sp.And(*[sp.Not(c) for c in cs[:k]], cs[k]))
        parts.append((s, sp.And(*conds).xreplace(s)))
    return {u: sp.Piecewise(*[(s[u], c) for s, c in parts[:-1]], (parts[-1][0][u], True))
            for u in unknowns}


def explicit(sm: ScalarModel, keep=()) -> Explicit:
    """Eliminate derivatives and algebraics, with the parameter symbols in `keep` free."""
    vals = sm.param_values(keep)
    res = [sp.sympify(r).xreplace(vals) for r in sm.residuals()]
    unknowns = list(sm.ders) + [a.symbol for a in sm.algebraics]
    sol, rest = _sequential(res, unknowns)
    if rest:
        left = [u for u in unknowns if u not in sol]
        more = _joint_modes(rest, left)
        sol = {k: v.xreplace(more) for k, v in sol.items()}
        sol.update(more)
    missing = [u for u in unknowns if u not in sol]
    if missing:
        raise ValueError(f"underdetermined: {missing}")
    # chained substitutions can leave unknowns behind; resolve to a fixed point
    U = set(unknowns)
    for _ in range(len(unknowns) + 1):
        if not any(v.free_symbols & U for v in sol.values()):
            break
        sol = {k: v.xreplace(sol) for k, v in sol.items()}
    else:
        raise ValueError("algebraic loop: cannot form an explicit ODE")
    return Explicit({d: sol[d] for d in sm.ders},
                    {a.symbol: sol[a.symbol] for a in sm.algebraics})
