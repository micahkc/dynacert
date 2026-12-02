"""DynaCert 1 oracle inputs: a DynaCert 1 certificate's saved sympy export -> `(Model, Spec)`.

DynaCert 1 saved, next to each certificate, the rumoca `sympy_dae` export it searched on
(`../dynacert/certs/Certs/<Model>/model_sympy.py`). Its variables carry DynaCert 1's spec as
annotation *data* in that file (no compilation, no rumoca involved). `from_sympy` loads such a
file and maps that spec to the 2.0 data model (`dynacert.spec.sets`), so the ported searches
can be compared with DynaCert 1's certified bounds (`methods.oracle_compare`,
`tests/test_methods.py`, `emit/handbuilt.py`):

    disturbance(bound = b)              -> PeakBounded (one target per component)
    disturbance(bound = b, norm = "2")  -> BallBounded
    uncertain(min, max)                 -> Interval per component (nominal = bound value)
    initialSet(min, max)                -> Box (nominal = start value)
    reference(derivative = ..., start)  -> Reference chain r, r', ..., (order = length - 1)
    certify                             -> Bound, id = variable name, limit = +inf (placeholder)
    model annotation horizon            -> Spec.horizon

The model is the plant itself, so `Spec.plant` is "" and targets are the model's own names
(array components as `e[1]`). Everything else in DynaCert 2 reads specs from Modelica spec
files (`dynacert.frontend`, `dynacert.claim`); DynaCert 1 annotated `.mo` files are no longer
compiled (the converter that produced `examples/converted/` is retired, see
docs/conversion.md).
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import sympy as sp

from .. import model as model_mod
from ..spec import sets
from .search import scalarize
from .search import spec1

INF = float("inf")


def _components(m, name: str) -> list[str]:
    v = m.find(name)
    if v is None or v.scalar:
        return [name]
    return [e.name for e in scalarize.elements(v)]


def _per(x, n: int) -> list:
    return list(x) if isinstance(x, list) else [x] * n


def _value(expr, vals):
    try:
        e = sp.nsimplify(sp.sympify(expr).subs(vals).subs(vals), rational=True)
        return Fraction(int(e.p), int(e.q)) if e.is_Rational else None
    except (TypeError, ValueError, AttributeError, sp.SympifyError):
        return None


def to_spec(m: model_mod.Model, old: spec1.Spec, source: str = "") -> sets.Spec:
    """The 2.0 spec of a DynaCert 1 annotation spec."""
    sm = scalarize.model(m) if scalarize.has_arrays(m) else m
    vals = m.param_values()
    byname = {v.name: v for v in sm.variables}
    out = sets.Spec(model=m.name, source=source, plant="", plant_class=m.name,
                    horizon=old.horizon)
    for d in old.disturbances:
        cs = _components(m, d.name)
        if d.norm == "2":
            out.assumptions.append(sets.BallBounded(f"disturbance_{d.name}", tuple(cs),
                                                    d.bound))
        else:
            out.assumptions.append(sets.PeakBounded(f"disturbance_{d.name}", tuple(cs),
                                                    tuple(_per(d.bound, len(cs)))))
    for u in old.uncertain:
        cs = _components(m, u.name)
        for c, lo, hi in zip(cs, _per(u.lo, len(cs)), _per(u.hi, len(cs))):
            v = byname.get(c)
            nom = _value(v.binding, vals) if v is not None and v.binding is not None else None
            out.assumptions.append(sets.Interval(f"uncertain_{c}", c, lo, hi,
                                                 nom if nom is not None else (lo + hi) / 2))
    for b in old.initial:
        cs = _components(m, b.name)
        noms = []
        for c, lo, hi in zip(cs, _per(b.lo, len(cs)), _per(b.hi, len(cs))):
            v = byname.get(c)
            st = _value(v.start, vals) if v is not None and v.start is not None else None
            noms.append(st if st is not None else (lo + hi) / 2)
        out.assumptions.append(sets.Box(f"initial_{b.name}", tuple(cs),
                                        tuple(_per(b.lo, len(cs))), tuple(_per(b.hi, len(cs))),
                                        tuple(noms)))
    # references: chains r -> derivative -> ..., rooted at those no one names as a derivative
    refs = {r.name: r for r in old.references}
    derivs = {r.derivative for r in old.references if r.derivative}
    for root in [r for r in old.references if r.name not in derivs]:
        chain, r = [root], root
        while r.derivative and r.derivative in refs and len(chain) <= len(refs):
            r = refs[r.derivative]
            chain.append(r)
        if r.derivative and r.derivative not in refs:   # derivative input not itself annotated
            chain.append(spec1.Reference(r.derivative, None, None))
        n = len(_components(m, root.name))
        comp = [_components(m, c.name) for c in chain]
        for k in range(n):
            starts = tuple(None if c.start is None else _per(c.start, n)[k] for c in chain)
            while starts and starts[-1] is None:
                starts = starts[:-1]
            out.assumptions.append(sets.Reference(
                f"reference_{comp[0][k]}", tuple(cs[k] for cs in comp), len(chain) - 1,
                starts))
    for c in old.certify:
        for e in _components(m, c):
            out.guarantees.append(sets.Bound(f"certify_{e}", e, INF, e))
    return out


def from_sympy(py_file: str | Path, source: str = "") -> tuple[model_mod.Model, sets.Spec]:
    """`(Model, Spec)` from an existing rumoca sympy export (e.g. a DynaCert 1 certificate's
    `model_sympy.py`, the export its certificate was searched on)."""
    m = model_mod.load(py_file)
    return m, to_spec(m, spec1.from_model(m), source)
