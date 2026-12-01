"""Shared plumbing for the ported methods: the DynaCert 1 spec view, a per-problem cache, and
bounds per guarantee id. Untrusted, like everything a method returns."""

from __future__ import annotations

import math
import time
from fractions import Fraction

from ..model import Model
from ..spec import sets
from ..spec.sets import Spec
from .contract import Applies, Candidate
from .search import spec1

_CACHE: dict = {}
_CACHE_MAX = 8


def cached(model: Model, spec: Spec, key: str, build):
    """`build()` once per (model, spec, key). Keyed by identity (the objects are mutable); the
    entry keeps both alive so ids are not reused while cached."""
    k = (id(model), id(spec))
    entry = _CACHE.get(k)
    if entry is None or entry[0] is not model or entry[1] is not spec:
        while len(_CACHE) >= _CACHE_MAX:
            _CACHE.pop(next(iter(_CACHE)))
        entry = _CACHE[k] = (model, spec, {})
    store = entry[2]
    if key not in store:
        try:
            store[key] = build()
        except Exception as e:  # noqa: BLE001 - cache the refusal too
            store[key] = e
    r = store[key]
    if isinstance(r, Exception):
        raise r
    return r


def clear_cache() -> None:
    _CACHE.clear()


def view(model: Model, spec: Spec) -> spec1.Spec:
    """The DynaCert 1 spec view the ported search reads (`search.spec1.from_spec`)."""
    return cached(model, spec, "spec1", lambda: spec1.from_spec(spec, model))


def needs_guarantees(spec: Spec) -> Applies | None:
    if not spec.guarantees:
        return Applies.no("nothing to certify: the spec has no guarantees")
    return None


def guarantee_bounds(model: Model, spec: Spec, by_output: dict) -> dict[str, Fraction]:
    """Map `{output name: b}` (|y| <= b, as the DynaCert 1 searches report) to the bound per
    guarantee id: `Bound` and `Upper` get b (y <= b), `Lower` gets -b (y >= -b)."""
    out = {}
    for g in spec.guarantees:
        name = spec1.local_name(g.target, spec, model)
        if name not in by_output:
            continue
        b = Fraction(by_output[name])
        out[g.id] = -b if isinstance(g, sets.Lower) else b
    return out


def candidate(method: str, model, spec, by_output: dict, data: dict, t0: float,
              notes=()) -> Candidate:
    c = Candidate(method, guarantee_bounds(model, spec, by_output), data,
                  round(time.time() - t0, 3), list(notes))
    for g in spec.guarantees:          # say when a finite limit is not met (still a candidate)
        b = c.bounds.get(g.id)
        lim = g.limit
        if b is None or lim is None or (isinstance(lim, float) and math.isinf(lim)):
            continue
        ok = b >= Fraction(lim) if isinstance(g, sets.Lower) else b <= Fraction(lim)
        if not ok:
            c.notes.append(f"{g.id}: bound {float(b):.6g} does not meet the limit {lim}")
    return c


class SearchMethod:
    """Base for the ported methods: `emit` waits on the claim generator (R1, R3, R4)."""
    name = ""
    cost = 100

    def emit(self, candidate: Candidate, model: Model, spec: Spec, claim=None) -> str:
        """Cert.lean via `dynacert.emit` (D16). The certificate is stated about the claim's
        `Problem`, so the claim (`claim.build.Claim` or a `Problem`) is required."""
        if claim is None:
            raise NotImplementedError(f"{self.name}: emission needs the claim; call "
                                      "dynacert.emit.emit(candidate, claim, model=model)")
        from ..emit import emit
        return emit(candidate, claim, model=model, spec=spec)

    def __repr__(self) -> str:
        return f"<method {self.name} cost {self.cost}>"
