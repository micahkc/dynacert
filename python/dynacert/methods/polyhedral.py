"""polyhedral: polyhedral RPI set with a Metzler certificate and LP-duality output bounds
(DynaCert 1 port).

The set is a polytope `{z | H z ≤ h}` in the lmi error coordinates with `H A = M H`, `M`
Metzler and `M h + |H B| δ < 0`; per output row `c`, multipliers `λ± ≥ 0` with `λ±ᵀH = ±c`
give `|cᵀz| ≤ max(λ⁺ᵀh, λ⁻ᵀh)`. Bounds approach the exact all-time peak as the facet count
grows. Search: `search.polyhedral.certify` with DynaCert 1's default of 128 facets.

v1 (as DynaCert 1): a single LTI model (no uncertain parameters). DynaCert 1 also required a
current lmi certificate, whose link proof the Lean file reuses; that is an emitter concern and
is not checked here.
"""

from __future__ import annotations

import time

from .common import SearchMethod, cached, candidate
from .contract import YES, Applies, Candidate, register
from .lmi import linear_applies, linear_problem
from .search import polyhedral

DEFAULT_FACETS = 128


class Polyhedral(SearchMethod):
    name = "polyhedral"
    cost = 20

    def __init__(self, facets: int = DEFAULT_FACETS, time_limit: float | None = None):
        self.facets = facets
        self.time_limit = time_limit

    def applies(self, model, spec) -> Applies:
        ok = linear_applies(model, spec)
        if not ok:
            return ok
        if linear_problem(model, spec).vertices is not None:
            return Applies.no("uncertain parameters: v1 handles a single LTI model "
                              "(a polytopic/LPV version needs a common polytope over vertices)")
        return YES

    def search(self, model, spec) -> Candidate | None:
        t0 = time.time()
        pb = linear_problem(model, spec)
        pc = cached(model, spec, f"polyhedral:{self.facets}:{self.time_limit}",
                    lambda: polyhedral.certify(pb.A, pb.B, pb.dist_bounds, x0=pb.x0,
                                               output_rows=[o.row for o in pb.outputs],
                                               facets=self.facets,
                                               time_limit=self.time_limit))
        if pc is None:
            return None
        out = {o.name: b.bound for o, b in zip(pb.outputs, pc.outputs)}
        data = {"coords": [c.name for c in pb.coords], "H": pc.H, "h": pc.h, "M": pc.M,
                "delta": pc.delta, "outputs": {o.name: b for o, b in zip(pb.outputs, pc.outputs)},
                "facets": pc.facets, "stats": pc.stats, "A": pb.A, "B": pb.B, "x0": pb.x0,
                "problem": pb, "certificate": pc}
        return candidate(self.name, model, spec, out, data, t0,
                         [f"polytope with {pc.facets} facets"])


METHOD = register(Polyhedral())
