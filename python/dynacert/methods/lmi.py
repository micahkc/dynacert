"""lmi: LTI / polytopic LMI certificate of peak output bounds (DynaCert 1 port).

Applies when the guaranteed outputs, in error coordinates derived from the model, obey
`ż = A z + B w` with `A` multi-affine in the uncertain parameters and `B` constant. The search
(`search.lti`) is a line search over the decay rate `α` for `P ⪰ I`, per-channel rates `γ`
with an exact PSD witness of the channel LMI at every vertex; polytopic families are reduced by
their signed-permutation symmetries first (`search.symmetry`). Output bounds come from
`b² P - c vvᵀ ⪰ 0`, rounded up to denominators ≤ 10⁴ as in DynaCert 1.
"""

from __future__ import annotations

import time

from ..lean import q
from .common import SearchMethod, cached, candidate, needs_guarantees, view
from .contract import YES, Applies, Candidate, register
from .search import linear


def linear_problem(model, spec):
    """DynaCert 1's `linear_problem` on the spec view (cached; raises `linear.CertError`)."""
    def build():
        s1 = view(model, spec)
        bad = linear.nonlinear_terms(model, s1)
        if bad:
            raise linear.CertError("the dynamics are not linear: " + "; ".join(bad))
        return linear.linear_problem(model, s1)
    return cached(model, spec, "linear_problem", build)


def linear_applies(model, spec) -> Applies:
    no = needs_guarantees(spec)
    if no:
        return no
    try:
        linear_problem(model, spec)
    except (linear.CertError, ValueError, KeyError) as e:
        return Applies.no(str(e))
    return YES


def symmetry_record(red, names) -> dict:
    return linear._symmetry_record(red, names)


class LMI(SearchMethod):
    name = "lmi"
    cost = 10

    def __init__(self, symmetry: bool = True):
        self.symmetry = symmetry

    def applies(self, model, spec) -> Applies:
        return linear_applies(model, spec)

    def search(self, model, spec) -> Candidate | None:
        t0 = time.time()
        pb = linear_problem(model, spec)
        cert = cached(model, spec, f"lmi_cert:{self.symmetry}",
                      lambda: linear.lti_search(pb, symmetry=self.symmetry))
        if cert is None:
            return None
        names = [c.name for c in pb.coords]
        out = {o.name: b.bound for o, b in zip(pb.outputs, cert.boxes)}
        poly = pb.vertices is not None
        data = {
            "kind": "lti-polytopic" if poly else "lti-channel",
            "coords": names, "P": cert.P, "alpha": cert.alpha, "gammas": cert.gammas,
            "deltas": cert.deltas, "level": cert.level, "x0": pb.x0, "A": pb.A, "B": pb.B,
            "vertices": pb.vertices,
            "witnesses": cert.witnesses if poly else [(cert.lmi_L, cert.lmi_d)],
            "boxes": {o.name: b for o, b in zip(pb.outputs, cert.boxes)},
            "rows": {o.name: o.row for o in pb.outputs},
            "V0": cert.V0, "problem": pb, "certificate": cert,
        }
        notes = [f"linear in ({', '.join(names)}), "
                 + (f"polytopic over {len(pb.vertices)} vertices" if poly else
                    f"{len(pb.dists)} disturbance channel{'s' * (len(pb.dists) != 1)}"),
                 f"alpha = {q(cert.alpha)}, level = {q(cert.level)}"]
        red = getattr(cert, "reduction", None)
        if red is not None:
            data["symmetry"] = symmetry_record(red, names)
            notes.append("symmetry: " + red.describe(names).replace("\n", "; "))
        return candidate(self.name, model, spec, out, data, t0, notes)


METHOD = register(LMI())
