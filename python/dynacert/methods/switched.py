"""switched: `if`-expressions switching between linear modes, one common quadratic storage
(DynaCert 1 port).

Every mode (one branch of every switch) must be linear in a common error frame: same
coordinates, disturbance matrix `B`, output rows and initial data; only `A` differs. The search
is `lti.certify_polytopic` over the mode matrices, so the bound holds under any switching.
Switches are grouped by their sympy condition chain (DynaCert 1 grouped by rumoca's Lean
condition text, rendered from the same conditions; the emitter will match them to Lean).

v1 (as DynaCert 1): no uncertain parameters, scalar variables only.
"""

from __future__ import annotations

import time

import numpy as np

from .common import SearchMethod, cached, candidate, needs_guarantees, view
from .contract import YES, Applies, Candidate, register
from .search import switched
from .search.linear import CertError


def _max_real_eig(A) -> float:
    return float(max(np.linalg.eigvals(np.array(A, dtype=float)).real))


def switched_problem(model, spec):
    return cached(model, spec, "switched_problem",
                  lambda: switched.switched_problem(model, view(model, spec)))


class Switched(SearchMethod):
    name = "switched"
    cost = 30

    def applies(self, model, spec) -> Applies:
        if not switched.has_switching(model):
            return Applies.no("no if-expressions in the equations (not a switched model)")
        no = needs_guarantees(spec)
        if no:
            return no
        arrays = [v.name for v in model.variables if not v.scalar]
        if arrays:
            return Applies.no("needs scalar variables; arrays: " + ", ".join(arrays[:6]))
        try:
            switched_problem(model, spec)
        except (CertError, ValueError, KeyError) as e:
            return Applies.no(str(e))
        return YES

    def search(self, model, spec) -> Candidate | None:
        t0 = time.time()
        spb = switched_problem(model, spec)
        cert = cached(model, spec, "switched_cert", lambda: switched.search(spb))
        shape = (f"{len(spb.modes)} modes from {len(spb.switches)} switch"
                 f"{'es' * (len(spb.switches) != 1)}, linear in "
                 f"({', '.join(c.name for c in spb.base.coords)})")
        if cert is None:
            why = ("no common quadratic Lyapunov function exists for the mode matrices (even "
                   "without disturbances)" if switched.common_lyapunov_infeasible(spb.As)
                   else "the LMI search found no certificate (infeasible at every decay rate "
                   "tried, or rounding failed)")
            unstable = [k for k, A in enumerate(spb.As) if _max_real_eig(A) >= 0]
            if unstable:
                why += "; mode" + ("s " if len(unstable) > 1 else " ") + ", ".join(
                    f"{k} ({spb.mode_text(k)}, max Re λ = {_max_real_eig(spb.As[k]):.3g})"
                    for k in unstable) + " not asymptotically stable"
            self.last_failure = f"{shape}, but {why}"
            return None
        pb = spb.base
        out = {o.name: b.bound for o, b in zip(pb.outputs, cert.boxes)}
        data = {"coords": [c.name for c in pb.coords], "modes": spb.modes,
                "mode_conditions": [spb.mode_text(k) for k in range(len(spb.modes))],
                "As": spb.As, "B": pb.B, "x0": pb.x0, "P": cert.P, "alpha": cert.alpha,
                "gammas": cert.gammas, "level": cert.level, "witnesses": cert.witnesses,
                "switched_boxes": getattr(cert, "switched_boxes", {}),
                "problem": spb, "certificate": cert}
        return candidate(self.name, model, spec, out, data, t0, [shape])


METHOD = register(Switched())
