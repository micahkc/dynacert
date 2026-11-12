"""Monte Carlo inside the assumption sets, with the scenario bounds proved in `Dynacert.Prob`.

`N` i.i.d. scenarios from the sampling distribution mu (`space.Distribution`, recorded with the
result). Per guarantee the largest sampled extremity `a` (sup |y|, sup y, or -inf y) is
achieved, so it bounds the true worst case from below; and with confidence `1 - β`,
`mu{extremity > a} <= ε = 1 - β^{1/N}` (`Dynacert.Prob.scenario_bound`). If no sample exceeds
the kept certified bound `b`, `mu{extremity > b} < ε` (`Dynacert.Prob.zero_failure_bound`); a
sample above it is a disagreement between simulator and theorem. The probabilities are about mu
and simulation, never about every admissible scenario. Adapted from DynaCert 1.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from fractions import Fraction

import numpy as np

from . import stats
from .worstcase import extremity

BETA = Fraction(1, 10 ** 6)


@dataclass
class MCResult:
    gid: str
    scores: np.ndarray              # extremity per successful run
    scenarios: list                 # all sampled scenarios, in order
    ok: list                        # indices of successful runs
    errors: list                    # (index, message)
    complete: bool
    seconds: float

    @property
    def runs(self) -> int:
        return len(self.ok)

    @property
    def best(self):
        if not len(self.scores):
            return None, None
        i = int(np.argmax(self.scores))
        return float(self.scores[i]), self.scenarios[self.ok[i]]

    def statement(self, beta=BETA, bound_score: float | None = None) -> dict:
        n = self.runs
        eps = stats.eps_for(n, beta)
        out = {"n": n, "beta": str(Fraction(beta)), "eps": str(eps),
               "scenario_bound": f"P(extremity > achieved) <= {float(eps):.4g} under mu with "
                                 f"confidence 1 - {float(beta):.3g} [Dynacert.Prob.scenario_bound]"}
        if bound_score is not None and n:
            above = int(np.sum(self.scores > bound_score * (1 + 1e-6) + 1e-12))
            out["above_bound"] = above
            if not above:
                out["zero_failure_bound"] = (
                    f"P(extremity > kept bound) <= {float(eps):.4g} under mu with confidence "
                    f"1 - {float(beta):.3g} [Dynacert.Prob.zero_failure_bound]")
        if self.errors:
            out["conditional"] = f"{len(self.errors)} simulations failed and are excluded"
        return out


def run(space, be, kinds: dict, n: int, seed: int, deadline: float | None) -> dict:
    """Simulate up to `n` scenarios (stopping at `deadline`); one `MCResult` per guarantee."""
    rng = np.random.default_rng(seed)
    t0 = time.time()
    scns, ok, errors = [], [], []
    scores = {g: [] for g in kinds}
    complete = True
    for i in range(n):
        if deadline is not None and time.time() >= deadline:
            complete = False
            break
        scn = space.sample(rng)
        scns.append(scn)
        try:
            budget = None if deadline is None else deadline - time.time()
            r = be.run(scn, label=str(i), budget=budget)
            sc = {g: extremity(k, r.outputs[g])[0] for g, k in kinds.items()}
            if not all(np.isfinite(v) for v in sc.values()):
                raise FloatingPointError("non-finite output")
        except Exception as e:  # noqa: BLE001 - a failed simulation is reported, not raised
            errors.append((i, f"{type(e).__name__}: {' '.join(str(e).split())[:200]}"))
            if deadline is not None and time.time() >= deadline:
                complete = False
                break
            continue
        ok.append(i)
        for g in kinds:
            scores[g].append(sc[g])
    dt = time.time() - t0
    return {g: MCResult(g, np.array(scores[g]), scns, ok, errors, complete, dt) for g in kinds}
