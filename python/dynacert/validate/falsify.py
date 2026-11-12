"""Falsification inside the assumption sets: search for the scenario with the most extreme y.

Strategies, each seeded by the previous (DynaCert 1's `falsify`):

* `adjoint`: bang-bang levels and switching times from the adjoint of the sympy export
  (`worstcase`); boxed start values at the vertex given by λ(0);
* `collocation`: CasADi + IPOPT on rumoca's CasADi export, Interval parameters and boxed start
  values optimized jointly (`collocation`);
* `ce`: derivative-free cross-entropy over the flat scenario encoding (signs of box signals,
  continuous coordinates for the rest).

Every candidate is re-simulated with the reporting backend, so each value is achieved: a lower
bound on the worst case, with no probability attached. A wall-clock deadline stops the search
with the best value so far, marked incomplete.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field

import numpy as np

from . import collocation as col_mod
from .worstcase import Adjoint, Deadline, extremity


@dataclass
class Found:
    gid: str
    value: float | None                 # best extremity
    scenario: object
    method: str
    candidates: list = field(default_factory=list)   # (method, value)
    runs: int = 0
    complete: bool = True
    notes: list = field(default_factory=list)
    seconds: float = 0.0


def cross_entropy(space, score, *, iters=8, pop=30, elite=0.15, smoothing=0.7, seed=0,
                  init=None, deadline=None):
    """Maximize `score(scenario)`; returns (best value, scenario, evaluations, complete)."""
    lo, hi = space.bounds_vec()
    nb = space.nbin()
    rng = np.random.default_rng(seed)
    z0 = space.encode(init if init is not None else space.sample(rng))
    p = (np.clip(0.5 + 0.35 * np.sign(z0[:nb]), 0.15, 0.85) if init is not None
         else np.full(nb, 0.5))
    mu, sigma = z0[nb:], (hi[nb:] - lo[nb:]) / 2
    best_z, best = z0.copy(), score(space.decode(z0))
    evals = 1
    n_el = max(2, int(round(elite * pop)))
    for _ in range(iters):
        signs = np.where(rng.random((pop, nb)) < p, 1.0, -1.0)
        cont = np.clip(mu + sigma * rng.standard_normal((pop, len(mu))), lo[nb:], hi[nb:])
        Z = np.hstack([signs, cont])
        s = []
        for z in Z:
            if deadline is not None and time.time() > deadline:
                return best, space.decode(best_z), evals, False
            s.append(score(space.decode(z)))
            evals += 1
        s = np.array(s)
        idx = np.argsort(s)[-n_el:]
        if s[idx[-1]] > best:
            best, best_z = float(s[idx[-1]]), Z[idx[-1]].copy()
        E = Z[idx]
        p = np.clip(smoothing * (E[:, :nb] > 0).mean(0) + (1 - smoothing) * p, 0.01, 0.99)
        mu = smoothing * E[:, nb:].mean(0) + (1 - smoothing) * mu
        sigma = smoothing * E[:, nb:].std(0) + (1 - smoothing) * sigma
    return best, space.decode(best_z), evals, True


def search(problem, space, report_be, fwd, gid: str, kind: str, *, deadline=None,
           strategies=("adjoint", "collocation", "ce"), seed=0, ce_iters=8, ce_pop=30,
           starts=(), verbose=None) -> Found:
    """Best scenario for guarantee `gid` (extremity `kind`)."""
    t0 = time.time()
    found, notes = [], []
    runs = 0
    complete = True

    def check():
        if deadline is not None and time.time() > deadline:
            raise Deadline()

    def simulate(scn):
        nonlocal runs
        check()
        runs += 1
        r = report_be.run(scn, budget=None if deadline is None else deadline - time.time())
        return extremity(kind, r.outputs[gid])[0], r

    def add(method, scn):
        try:
            v, _ = simulate(scn)
        except Deadline:
            raise
        except Exception as e:  # noqa: BLE001
            notes.append(f"{method}: re-simulation failed ({type(e).__name__}: {e})"[:200])
            return
        found.append((v, method, scn))
        if verbose:
            verbose(f"  {gid} {method}: {v:.7g}")

    adj = None
    try:
        if "adjoint" in strategies or "collocation" in strategies:
            adj = Adjoint(fwd, {gid: kind}, deadline)
            why = adj.applicable()
            if why is not None:
                notes.append(f"adjoint and collocation not applicable: {why}")
                adj = None
        if adj is not None and "adjoint" in strategies:
            r = adj.search(gid, starts=list(starts))
            runs += adj.sims
            for stage, _, scn in r.candidates:
                add(f"adjoint/{stage}", scn)
            if not r.complete:
                raise Deadline()
        if adj is not None and "collocation" in strategies:
            why = col_mod.available()
            if why is not None:
                notes.append(f"collocation unavailable: {why}")
            else:
                try:
                    col = col_mod.Collocation(problem, space, fwd)
                except Exception as e:  # noqa: BLE001 - e.g. no CasADi export for this model
                    col = None
                    notes.append(f"collocation skipped: {' '.join(str(e).split())[:200]}")
                if col is not None:
                    s0 = max(found, key=lambda f: f[0])[2] if found else space.nominal_scenario()
                    run0 = fwd.run(s0)
                    y = run0.outputs[gid]
                    v, i, sgn = extremity(kind, y)
                    t_star = float(run0.t[i]) if found else space.T
                    if t_star <= 0:
                        t_star = space.T
                    check()
                    c = col.solve(gid, t_star, sgn, s0, run0,
                                  wall=None if deadline is None else deadline - time.time())
                    tag = "" if c.status == "solved" else f", {c.status}"
                    add(f"collocation t*={t_star:.4g}{tag}", c.scenario)
        if "ce" in strategies:
            init = max(found, key=lambda f: f[0])[2] if found else None
            iters = ce_iters if not found else max(2, ce_iters // 2)

            def score(scn):
                try:
                    return simulate(scn)[0]
                except Deadline:
                    return -np.inf        # cross_entropy sees the deadline and stops
                except Exception:  # noqa: BLE001 - an unsimulatable scenario scores lowest
                    return -np.inf
            v, scn, _, ok = cross_entropy(space, score, iters=iters, pop=ce_pop, seed=seed,
                                          init=init, deadline=deadline)
            if np.isfinite(v):
                found.append((v, "cross-entropy", scn))
            if not ok:
                raise Deadline()
    except Deadline:
        complete = False
        notes.append("stopped at the wall-clock budget; the best value so far is reported")
    if not found:
        return Found(gid, None, None, "none", [], runs, complete, notes, time.time() - t0)
    v, how, scn = max(found, key=lambda f: f[0])
    return Found(gid, v, scn, how, [(h, val) for val, h, _ in found], runs, complete, notes,
                 time.time() - t0)
