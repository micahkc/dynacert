"""Adjoint worst-case search: gradients of a guarantee's y(t*) with respect to the scenario.

To make `s·y(t*)` large over signals `u_j(t) = c_j + h_j·level_j(t)`, linearize along a
trajectory:

    δ(s·y(t*)) = ∫₀^{t*} σ(τ)ᵀ δlevel(τ) dτ + λ(0)ᵀ δx(0) (+ feedthrough),
    σ = h ⊙ B_uᵀ λ,   λ̇ = −Aᵀ λ,   λ(t*) = s ∇ₓ g,

with `A = ∂f/∂x`, `B_u = ∂f/∂u` along the trajectory (time-varying models included: every
Jacobian takes `t`). The first-order optimum is bang-bang, `level_j = sign σ_j` (for a ball
group, the direction of σ), and boxed start values at the vertex `sign λ(0)`.

Stages, as in DynaCert 1: **scan** candidate peak times and signs from a base trajectory (exact
on the grid for linear models); **refine** along the best trajectory until the value stops
growing; **switch**: move switches to the zero crossings of σ (box signals only);
**multistart** from extra scenarios. Parameters of `Assume.Interval` are enumerated at corners
(at most `max_corners`, else nominal). Untrusted: every result is a simulated scenario, a lower
bound on the worst case. Adapted from DynaCert 1's `worstcase.py`.
"""

from __future__ import annotations

import itertools
import time
from dataclasses import dataclass, field

import numpy as np
import sympy as sp

from .sim import SCALAR, SympyBackend
from .space import Scenario, ScenarioSpace


class Deadline(Exception):
    pass


@dataclass
class AdjointResult:
    gid: str
    value: float
    scenario: Scenario
    stage: str
    candidates: list = field(default_factory=list)   # (stage, value, scenario)
    simulations: int = 0
    complete: bool = True


def extremity(kind: str, y: np.ndarray) -> tuple[float, int, float]:
    """(score to maximize, index, sign) of a trace: |y| for Bound, y for Upper, -y for Lower."""
    if kind == "bound":
        i = int(np.argmax(np.abs(y)))
        return float(abs(y[i])), i, float(np.sign(y[i]) or 1.0)
    if kind == "upper":
        i = int(np.argmax(y))
        return float(y[i]), i, 1.0
    i = int(np.argmin(y))
    return float(-y[i]), i, -1.0


class Adjoint:
    def __init__(self, fwd: SympyBackend, kinds: dict, deadline: float | None = None):
        self.fwd, self.space, self.kinds = fwd, fwd.space, kinds
        self.deadline = deadline
        sp_ = self.space
        self.ichan = [fwd.in_index[c.name] for c in sp_.channels]
        self.half = np.array([c.half for c in sp_.channels])
        self.ibox = [fwd.st_index[n] for n, _, _ in sp_.box]
        self.bhalf = np.array([(hi - lo) / 2 for _, lo, hi in sp_.box])
        self.bmid = np.array([(hi + lo) / 2 for _, lo, hi in sp_.box])
        self.sims = 0
        self._c = None

    def applicable(self) -> str | None:
        if not self.space.channels and not self.space.box:
            return "no signal or start value to optimize"
        try:
            self._compile()
        except (ValueError, TypeError, NotImplementedError, KeyError) as e:
            return f"cannot form Jacobians: {e}"
        return None

    def _compile(self):
        """Jacobians, once per forward model (shared by every guarantee's search)."""
        if self._c is not None:
            return self._c
        f = self.fwd
        if getattr(f, "_jacobians", None) is not None:
            self._c = f._jacobians
            return self._c
        ex, sm = f.ex, f.sm
        t = sm.time
        vals = sm.param_values(f.theta_syms)
        F = sp.Matrix([ex.der[d] for d in sm.ders])
        ws = [f.us[i] for i in self.ichan]
        args = [t, f.xs, f.us, f.theta_syms]
        lam = lambda e: sp.lambdify(args, e.tolist(), SCALAR, cse=True)  # noqa: E731
        gx, gw = {}, {}
        for gid, e in f.targets.expr.items():
            g = sp.Matrix([sp.sympify(e).xreplace(ex.alg).xreplace(vals)])
            gx[gid] = lam(g.jacobian(f.xs))
            gw[gid] = lam(g.jacobian(ws)) if ws else None
        self._c = (lam(F.jacobian(f.xs)), lam(F.jacobian(ws)) if ws else None, gx, gw)
        f._jacobians = self._c
        return self._c

    def _check(self):
        if self.deadline is not None and time.time() > self.deadline:
            raise Deadline()

    def _forward(self, scn):
        self._check()
        self.sims += 1
        return self.fwd.run(scn)

    def _arrays(self, run):
        sm = self.fwd.sm
        X = np.column_stack([run.states[s.name] for s in sm.states])
        U = np.column_stack([run.inputs[u.name] for u in sm.inputs]) if sm.inputs else \
            np.zeros((len(run.t), 0))
        return X, U

    def adjoint(self, run, gid, istar, sign, theta):
        A, Bw, gx, gw = self._compile()
        X, U = self._arrays(run)
        ts = run.t
        nd = len(self.ichan)
        sig = np.zeros((istar + 1, nd))
        ev = lambda fn, i: np.asarray(fn(ts[i], X[i], U[i], theta), float)  # noqa: E731
        lam = sign * ev(gx[gid], istar).reshape(-1)
        fw = sign * ev(gw[gid], istar).reshape(-1) if nd else np.zeros(0)
        if nd:
            sig[istar] = lam @ ev(Bw, istar).reshape(len(lam), nd)
        A_next = ev(A, istar).reshape(len(lam), len(lam))
        for i in range(istar - 1, -1, -1):          # Heun backward in time
            dt = ts[i + 1] - ts[i]
            Ai = ev(A, i).reshape(len(lam), len(lam))
            pred = lam + dt * A_next.T @ lam
            lam = lam + 0.5 * dt * (A_next.T @ lam + Ai.T @ pred)
            A_next = Ai
            if nd:
                sig[i] = lam @ ev(Bw, i).reshape(len(lam), nd)
        # a non-differentiable point (e.g. a norm at zero) gives NaN: no information there
        return (np.nan_to_num(sig * self.half, nan=0.0, posinf=0.0, neginf=0.0),
                np.nan_to_num(fw * self.half, nan=0.0, posinf=0.0, neginf=0.0),
                np.nan_to_num(lam, nan=0.0, posinf=0.0, neginf=0.0))

    def _x0(self, scn, lam0):
        sp_ = self.space
        x0 = dict(scn.x0)
        for k, (n, lo, hi) in enumerate(sp_.box):
            g = lam0[self.ibox[k]]
            if g != 0:
                x0[n] = hi if g > 0 else lo
        return x0

    def _grid_step(self, scn, sigma, fw, lam0, ts, istar):
        sp_ = self.space
        K, h = sp_.dist.segments, sp_.h
        last = min(int(ts[istar] / h), K - 1)
        seg = np.minimum((ts[:istar] / h).astype(int), K - 1)
        base = sp_.regrid(scn)
        G = np.zeros((K, len(sp_.channels)))
        for j in range(len(sp_.channels)):
            np.add.at(G[:, j], seg, 0.5 * (sigma[:istar, j] + sigma[1:istar + 1, j])
                      * np.diff(ts[:istar + 1]))
            G[last, j] += fw[j]
        levels = {k: np.asarray(v, float).copy() for k, v in base.levels.items()}
        grouped = set()
        for idx in sp_.groups.values():
            grouped.update(idx)
            nrm = np.linalg.norm(G[:last + 1][:, idx], axis=1)
            for jj, j in enumerate(idx):
                n = sp_.channels[j].name
                lv = levels[n]
                lv[:last + 1] = np.where(nrm > 0, G[:last + 1, j] / np.maximum(nrm, 1e-300),
                                         lv[:last + 1])
        for j, c in enumerate(sp_.channels):
            if j in grouped:
                continue
            lv, g = levels[c.name], G[:last + 1, j]
            lv[:last + 1] = np.where(g > 0, 1.0, np.where(g < 0, -1.0, lv[:last + 1]))
        out = Scenario(dict(scn.theta), self._x0(scn, lam0), levels,
                       {k: np.asarray(v).copy() for k, v in scn.refs.items()}, dict(scn.ref_scale))
        return out

    def _switch_step(self, scn, sigma, fw, lam0, ts, istar):
        sp_ = self.space
        if sp_.groups or not sp_.channels:
            return None
        K, T, tstar = sp_.dist.segments, sp_.T, ts[istar]
        levels, edges = {}, {}
        for j, c in enumerate(sp_.channels):
            sg = sigma[:istar + 1, j]
            sgn = np.sign(sg)
            for i in range(1, len(sgn)):
                if sgn[i] == 0:
                    sgn[i] = sgn[i - 1]
            nz = np.flatnonzero(sgn)
            if len(nz) == 0:
                return None
            sgn[:nz[0]] = sgn[nz[0]]
            cross = np.flatnonzero(sgn[:-1] != sgn[1:])
            times = [ts[i] + (ts[i + 1] - ts[i]) * sg[i] / (sg[i] - sg[i + 1]) for i in cross]
            lv = [sgn[0]] + [sgn[i + 1] for i in cross]
            after = np.sign(fw[j]) or lv[-1]
            e = times + [tstar]
            lv = lv + [after]
            if len(lv) > K:
                return None
            pad = K - len(lv)
            levels[c.name] = np.array(lv + [after] * pad, float)
            edges[c.name] = np.array(e + [T] * pad, float)
        return Scenario(dict(scn.theta), self._x0(scn, lam0), levels,
                        {k: np.asarray(v).copy() for k, v in scn.refs.items()},
                        dict(scn.ref_scale), edges)

    def thetas(self, max_corners=16):
        ps = self.space.params
        if not ps:
            return [{}]
        if 2 ** len(ps) > max_corners:
            return [{n: self.space.nominal.get(n, (lo + hi) / 2) for n, lo, hi in ps}]
        return [dict(zip([p[0] for p in ps], c))
                for c in itertools.product(*[(lo, hi) for _, lo, hi in ps])]

    def _peak(self, run, gid):
        return extremity(self.kinds[gid], run.outputs[gid])

    def _theta(self, scn):
        return [scn.theta[n] for n, _, _ in self.space.params]

    def _iterate(self, gid, scn, run, step, iters):
        v, i, s = self._peak(run, gid)
        for _ in range(iters):
            sigma, fw, lam0 = self.adjoint(run, gid, i, s, self._theta(scn))
            new = (self._switch_step if step == "switch" else self._grid_step)(
                scn, sigma, fw, lam0, run.t, i)
            if new is None:
                break
            try:
                run2 = self._forward(new)
            except Deadline:
                raise
            except (FloatingPointError, ValueError, OverflowError, ZeroDivisionError):
                break                       # the step left the simulable region: stop here
            v2, i2, s2 = self._peak(run2, gid)
            if v2 <= v + 1e-12 * max(1.0, abs(v)):
                break
            v, scn, run, i, s = v2, new, run2, i2, s2
        return v, scn, run

    def search(self, gid, *, tstars=10, iters=10, starts=(), max_corners=16, random_bases=1,
               seed=0) -> AdjointResult:
        sp_ = self.space
        self.sims = 0
        best = {}
        kind = self.kinds[gid]
        signs = (1.0, -1.0) if kind == "bound" else ((1.0,) if kind == "upper" else (-1.0,))

        def keep(stage, v, scn, run):
            if stage not in best or v > best[stage][0]:
                best[stage] = (v, scn, run)

        complete = True
        try:
            rng = np.random.default_rng(seed)
            bases = []
            for th in self.thetas(max_corners):
                base = sp_.nominal_scenario()
                base.theta.update(th)
                bases.append(base)
            # A nominal trajectory where y is identically zero (a tracking-error norm, as in
            # GeoServicerTracking) has no gradient (NaN at the norm's kink): scan from random
            # admissible scenarios as well, so the linearization sees a nonzero error.
            bases += [sp_.sample(rng) for _ in range(random_bases)]
            for base in bases:
                run0 = self._forward(base)
                keep("scan", self._peak(run0, gid)[0], base, run0)
                ts = run0.t
                cands = np.unique(np.linspace(0, len(ts) - 1, tstars + 1)[1:].round().astype(int))
                for istar in cands:
                    for s in signs:
                        sigma, fw, lam0 = self.adjoint(run0, gid, int(istar), s,
                                                       self._theta(base))
                        scn = self._grid_step(base, sigma, fw, lam0, ts, int(istar))
                        run = self._forward(scn)
                        keep("scan", self._peak(run, gid)[0], scn, run)
            v, scn, run = self._iterate(gid, best["scan"][1], best["scan"][2], "grid", iters)
            keep("refine", v, scn, run)
            v, scn, run = self._iterate(gid, scn, run, "switch", iters)
            keep("switch", v, scn, run)
            for s0 in starts:
                r0 = self._forward(s0)
                v, scn, run = self._iterate(gid, s0, r0, "grid", iters)
                v, scn, run = self._iterate(gid, scn, run, "switch", iters)
                keep("multistart", v, scn, run)
        except Deadline:
            complete = False
        if not best:
            return AdjointResult(gid, float("-inf"), sp_.nominal_scenario(), "none", [],
                                 self.sims, False)
        stage = max(best, key=lambda k: best[k][0])
        v, scn, _ = best[stage]
        return AdjointResult(gid, v, scn, stage, [(k, b[0], b[1]) for k, b in best.items()],
                             self.sims, complete)
