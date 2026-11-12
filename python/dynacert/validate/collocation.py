"""Direct collocation worst-case search (CasADi + IPOPT) on rumoca's CasADi export.

For a peak time t* and sign s, solve

    maximize   s · y(t*)
    over       signal levels on N intervals of [0, t*] (inside their sets, ball groups as
               norm constraints), Interval parameters, boxed start values
    subject to ẋ = f(t, x, u, p) at Radau points, x(0) = x₀,

with `f` the `rhs` of rumoca's CasADi export and `y` from the sympy export. IPOPT finds a local
optimum; warm-starting from the adjoint result is the intended use. Untrusted: the solution is
re-simulated before it is reported. Adapted from DynaCert 1's `collocation.py`.

Array inputs (DynaCert 1 defect 10): rumoca's `to_casadi()` gives `rhs` a 1x1 `u` for
`input Real d[3]` (and empty parameter names for array parameters), so the export is taken from
a wrapper model with one scalar `input Real u_k` per plant input component, bound by
`sys.d[1] = u_1`. The wrapper is all scalar, so the export is exact whatever the plant's arrays.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

import numpy as np
import sympy as sp

from .sim import harness_for
from .space import Scenario, ScenarioSpace

_CASADI_FUNCS = ("sin", "cos", "tan", "asin", "acos", "atan", "sinh", "cosh", "tanh", "exp",
                 "log", "sqrt", "atan2")


def _casadi_module():
    import casadi as ca

    m = {f: getattr(ca, f) for f in _CASADI_FUNCS}
    m.update({"Abs": ca.fabs, "sign": ca.sign, "Min": ca.fmin, "Max": ca.fmax})
    return m


def available() -> str | None:
    try:
        import casadi as ca
    except ImportError:
        return "casadi is not installed"
    if not ca.has_nlpsol("ipopt"):
        return "casadi has no IPOPT"
    try:
        import rumoca  # noqa: F401
    except ImportError:
        return "rumoca Python binding not installed"
    return None


@dataclass
class CollocationResult:
    value: float
    scenario: Scenario
    tstar: float
    sign: float
    status: str


class Collocation:
    def __init__(self, problem, space: ScenarioSpace, fwd, degree: int = 3):
        import casadi as ca
        import rumoca

        self.ca, self.space, self.fwd = ca, space, fwd
        sm = space.sm
        self.harness, roots = harness_for(problem, space, drive="scalar")
        self.cls, self.src = self.harness.cls, self.harness.src
        ex = rumoca.Session(roots=roots).loads(
            self.src, model=self.cls, filename=f"{self.cls}.mo").to_casadi()
        self.rhs = ex.rhs
        nu = self.rhs.size1_in(2) if len(sm.inputs) else 0
        if len(sm.inputs) and nu != len(sm.inputs):
            raise ValueError(f"rumoca CasADi rhs takes {nu} inputs for {len(sm.inputs)} "
                             "scalar wrapper inputs")
        back = {self.harness.ref(x.name): x.name for x in sm.states}
        back.update({x.name: x.name for x in sm.states})
        states = [back.get(s, s) for s in ex.state_names]
        want = [s.name for s in sm.states]
        if sorted(states) != sorted(want):
            raise ValueError(f"rumoca CasADi states {states} differ from {want}")
        self.order = [states.index(n) for n in want]            # sympy -> rumoca
        self.pnames = list(ex.parameter_names)
        self.P0 = [float(v) for v in ex.default_parameters]
        self.degree = degree
        tau = np.append(0.0, ca.collocation_points(degree, "radau"))
        C, D = np.zeros((degree + 1, degree + 1)), np.zeros(degree + 1)
        for j in range(degree + 1):
            p = np.poly1d([1.0])
            for r in range(degree + 1):
                if r != j:
                    p *= np.poly1d([1.0, -tau[r]]) / (tau[j] - tau[r])
            D[j] = p(1.0)
            dp = np.polyder(p)
            for r in range(degree + 1):
                C[j, r] = dp(tau[r])
        self.tau, self.C, self.D = tau, C, D
        self._g = {}

    def _gfun(self, gid):
        if gid not in self._g:
            f = self.fwd
            vals = f.sm.param_values(f.theta_syms)
            e = sp.sympify(f.targets.expr[gid]).xreplace(f.ex.alg).xreplace(vals)
            self._g[gid] = sp.lambdify([f.sm.time, f.xs, f.us, f.theta_syms], e,
                                       modules=[_casadi_module()])
        return self._g[gid]

    def solve(self, gid, tstar, sign, seed: Scenario, seed_run, max_iter=300,
              intervals: int | None = None, wall: float | None = None) -> CollocationResult:
        ca, sp_, sm = self.ca, self.space, self.space.sm
        K, T = sp_.dist.segments, sp_.T
        N = max(1, min(intervals or (K - 1), K - 1))
        h = tstar / N
        nx = len(sm.states)
        opti = ca.Opti()
        # parameters: defaults, Interval ones (and boxed starts) as bounded decision variables
        P = list(self.P0)
        pvars, x0vars = {}, {}
        pv = list(P)
        for n, lo, hi in sp_.params:
            hp = self.harness.pnames[("theta", n)]
            i = self.pnames.index(hp)
            v = opti.variable()
            opti.subject_to(opti.bounded(lo, v, hi))
            opti.set_initial(v, float(seed.theta[n]))
            pvars[n], pv[i] = v, v
        x0num = np.array(self.fwd.x0f([seed.theta[n] for n, _, _ in sp_.params]), float).reshape(-1)
        x0 = [x0num[i] for i in range(nx)]
        for n, lo, hi in sp_.box:
            v = opti.variable()
            opti.subject_to(opti.bounded(lo, v, hi))
            opti.set_initial(v, float(seed.x0[n]))
            x0vars[n] = v
            x0[self.fwd.st_index[n]] = v
        p = ca.vertcat(*pv) if pv else ca.DM.zeros(0)
        ts = seed_run.t
        chan = {c.name: j for j, c in enumerate(sp_.channels)}
        W = opti.variable(len(sp_.channels), N) if sp_.channels else None
        for j, c in enumerate(sp_.channels):
            opti.subject_to(opti.bounded(c.center - c.half, W[j, :], c.center + c.half))
        for idx in sp_.groups.values():
            r = sp_.channels[idx[0]].half
            for k in range(N):
                opti.subject_to(sum(W[j, k] ** 2 for j in idx) <= r ** 2)
        exo = {u.name: seed_run.inputs[u.name] for u in sm.inputs if u.name not in chan}

        def U(t, k):
            parts = [W[chan[u.name], k] if u.name in chan
                     else float(np.interp(t, ts, exo[u.name])) for u in sm.inputs]
            return ca.vertcat(*parts) if parts else ca.DM.zeros(0)

        Xs = opti.variable(nx, N + 1)
        Xc = opti.variable(nx, N * self.degree)
        ro = self.order
        inv = {r_: s for s, r_ in enumerate(ro)}          # rumoca index -> sympy index
        # Xs/Xc hold states in rumoca order; x0 is in sympy order
        opti.subject_to(Xs[:, 0] == ca.vertcat(*[x0[inv[i]] for i in range(nx)]))
        d = self.degree
        for k in range(N):
            for j in range(1, d + 1):
                t = (k + self.tau[j]) * h
                xp = self.C[0, j] * Xs[:, k]
                for r_ in range(1, d + 1):
                    xp = xp + self.C[r_, j] * Xc[:, k * d + r_ - 1]
                opti.subject_to(h * self.rhs(t, Xc[:, k * d + j - 1], U(t, k), p) == xp)
            xe = self.D[0] * Xs[:, k]
            for r_ in range(1, d + 1):
                xe = xe + self.D[r_] * Xc[:, k * d + r_ - 1]
            opti.subject_to(Xs[:, k + 1] == xe)
        g = self._gfun(gid)
        xT = Xs[:, N]
        uT = U(tstar, N - 1)
        th = [pvars.get(n, seed.theta[n]) for n, _, _ in sp_.params]
        y = g(tstar, [xT[ro[i]] for i in range(nx)], [uT[i] for i in range(len(sm.inputs))], th)
        opti.minimize(-sign * y)
        grid = np.linspace(0, tstar, N + 1)
        tc = np.concatenate([(k + self.tau[1:]) * h for k in range(N)])
        for i in range(nx):
            xs_ = seed_run.states[sm.states[i].name]
            opti.set_initial(Xs[ro[i], :], np.interp(grid, ts, xs_))
            opti.set_initial(Xc[ro[i], :], np.interp(tc, ts, xs_))
        mid = (np.arange(N) + 0.5) * h
        for c in sp_.channels:
            f = sp_.channel_fn(seed, c)
            opti.set_initial(W[chan[c.name], :], [f(t) for t in mid])
        opti.solver("ipopt", {"print_time": False},
                    {"print_level": 0, "sb": "yes", "max_iter": max_iter, "tol": 1e-9,
                     **({"max_wall_time": max(float(wall), 0.5)} if wall is not None else {})})
        try:
            sol = opti.solve()
            status = "solved"
        except RuntimeError:
            sol = opti.debug
            status = sol.stats().get("return_status", "failed")
        theta = {n: float(sol.value(v)) for n, v in pvars.items()} or dict(seed.theta)
        theta = {**seed.theta, **theta}
        x0s = {**seed.x0, **{n: float(sol.value(v)) for n, v in x0vars.items()}}
        levels, edges = {}, {}
        if W is not None:
            Wv = np.atleast_2d(sol.value(W)).reshape(len(sp_.channels), N)
            for j, c in enumerate(sp_.channels):
                lv = list((Wv[j] - c.center) / c.half if c.half else np.zeros(N))
                lv = lv + [lv[-1]]
                e = list(h * np.arange(1, N + 1))
                pad = K - len(lv)
                levels[c.name] = np.array(lv + [lv[-1]] * pad)
                edges[c.name] = np.array(e + [T] * pad)
        scn = sp_.project(Scenario(theta, x0s, levels,
                                   {k: np.asarray(v).copy() for k, v in seed.refs.items()},
                                   dict(seed.ref_scale), edges))
        return CollocationResult(float(sign * sol.value(y)), scn, tstar, sign, status)
