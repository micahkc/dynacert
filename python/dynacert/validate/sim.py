"""Simulators for scenarios: rumoca's native solver and fixed-step RK4 on the sympy export.

* `RumocaBackend`: rumoca's solver on a generated Modelica harness that instantiates the plant
  as `sys` and drives it from scenario parameters: signals as `if time < e_k` chains, boxed start
  values as `start` modifiers, references as integrator chains. rumoca's Python binding has no
  time-varying inputs yet (`simulate(inputs=...)` raises "fast-follower (roadmap §8)"), hence
  the harness. It is an independent path from the Lean export.
* `SympyBackend`: RK4 on the explicit ODE eliminated from rumoca's sympy export, the same DAE
  IR as the Lean specification. Models may read `time` (DynaCert 1 defect 11): every compiled
  function takes `t`.

Both return a `Run` with one output trace per guarantee (keyed by guarantee id).
Adapted from DynaCert 1's `sim.py` and `montecarlo.py`.
"""

from __future__ import annotations

import re
import time as _time
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np
import sympy as sp

from .space import TWO_PI, Scenario, ScenarioSpace
from .symbolic import ScalarModel, explicit


@dataclass
class Run:
    t: np.ndarray
    outputs: dict           # guarantee id -> y(t)
    states: dict            # scalar state -> x(t)
    inputs: dict            # scalar input -> u(t)
    theta: dict
    x0: dict
    label: str = ""
    backend: str = ""
    events: list = field(default_factory=list)   # times where an input switches


# Simulation evaluates one point at a time: Python's math module (Piecewise as conditional
# expressions) is several times faster than numpy's `select` on scalars.
SCALAR = [{"sign": lambda x: float(np.sign(x)), "Max": max, "Min": min}, "math"]


class Targets:
    """Guarantee id -> the guarantee's y as a sympy expression in model symbols."""

    def __init__(self, problem, space: ScenarioSpace):
        self.space, sm = space, space.sm
        exprs = dict(getattr(problem, "expressions", None) or {})
        self.expr, self.var = {}, {}
        for g in problem.spec.guarantees:
            if g.target in exprs:
                self.expr[g.id] = sp.sympify(exprs[g.target])
                continue
            n = space.resolve.scalar(g.target)
            self.var[g.id] = n
            self.expr[g.id] = sm.find(n).symbol


class SympyBackend:
    name = "sympy"

    def __init__(self, problem, space: ScenarioSpace, dt: float | None = None):
        self.space, sm = space, space.sm
        self.sm = sm
        self.dt = dt or min(space.h / 25, space.T / 400)
        self.targets = Targets(problem, space)
        self.theta_syms = [sm.find(n).symbol for n, _, _ in space.params]
        ex = explicit(sm, keep=self.theta_syms)
        self.ex = ex
        vals = sm.param_values(self.theta_syms)
        self.xs = [s.symbol for s in sm.states]
        self.us = [u.symbol for u in sm.inputs]
        t = sm.time
        args = [t, self.xs, self.us, self.theta_syms]
        self.f = sp.lambdify(args, [ex.der[d] for d in sm.ders], SCALAR, cse=True)
        self.g = {}
        for gid, e in self.targets.expr.items():
            e = sp.sympify(e).xreplace(ex.alg).xreplace(vals)
            self.g[gid] = sp.lambdify(args, e, SCALAR)
        self.x0f = sp.lambdify([self.theta_syms],
                               [sp.sympify(s).xreplace(vals) for s in sm.starts()], SCALAR)
        self.in_index = {u.name: i for i, u in enumerate(sm.inputs)}
        self.st_index = {s.name: i for i, s in enumerate(sm.states)}

    def run(self, scn: Scenario, label: str = "", signals: dict | None = None,
            events=(), budget: float | None = None) -> Run:
        """Simulate `scn`; `signals` (scalar input -> function of t, held over each step) replaces
        the scenario's channels and references (replay of a recorded run)."""
        sp_, nU = self.space, len(self.us)
        theta = [scn.theta[n] for n, _, _ in sp_.params]
        x0 = np.array(self.x0f(theta), float).reshape(-1)
        for n, v in scn.x0.items():
            x0[self.st_index[n]] = v
        replaying = signals is not None
        chans = [] if replaying else [(self.in_index[c.name], sp_.channel_fn(scn, c))
                                      for c in sp_.channels]
        refs = [] if replaying else [(r, [self.in_index[n] for n in r.targets],
                                      sp_.top_fn(scn, r)) for r in sp_.refs]
        r0 = np.array([] if replaying else [v for r in sp_.refs for v in r.start], float)
        held = [(self.in_index[n], f) for n, f in (signals or {}).items()]
        breaks = sp_.breaks(scn) if signals is None else sorted(events)

        def held_at(th):
            """The piecewise-constant inputs, held over a (sub)step from its start `th`."""
            u = np.zeros(nU)
            for i, f in (held if signals is not None else chans):
                u[i] = f(th)
            return u

        def inputs(t, rs, base):
            if signals is not None or not refs:
                return base
            u = base.copy()
            k = 0
            for r, idx, top in refs:
                for j in range(r.order):
                    u[idx[j]] = rs[k + j]
                u[idx[r.order]] = top(t)
                k += r.order
            return u

        def dref(t, rs):
            out = np.empty(len(rs))
            k = 0
            for r, _, top in refs:
                for j in range(r.order):
                    out[k + j] = rs[k + j + 1] if j + 1 < r.order else top(t)
                k += r.order
            return out

        def F(t, x, rs, base):
            u = inputs(t, rs, base)
            return np.asarray(self.f(t, x, u, theta), float).reshape(-1), dref(t, rs)

        def rk4(t0, h, x, rs):
            base = held_at(t0)
            k1, l1 = F(t0, x, rs, base)
            k2, l2 = F(t0 + h / 2, x + h / 2 * k1, rs + h / 2 * l1, base)
            k3, l3 = F(t0 + h / 2, x + h / 2 * k2, rs + h / 2 * l2, base)
            k4, l4 = F(t0 + h, x + h * k3, rs + h * l3, base)
            return (x + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4),
                    rs + h / 6 * (l1 + 2 * l2 + 2 * l3 + l4))

        T = sp_.T
        n = int(np.ceil(T / self.dt - 1e-9)) + 1
        ts = np.linspace(0.0, T, n)
        bk = np.asarray(breaks, float)
        X = np.empty((n, len(x0)))
        U = np.empty((n, nU))
        x, rs = x0.astype(float), r0
        stop = None if budget is None else _time.time() + max(float(budget), 0.05)
        for k, t in enumerate(ts):
            if stop is not None and k % 100 == 0 and _time.time() > stop:
                raise TimeoutError(f"simulation stopped at t = {t:g}: wall-clock budget spent")
            X[k] = x
            U[k] = inputs(t, rs, held_at(t))
            if k == n - 1:
                break
            t1 = ts[k + 1]
            cuts = bk[(bk > t) & (bk < t1)] if len(bk) else []
            t0 = t
            for tb in [*cuts, t1]:
                # signals are held over each (sub)step at their value at its start
                x, rs = rk4(t0, tb - t0, x, rs)
                t0 = tb
            if not np.all(np.isfinite(x)):
                raise FloatingPointError(f"non-finite state at t = {t1:g}")
        out = {gid: np.asarray([float(fn(ts[k], X[k], U[k], theta)) for k in range(n)])
               for gid, fn in self.g.items()}
        return Run(ts, out, {s.name: X[:, i] for i, s in enumerate(self.sm.states)},
                   {u.name: U[:, i] for i, u in enumerate(self.sm.inputs)},
                   dict(scn.theta), dict(scn.x0), label, self.name, list(breaks))


def _mo(name: str) -> str:
    return re.sub(r"\W", "_", name)


def _lit(x: float) -> str:
    return repr(float(x))


_IDENT = re.compile(r"[A-Za-z_]\w*$")


def _scan(text: str, i: int, stops: str) -> int:
    """Index of the first character in `stops` at nesting depth 0 from `i` (outside strings)."""
    depth, q = 0, None
    while i < len(text):
        ch = text[i]
        if q:
            if ch == "\\":
                i += 1
            elif ch == q:
                q = None
        elif ch in "\"'":
            if depth == 0 and ch in stops:
                return i
            q = ch
        elif ch in "({[":
            depth += 1
        elif ch in ")}]":
            if depth == 0 and ch in stops:
                return i
            depth -= 1
        elif depth == 0 and ch in stops:
            return i
        i += 1
    raise ValueError("unbalanced declaration")


def rewrite_decl(text: str, base: str, *, start: str | None = None, fixed: str = "",
                 binding: str | None = None, uninput: bool = False) -> str:
    """Edit the declaration of `base` in rumoca's flat Modelica: replace its modifiers by
    `start = …, <fixed>`, replace its binding, or drop its `input` prefix. rumoca rejects
    modifiers on quoted names from outside (`sys('plant.x'(start = p))`: "unknown modifier"),
    so the harness edits the problem model itself."""
    nm = f"'{base}'" if not _IDENT.match(base) else base
    pat = re.compile(r"(?m)^(\s*)((?:(?:parameter|input|output|discrete|flow|stream)\s+)*)"
                     r"Real(\[[^\]]*\])?\s+" + re.escape(nm) + r"(?=[\s(=;\"])")
    m = pat.search(text)
    if m is None:
        raise ValueError(f"no declaration of {nm} in the problem model")
    head = m.group(1) + (re.sub(r"\binput\s+", "", m.group(2)) if uninput else m.group(2)) + \
        "Real" + (m.group(3) or "") + " " + nm
    i = m.end()
    j = i
    while j < len(text) and text[j] == " ":
        j += 1
    mods = None
    if j < len(text) and text[j] == "(":
        k = _scan(text, j + 1, ")")
        mods, j = text[j + 1:k], k + 1
    if start is not None:
        mods = f"start = {start}" + (f", {fixed}" if fixed else "")
    rest_start = j
    while j < len(text) and text[j] == " ":
        j += 1
    bind = None
    if j < len(text) and text[j] == "=":
        k = _scan(text, j + 1, "\";")
        bind, rest_start = text[j + 1:k].strip(), k
    if binding is not None:
        bind = binding
    out = head + (f"({mods})" if mods is not None else "") + (f" = {bind} " if bind else " ")
    return text[:m.start()] + out + text[rest_start:].lstrip(" ")


def unquote_identifiers(text: str) -> tuple[str, dict]:
    """Replace every quoted identifier (`'plant.x'`) by a plain one (`q_plant_x`), skipping
    string literals. rumoca's casadi-ode target writes quoted names into Python string
    literals unescaped (`STATE_NAMES = [''plant.x'', ...]`, a SyntaxError), so harnesses use
    plain names. Returns (text, {original name: new identifier})."""
    out, names, used = [], {}, set(re.findall(r"[A-Za-z_]\w*", text))
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif ch == "'":
            j = i + 1
            while j < n and text[j] != "'":
                j += 2 if text[j] == "\\" else 1
            name = text[i + 1:j]
            if name not in names:
                base = "q_" + _mo(name)
                new, k = base, 1
                while new in used:
                    k += 1
                    new = f"{base}_{k}"
                used.add(new)
                names[name] = new
            out.append(names[name])
            i = j + 1
        else:
            out.append(ch)
            i += 1
    return "".join(out), names


class Harness:
    """Modelica source of the model rumoca simulates for a scenario.

    Two forms. *Wrapper* (DynaCert 1 annotated plants, `validate.legacy`): `model DynacertV_<P>`
    instantiates the plant class as `sys`, with `start` and array-parameter modifiers. *Flat*
    (the front end's problem model, `problem.text`): a copy of the flat problem model,
    renamed, with boxed starts and interval array parameters rewritten in place and its inputs
    turned into variables bound by the harness equations (rumoca does not accept modifiers on
    quoted names such as `'plant.x'` from outside).

    `drive="signals"` binds every plant input to its scenario signal (channels as `if time <
    e_k` chains, references as integrator chains, others 0). `drive="scalar"` binds each input
    component to its own scalar `input Real u_k` (for rumoca's CasADi export, which mishandles
    array inputs)."""

    def __init__(self, space: ScenarioSpace, plant_class: str, flat_text: str | None = None,
                 drive: str = "signals"):
        self.space = sp_ = space
        sm, K = space.sm, space.dist.segments
        self.flat = flat_text is not None
        self.prefix = "" if self.flat else "sys."
        self.renamed: dict | None = None    # flat mode: quoted name -> plain identifier
        tag = "V" if drive == "signals" else "C"
        self.cls = f"Dynacert{tag}_{_mo(plant_class)}"
        decl, eqs, mods = [], [], []
        text = flat_text
        self.pnames = {}                    # scenario coordinate -> harness parameter
        vals = sm.param_values()
        nominal_start = [sp.sympify(s).xreplace(vals) for s in sm.starts()]
        # boxed start values, grouped by base variable
        boxed = {n for n, _, _ in sp_.box}
        for v in sm.model.states:
            els = [e for e in sm.states if e.base == v.name]
            if not any(e.name in boxed for e in els):
                continue
            items = []
            for e in els:
                i = sm.states.index(e)
                if e.name in boxed:
                    p = f"x0_{_mo(e.name)}"
                    decl.append(f"  parameter Real {p} = {_lit(float(nominal_start[i]))};")
                    self.pnames[("x0", e.name)] = p
                    items.append(p)
                else:
                    items.append(_lit(float(nominal_start[i])))
            scalar = len(els) == 1 and not els[0].index
            st = items[0] if scalar else self._array(els, items)
            fx = "fixed = true" if scalar else "each fixed = true"
            if self.flat:
                text = rewrite_decl(text, v.name, start=st, fixed=fx)
            else:
                mods.append(f"{v.name}(start = {st}, {fx})")
        # interval parameters: scalars directly (`sys.c`), array elements via harness parameters
        unc = {n for n, _, _ in sp_.params}
        for v in sm.model.params:
            els = [e for e in sm.params if e.base == v.name]
            if not any(e.name in unc for e in els):
                continue
            if len(els) == 1 and not els[0].index:
                self.pnames[("theta", els[0].name)] = self.ref(els[0].name)
                continue
            items = []
            for e in els:
                p = f"th_{_mo(e.name)}"
                decl.append(f"  parameter Real {p} = "
                            f"{_lit(float(sp.sympify(e.symbol).xreplace(vals)))};")
                if e.name in unc:
                    self.pnames[("theta", e.name)] = p
                items.append(p)
            if self.flat:
                text = rewrite_decl(text, v.name, binding=self._array(els, items))
            else:
                mods.append(f"{v.name} = {self._array(els, items)}")
        if drive == "scalar":
            self.unames = [f"u_{k + 1}" for k in range(len(sm.inputs))]
            decl += [f"  input Real {n};" for n in self.unames]
            eqs += [f"  {self.ref(u.name)} = {n};" for u, n in zip(sm.inputs, self.unames)]
        else:
            eqs += self._signals(decl)
        if self.flat:
            for v in sm.model.inputs:
                text = rewrite_decl(text, v.name, uninput=True)
            self.src, self.renamed = unquote_identifiers(self._splice(text, decl, eqs))
            self.pnames = {k: self._plain(v) for k, v in self.pnames.items()}
        else:
            inst = f"  {plant_class} sys" + (f"({', '.join(mods)})" if mods else "") + ";"
            self.src = "\n".join([f"model {self.cls}", inst, *decl, "equation", *eqs,
                                  f"end {self.cls};", ""])

    def ref(self, name: str) -> str:
        """Modelica reference to the scalar `name` inside the harness."""
        e = self.space.sm.find(name)
        base = e.base if e is not None else name
        if self.flat and not _IDENT.match(base):
            base = self.renamed[base] if self.renamed is not None else f"'{base}'"
        idx = f"[{','.join(map(str, e.index))}]" if e is not None and e.index else ""
        return self.prefix + base + idx

    def _plain(self, ref: str) -> str:
        if ref.startswith("'") and self.renamed is not None:
            return self.renamed[ref[1:ref.index("'", 1)]] + ref[ref.index("'", 1) + 1:]
        return ref

    def _signals(self, decl) -> list:
        sp_, K, eqs = self.space, self.space.dist.segments, []
        driven = set()
        for c in sp_.channels:
            ps = [f"w_{_mo(c.name)}_{k + 1}" for k in range(K)]
            es = [f"e_{_mo(c.name)}_{k + 1}" for k in range(K - 1)]
            decl += [f"  parameter Real {p} = 0;" for p in ps]
            decl += [f"  parameter Real {e} = {_lit(sp_.h * (k + 1))};" for k, e in enumerate(es)]
            chain = (f"if time < {es[0]} then {ps[0]}" + "".join(
                f" elseif time < {es[k]} then {ps[k]}" for k in range(1, K - 1))
                + f" else {ps[-1]}") if K > 1 else ps[0]
            eqs.append(f"  {self.ref(c.name)} = {_lit(c.center)} + {_lit(c.half)} * ({chain});")
            driven.add(c.name)
        H = sp_.dist.harmonics
        for r in sp_.refs:
            terms = []
            for j in range(H):
                a, f, p = (f"r_{_mo(r.name)}_{s}{j + 1}" for s in "afp")
                decl.append(f"  parameter Real {a} = 0, {f} = 0, {p} = 0;")
                terms.append(f"{a} * sin({_lit(TWO_PI)} * {f} * time + {p})"
                             + (f" - {a} * sin({p})" if r.top0 is not None else ""))
            top = (f"{_lit(r.top0)} + " if r.top0 is not None else "") + " + ".join(terms)
            chain = [f"ref_{_mo(r.name)}_{k}" for k in range(r.order)]
            for k, s in enumerate(chain):
                decl.append(f"  Real {s}(start = {_lit(r.start[k])}, fixed = true);")
                nxt = chain[k + 1] if k + 1 < r.order else f"({top})"
                eqs.append(f"  der({s}) = {nxt};")
                eqs.append(f"  {self.ref(r.targets[k])} = {s};")
            eqs.append(f"  {self.ref(r.targets[r.order])} = {top};")
            driven.update(r.targets)
        for u in sp_.sm.inputs:
            if u.name not in driven:
                eqs.append(f"  {self.ref(u.name)} = 0;")
        return eqs

    def _splice(self, text: str, decl, eqs) -> str:
        lines = text.strip().splitlines()
        m = re.match(r"\s*(?:class|model|block)\s+(\S+)", lines[0])
        if m is None or not re.match(r"\s*end\s+" + re.escape(m.group(1)) + r"\s*;", lines[-1]):
            raise ValueError("the problem model is not one flat class")
        body = lines[1:-1]
        k = next((i for i, l_ in enumerate(body) if l_.strip() == "equation"), None)
        if k is None:
            body = body + ["equation", *eqs]
        else:
            body = body[:k + 1] + eqs + body[k + 1:]
        return "\n".join([f"model {self.cls}", *decl, *body, f"end {self.cls};", ""])

    @staticmethod
    def _array(els, items) -> str:
        if len(els[0].index) == 1:
            return "{" + ", ".join(items) + "}"
        rows = max(e.index[0] for e in els)
        return "{" + ", ".join("{" + ", ".join(it for e, it in zip(els, items) if e.index[0] == i)
                               + "}" for i in range(1, rows + 1)) + "}"

    def params(self, scn: Scenario) -> dict:
        sp_ = self.space
        p = {}
        for c in sp_.channels:
            p.update({f"w_{_mo(c.name)}_{k + 1}": float(v)
                      for k, v in enumerate(scn.levels[c.name])})
            p.update({f"e_{_mo(c.name)}_{k + 1}": float(e)
                      for k, e in enumerate(sp_.edges(scn, c.name))})
        for r in sp_.refs:
            s = scn.ref_scale.get(r.name, 1.0) * sp_.ref_amp_scale(r)
            for j, (a, f, ph) in enumerate(np.asarray(scn.refs[r.name], float)):
                p.update({f"r_{_mo(r.name)}_a{j + 1}": float(a) * s,
                          f"r_{_mo(r.name)}_f{j + 1}": float(f),
                          f"r_{_mo(r.name)}_p{j + 1}": float(ph)})
        p.update({self.pnames[("theta", n)]: float(v) for n, v in scn.theta.items()})
        p.update({self.pnames[("x0", n)]: float(v) for n, v in scn.x0.items()})
        return p


def harness_for(problem, space: ScenarioSpace, drive: str = "signals") -> tuple[Harness, list]:
    """The harness for `problem` and the rumoca session roots: the front end's flat problem
    model (`problem.text`) when present, else a wrapper around the plant class."""
    text = getattr(problem, "text", None)
    if text:
        m = re.search(r"(?m)^\s*(?:class|model|block)\s+(\S+)", text)
        return Harness(space, m.group(1), text, drive), []
    spec = problem.spec
    source = Path(getattr(problem, "source", None) or spec.source)
    plant = getattr(problem, "plant_class", None) or spec.plant_class or space.sm.model.name
    return Harness(space, plant, None, drive), [str(source.resolve())]


class RumocaBackend:
    name = "rumoca"

    def __init__(self, problem, space: ScenarioSpace, dt: float | None = None,
                 solver: str | None = None):
        import rumoca

        self.rm, self.space, sm = rumoca, space, space.sm
        self.dt = dt or min(space.h / 25, space.T / 400)
        self.harness, roots = harness_for(problem, space)
        session = rumoca.Session(roots=roots)
        self.model = session.loads(self.harness.src, model=self.harness.cls,
                                   filename=f"{self.harness.cls}.mo")
        self.solver = solver
        self.per_sim_cap = 10.0
        self.fallbacks = []
        known = set(self.model.parameters.names)
        for key, p in self.harness.pnames.items():
            if p not in known:
                raise ValueError(f"{key[1]}: harness parameter {p} is not tunable in rumoca")
        self.targets = Targets(problem, space)
        self.vals = sm.param_values([sm.find(n).symbol for n, _, _ in space.params])
        self._g = {}
        for gid, e in self.targets.expr.items():
            if gid in self.targets.var:
                continue
            e = sp.sympify(e).xreplace(self.vals)
            syms = sorted(e.free_symbols, key=str)
            self._g[gid] = (syms, sp.lambdify(syms, e, "numpy"))

    def _config(self, solver, budget):
        if solver is None and budget is None:
            return None
        kw = {}
        if solver:
            kw["solver"] = solver
        if budget is not None:
            kw["max_wall_seconds"] = max(float(budget), 0.05)
        return self.rm.SimConfig(**kw)

    def run(self, scn: Scenario, label: str = "", budget: float | None = None) -> Run:
        """Simulate with rumoca's default solver, capped at `per_sim_cap` seconds (and the
        caller's budget); on failure or timeout re-solve the same scenario with `rk-like`.

        The cap matters: on ValveGainTwoSwitches the default and bdf solvers stall (no progress
        in 10+ s, unbounded without a cap) when a constant disturbance drives x onto the
        switching surface |x| = band and it slides there (Zeno events), while rk-like finishes
        in 0.1 s. Re-solving the same scenario keeps mu unbiased."""
        p = self.harness.params(scn)
        T = self.space.T
        cap = self.per_sim_cap if budget is None else min(self.per_sim_cap, budget)
        try:
            r = self.model.simulate((0.0, T), dt=self.dt, params=p,
                                    config=self._config(self.solver, cap))
        except self.rm.SimulationError as e:
            if self.solver == "rk-like":
                raise
            self.fallbacks.append((label, " ".join(str(e).split())[:200]))
            if "timeout" in str(e).lower():
                self.solver = "rk-like"     # sticky: don't pay the cap again on every run
            left = None if budget is None else budget - cap
            if left is not None and left <= 0.05:
                raise
            r = self.model.simulate((0.0, T), dt=self.dt, params=p,
                                    config=self._config("rk-like", left))
        names = set(r.names)
        col = lambda n: np.asarray(r[n], float)  # noqa: E731
        ref = self.harness.ref
        out = {}
        for gid in self.targets.expr:
            if gid in self.targets.var:
                out[gid] = col(ref(self.targets.var[gid]))
            else:
                syms, fn = self._g[gid]
                theta = {self.space.sm.find(n).symbol: v for n, v in scn.theta.items()}
                args = [theta.get(s) if s in theta else col(ref(str(s))) for s in syms]
                out[gid] = np.asarray(fn(*args), float) * np.ones(len(r.time))
        sm = self.space.sm
        ins = {u.name: col(ref(u.name)) for u in sm.inputs if ref(u.name) in names}
        sts = {s.name: col(ref(s.name)) for s in sm.states if ref(s.name) in names}
        return Run(np.asarray(r.time, float), out, sts, ins, dict(scn.theta), dict(scn.x0),
                   label, self.name, self.space.breaks(scn))


def available_rumoca() -> str | None:
    try:
        import rumoca  # noqa: F401
    except ImportError:
        return "rumoca Python binding not installed"
    return None


def backend(problem, space: ScenarioSpace, name: str = "auto", dt=None):
    if name == "auto":
        name = "rumoca" if available_rumoca() is None and (
            getattr(problem, "source", None) or problem.spec.source) else "sympy"
    if name == "rumoca":
        return RumocaBackend(problem, space, dt)
    if name == "sympy":
        return SympyBackend(problem, space, dt)
    raise ValueError(f"unknown backend {name!r} (auto, rumoca, sympy)")
