"""Admissible scenarios of a spec: what the validators sample and search.

A scenario fixes everything an assumption leaves open, and nothing else:

| Assumption | Scenario coordinates |
|---|---|
| `Interval` | one constant per parameter, in [min, max] |
| `Box` | one start value per state component, in [min_i, max_i] |
| `PeakBounded` | per component, a piecewise-constant signal in [-bound_i, bound_i] |
| `VaryingInterval` | a piecewise-constant signal in [min, max] |
| `BallBounded` | a piecewise-constant vector signal with Euclidean norm <= radius |
| `Reference` | the free top derivative (a sum of sinusoids), lower derivatives integrated from `start` |
| `ReferenceEnvelope` | the same, scaled down until every derivative stays within its bound |

Every sampled scenario lies in the sets by construction (`ScenarioSpace.admissible` checks it
again). Piecewise-constant signals on `segments` intervals of [0, T] are measurable, so each is a
member of the L-infinity set the claim quantifies over; they are a subset, so validators find
lower bounds on the worst case only.

Targets are resolved against the problem's model: a target is a variable name of the model
(`c`, `d[2]`), or the same name with the plant instance prefix (`plant.c`).
"""

from __future__ import annotations

import bisect
import math
from dataclasses import dataclass, field

import numpy as np

from ..spec import sets as S
from .symbolic import ScalarModel

TWO_PI = 2 * math.pi
DEFAULT_T = 10.0
DEFAULT_T_NOTE = ("the spec claims every horizon T; validators simulate the documented "
                  f"default [0, {DEFAULT_T:g}] (pass T to change it)")


def horizon(spec: S.Spec, T: float | None) -> tuple[float, str]:
    """The simulated horizon and how it was chosen: `T` if given, else the spec's horizon,
    else `DEFAULT_T` (the spec says every T; a finite simulation must pick one)."""
    if T is not None:
        return float(T), f"horizon [0, {float(T):g}] given by the caller"
    if spec.horizon is not None:
        return float(spec.horizon), f"spec horizon [0, {float(spec.horizon):g}]"
    return DEFAULT_T, DEFAULT_T_NOTE


def _per(x, n: int) -> list[float]:
    if isinstance(x, (list, tuple)):
        if len(x) == 1:
            return [float(x[0])] * n
        if len(x) != n:
            raise ValueError(f"{len(x)} values for {n} components")
        return [float(v) for v in x]
    return [float(x)] * n


class Resolver:
    """Spec target names -> scalar names of the model."""

    def __init__(self, sm: ScalarModel, spec: S.Spec):
        self.sm, self.prefixes = sm, [f"{spec.plant}."] if spec.plant else []

    def scalar(self, target: str) -> str:
        cands = [target] + [target[len(p):] for p in self.prefixes if target.startswith(p)]
        for c in cands:
            if self.sm.find(c) is not None:
                return c
        raise KeyError(f"target {target!r} is not a scalar variable of {self.sm.model.name}")

    def elements(self, target: str) -> list[str]:
        """A scalar target, or every element of an array variable named by `target`."""
        try:
            return [self.scalar(target)]
        except KeyError:
            pass
        cands = [target] + [target[len(p):] for p in self.prefixes if target.startswith(p)]
        for c in cands:
            els = [e.name for e in self.sm.by_name.values() if e.base == c and e.index]
            if els:
                return els
        raise KeyError(f"target {target!r} is not a variable of {self.sm.model.name}")

    def targets(self, ts) -> list[str]:
        return [e for t in ts for e in self.elements(t)]


@dataclass
class Channel:
    """A scalar input driven by a piecewise-constant signal: value = center + half * level,
    level in [-1, 1] (per component of a ball group: the level vector has norm <= 1)."""
    name: str                # scalar input name in the model
    center: float
    half: float
    group: str | None = None  # BallBounded block name
    source: str = ""         # assumption block name


@dataclass
class Ref:
    """A reference: chain inputs (derivatives 0..order-1, integrated) and the free top
    derivative `targets[order]`."""
    name: str
    targets: list            # scalar input names, derivative k at index k
    order: int
    start: list              # initial values of derivatives 0..order-1
    top0: float | None       # initial value of the free derivative, if the spec gives one
    bounds: list | None      # envelope per derivative 0..order, or None


@dataclass
class Scenario:
    theta: dict = field(default_factory=dict)    # interval parameter -> value
    x0: dict = field(default_factory=dict)       # boxed state component -> start value
    levels: dict = field(default_factory=dict)   # channel -> K levels in [-1, 1]
    refs: dict = field(default_factory=dict)     # reference -> (H, 3) amp, freq, phase
    ref_scale: dict = field(default_factory=dict)  # reference -> scale applied (envelope)
    # channel -> K-1 nondecreasing segment boundaries; absent means the uniform grid
    edges: dict = field(default_factory=dict)

    def to_json(self) -> dict:
        return {"theta": self.theta, "x0": self.x0,
                "levels": {k: np.asarray(v).tolist() for k, v in self.levels.items()},
                "refs": {k: np.asarray(v).tolist() for k, v in self.refs.items()},
                "ref_scale": self.ref_scale,
                "edges": {k: np.asarray(v).tolist() for k, v in self.edges.items()}}

    @staticmethod
    def from_json(d: dict) -> "Scenario":
        return Scenario(dict(d["theta"]), dict(d.get("x0", {})),
                        {k: np.array(v) for k, v in d["levels"].items()},
                        {k: np.array(v) for k, v in d["refs"].items()},
                        dict(d.get("ref_scale", {})),
                        {k: np.array(v) for k, v in d.get("edges", {}).items()})

    def copy(self) -> "Scenario":
        return Scenario.from_json(self.to_json())


@dataclass
class Distribution:
    """The sampling distribution mu inside the sets (recorded with every Monte Carlo result).

    Signals are piecewise constant on `segments` intervals, each value held for a random number
    of segments from `holds`; with probability `p_bang` a signal is bang-bang (the set's
    endpoints, where worst cases of linear systems live), else uniform. Parameters and boxed
    start values are at a random endpoint with probability `p_vertex`, else uniform. A free
    reference derivative is a sum of `harmonics` sinusoids; without an envelope its amplitude is
    drawn from `ref_amp` (the set is unbounded, so this is a test distribution, not a sample of
    the set's extent)."""
    segments: int = 40
    holds: tuple = (1, 2, 4, 8)
    p_bang: float = 0.5
    p_vertex: float = 0.5
    harmonics: int = 3
    ref_amp: tuple = (0.0, 1.0)
    ref_freq: tuple = (0.05, 0.5)


class ScenarioSpace:
    """The admissible scenarios of `spec` on [0, T], over the scalar model `sm`."""

    def __init__(self, sm: ScalarModel, spec: S.Spec, T: float, dist: Distribution | None = None):
        self.sm, self.spec, self.T = sm, spec, float(T)
        self.dist = dist or Distribution()
        self.h = self.T / self.dist.segments
        self._uniform = self.h * np.arange(1, self.dist.segments)
        rs = self.resolve = Resolver(sm, spec)
        self.params: list[tuple[str, float, float]] = []     # (scalar param, lo, hi)
        self.nominal: dict = {}
        self.box: list[tuple[str, float, float]] = []        # (scalar state, lo, hi)
        self.channels: list[Channel] = []
        self.groups: dict[str, list[int]] = {}               # ball -> channel indices
        self.refs: list[Ref] = []
        self.unsupported: list[str] = []
        env = {e.reference: e for e in spec.of(S.ReferenceEnvelope)}
        for a in spec.assumptions:
            if isinstance(a, S.Interval):
                n = rs.scalar(a.target)
                self.params.append((n, float(a.min), float(a.max)))
                self.nominal[n] = float(a.nominal)
            elif isinstance(a, S.Box):
                ts = rs.targets(a.targets)
                for n, lo, hi in zip(ts, _per(a.min, len(ts)), _per(a.max, len(ts))):
                    self.box.append((n, lo, hi))
            elif isinstance(a, S.PeakBounded):
                ts = rs.targets(a.targets)
                for n, b in zip(ts, _per(a.bound, len(ts))):
                    self.channels.append(Channel(n, 0.0, b, None, a.name))
            elif isinstance(a, S.VaryingInterval):
                for n in rs.elements(a.target):
                    lo, hi = float(a.min), float(a.max)
                    self.channels.append(Channel(n, (lo + hi) / 2, (hi - lo) / 2, None, a.name))
            elif isinstance(a, S.BallBounded):
                ts = rs.targets(a.targets)
                k0 = len(self.channels)
                for n in ts:
                    self.channels.append(Channel(n, 0.0, float(a.radius), a.name, a.name))
                self.groups[a.name] = list(range(k0, len(self.channels)))
            elif isinstance(a, S.Reference):
                ts = rs.targets(a.targets)
                if len(ts) != a.order + 1:
                    raise ValueError(f"reference {a.name}: {len(ts)} targets for order {a.order}")
                st = list(a.start) if isinstance(a.start, (list, tuple)) else [a.start]
                st = [float(v) for v in st]
                if len(st) == 1 and a.order > 1:
                    st = st * a.order            # a scalar start applies to each derivative
                st += [0.0] * (a.order - len(st))
                top0 = st[a.order] if len(st) > a.order else None
                e = env.get(a.name)
                self.refs.append(Ref(a.name, ts, a.order, st[:a.order], top0,
                                     _per(e.bounds, a.order + 1) if e else None))
        ch = [c.name for c in self.channels]
        if len(set(ch)) != len(ch):
            raise ValueError("an input is bound by two assumptions")
        driven = set(ch) | {t for r in self.refs for t in r.targets}
        self.undriven = [u.name for u in sm.inputs if u.name not in driven]

    # --- sampling from mu ------------------------------------------------------------------
    def _corner_or_uniform(self, rng, lo, hi):
        D = self.dist
        return float(rng.choice([lo, hi])) if rng.random() < D.p_vertex else float(rng.uniform(lo, hi))

    def sample(self, rng: np.random.Generator) -> Scenario:
        D, K = self.dist, self.dist.segments
        theta = {n: self._corner_or_uniform(rng, lo, hi) for n, lo, hi in self.params}
        x0 = {n: self._corner_or_uniform(rng, lo, hi) for n, lo, hi in self.box}
        levels = {}
        grouped = {i for g in self.groups.values() for i in g}
        for i, c in enumerate(self.channels):
            if i in grouped:
                continue
            hold = int(rng.choice(D.holds))
            m = -(-K // hold)
            v = rng.choice([-1.0, 1.0], m) if rng.random() < D.p_bang else rng.uniform(-1, 1, m)
            levels[c.name] = np.repeat(v, hold)[:K]
        for g, idx in self.groups.items():
            hold = int(rng.choice(D.holds))
            m = -(-K // hold)
            z = rng.standard_normal((m, len(idx)))
            z /= np.maximum(np.linalg.norm(z, axis=1, keepdims=True), 1e-300)
            if rng.random() >= D.p_bang:      # inside the ball, uniform in volume
                z *= rng.uniform(0, 1, (m, 1)) ** (1 / len(idx))
            z = np.repeat(z, hold, axis=0)[:K]
            for j, i in enumerate(idx):
                levels[self.channels[i].name] = z[:, j]
        refs = {}
        for r in self.refs:
            amp_hi = 1.0 if r.bounds else D.ref_amp[1]
            refs[r.name] = np.column_stack([
                rng.uniform(D.ref_amp[0] if not r.bounds else 0.0, amp_hi, D.harmonics) / D.harmonics,
                rng.uniform(*D.ref_freq, D.harmonics),
                rng.uniform(0, TWO_PI, D.harmonics)])
        scn = Scenario(theta, x0, levels, refs)
        self.fit_references(scn)
        return scn

    # --- signals ----------------------------------------------------------------------------
    def edges(self, scn: Scenario, name: str) -> np.ndarray:
        e = scn.edges.get(name)
        return np.asarray(e, float) if e is not None else self._uniform

    def level_at(self, scn: Scenario, name: str, t: float) -> float:
        # the same floats as `breaks` and the harness's `time < e_k`, so a switch time falls
        # in the segment after it everywhere
        lv = scn.levels[name]
        k = int(np.searchsorted(self.edges(scn, name), t, side="right"))
        return float(lv[min(k, len(lv) - 1)])

    def channel_fn(self, scn: Scenario, c: Channel):
        """The channel's signal; same lookup as `level_at`, precomputed for speed."""
        el = self.edges(scn, c.name).tolist()
        lv = np.asarray(scn.levels[c.name], float).tolist()
        last, cen, half = len(lv) - 1, c.center, c.half
        return lambda t: cen + half * lv[min(bisect.bisect_right(el, t), last)]

    def breaks(self, scn: Scenario) -> list[float]:
        """Times where some channel may switch."""
        out = set()
        for c in self.channels:
            out.update(float(e) for e in self.edges(scn, c.name))
        return sorted(e for e in out if 0 < e < self.T)

    def ref_amp_scale(self, r: Ref) -> float:
        """Amplitude of the free derivative per unit coefficient: its envelope bound, or 1."""
        return float(r.bounds[r.order]) if r.bounds else 1.0

    def top_fn(self, scn: Scenario, r: Ref):
        """The free top derivative of reference `r` as a function of t."""
        c = np.asarray(scn.refs[r.name], float)
        s = scn.ref_scale.get(r.name, 1.0) * self.ref_amp_scale(r)
        a, f, p = c[:, 0] * s, c[:, 1], c[:, 2]
        if r.top0 is None:
            return lambda t: float(np.sum(a * np.sin(TWO_PI * f * t + p)))
        base = r.top0
        return lambda t: base + float(np.sum(a * (np.sin(TWO_PI * f * t + p) - np.sin(p))))

    def ref_chain(self, scn: Scenario, r: Ref, n: int = 2001):
        """(t, derivatives 0..order on the grid), integrating the free derivative with the
        trapezoid rule (only to check the envelope)."""
        t = np.linspace(0, self.T, n)
        top = self.top_fn(scn, r)
        D = np.empty((r.order + 1, n))
        D[r.order] = [top(tt) for tt in t]
        for k in range(r.order - 1, -1, -1):
            D[k] = r.start[k] + np.concatenate(
                [[0.0], np.cumsum(0.5 * (D[k + 1][1:] + D[k + 1][:-1]) * np.diff(t))])
        return t, D

    def ref_ok(self, scn: Scenario, r: Ref) -> bool:
        if not r.bounds:
            return True
        _, D = self.ref_chain(scn, r)
        return all(np.max(np.abs(D[k])) <= r.bounds[k] * (1 - 1e-9) for k in range(r.order + 1))

    def fit_references(self, scn: Scenario, tries: int = 30) -> None:
        """Scale each enveloped reference's free derivative down until every derivative stays
        within its bound; raises if even the zero signal leaves the envelope."""
        for r in self.refs:
            if not r.bounds:
                continue
            s = scn.ref_scale.get(r.name, 1.0)
            for _ in range(tries):
                scn.ref_scale[r.name] = s
                if self.ref_ok(scn, r):
                    break
                s *= 0.7
            else:
                scn.ref_scale[r.name] = 0.0
                if not self.ref_ok(scn, r):
                    raise ValueError(f"reference {r.name}: no admissible signal found inside its "
                                     "envelope from its start values")

    # --- admissibility ------------------------------------------------------------------------
    def admissible(self, scn: Scenario, tol: float = 1e-9) -> bool:
        for n, lo, hi in self.params:
            if not lo - tol <= scn.theta[n] <= hi + tol:
                return False
        for n, lo, hi in self.box:
            if not lo - tol <= scn.x0[n] <= hi + tol:
                return False
        grouped = {i for g in self.groups.values() for i in g}
        for i, c in enumerate(self.channels):
            if i not in grouped and np.max(np.abs(scn.levels[c.name])) > 1 + tol:
                return False
        for idx in self.groups.values():
            Z = np.column_stack([scn.levels[self.channels[i].name] for i in idx])
            if np.max(np.linalg.norm(Z, axis=1)) > 1 + tol:
                return False
        return all(self.ref_ok(scn, r) for r in self.refs)

    def project(self, scn: Scenario) -> Scenario:
        """The nearest admissible scenario (clip intervals and boxes, scale ball levels)."""
        for n, lo, hi in self.params:
            scn.theta[n] = float(np.clip(scn.theta[n], lo, hi))
        for n, lo, hi in self.box:
            scn.x0[n] = float(np.clip(scn.x0[n], lo, hi))
        grouped = {i for g in self.groups.values() for i in g}
        for i, c in enumerate(self.channels):
            if i not in grouped:
                scn.levels[c.name] = np.clip(scn.levels[c.name], -1, 1)
        for idx in self.groups.values():
            Z = np.column_stack([scn.levels[self.channels[i].name] for i in idx])
            Z = Z / np.maximum(np.linalg.norm(Z, axis=1, keepdims=True), 1.0)
            for j, i in enumerate(idx):
                scn.levels[self.channels[i].name] = Z[:, j]
        self.fit_references(scn)
        return scn

    def regrid(self, scn: Scenario) -> Scenario:
        """The same scenario with moved switching times resampled onto the uniform grid."""
        if not scn.edges:
            return scn
        mid = self.h * (np.arange(self.dist.segments) + 0.5)
        out = scn.copy()
        out.edges = {}
        for n in scn.edges:
            out.levels[n] = np.asarray(scn.levels[n])[
                np.searchsorted(self.edges(scn, n), mid, side="right")]
        return out

    def nominal_scenario(self) -> Scenario:
        """Parameters at nominal, boxed starts at the box center, zero signals, zero references."""
        K, H = self.dist.segments, self.dist.harmonics
        th = {n: self.nominal.get(n, (lo + hi) / 2) for n, lo, hi in self.params}
        x0 = {n: (lo + hi) / 2 for n, lo, hi in self.box}
        lv = {c.name: np.full(K, 0.0 if c.half == 0 else -c.center / c.half if c.half else 0.0)
              for c in self.channels}
        for c in self.channels:
            lv[c.name] = np.clip(lv[c.name], -1, 1)
        refs = {r.name: np.zeros((H, 3)) for r in self.refs}
        scn = Scenario(th, x0, lv, refs)
        self.fit_references(scn)
        return scn

    # --- flat encoding for the cross-entropy search ---------------------------------------------
    def nbin(self) -> int:
        """Number of leading sign coordinates (box channels on the grid)."""
        grouped = {i for g in self.groups.values() for i in g}
        return self.dist.segments * sum(1 for i in range(len(self.channels)) if i not in grouped)

    def bounds_vec(self) -> tuple[np.ndarray, np.ndarray]:
        D, K = self.dist, self.dist.segments
        grouped = {i for g in self.groups.values() for i in g}
        lo, hi = [], []
        for i in range(len(self.channels)):
            if i not in grouped:
                lo += [-1.0] * K
                hi += [1.0] * K
        for i in range(len(self.channels)):
            if i in grouped:
                lo += [-1.0] * K
                hi += [1.0] * K
        for _, a, b in self.params:
            lo.append(a)
            hi.append(b)
        for _, a, b in self.box:
            lo.append(a)
            hi.append(b)
        for r in self.refs:
            amp = 1.0 if r.bounds else D.ref_amp[1]
            for _ in range(D.harmonics):
                lo += [0.0, D.ref_freq[0], 0.0]
                hi += [amp / D.harmonics, D.ref_freq[1], TWO_PI]
        return np.array(lo), np.array(hi)

    def _order(self) -> list[int]:
        grouped = {i for g in self.groups.values() for i in g}
        return ([i for i in range(len(self.channels)) if i not in grouped]
                + [i for i in range(len(self.channels)) if i in grouped])

    def encode(self, scn: Scenario) -> np.ndarray:
        scn = self.regrid(scn)
        parts = [np.asarray(scn.levels[self.channels[i].name], float) for i in self._order()]
        parts.append(np.array([scn.theta[n] for n, _, _ in self.params]))
        parts.append(np.array([scn.x0[n] for n, _, _ in self.box]))
        parts += [np.asarray(scn.refs[r.name], float).reshape(-1) for r in self.refs]
        return np.concatenate(parts) if parts else np.zeros(0)

    def decode(self, z: np.ndarray) -> Scenario:
        K, H, k = self.dist.segments, self.dist.harmonics, 0
        levels = {}
        for i in self._order():
            levels[self.channels[i].name] = np.array(z[k:k + K])
            k += K
        theta = {}
        for n, _, _ in self.params:
            theta[n] = float(z[k])
            k += 1
        x0 = {}
        for n, _, _ in self.box:
            x0[n] = float(z[k])
            k += 1
        refs = {}
        for r in self.refs:
            refs[r.name] = np.array(z[k:k + 3 * H]).reshape(H, 3)
            k += 3 * H
        return self.project(Scenario(theta, x0, levels, refs))

    def describe(self) -> list[str]:
        out = []
        out += [f"parameter {n} in [{lo:g}, {hi:g}]" for n, lo, hi in self.params]
        out += [f"start {n} in [{lo:g}, {hi:g}]" for n, lo, hi in self.box]
        out += [f"signal {c.name} in [{c.center - c.half:g}, {c.center + c.half:g}]"
                for c in self.channels if c.group is None]
        out += [f"signals {', '.join(self.channels[i].name for i in idx)} in a ball of radius "
                f"{self.channels[idx[0]].half:g}" for idx in self.groups.values()]
        out += [f"reference {r.name} (order {r.order}{', enveloped' if r.bounds else ''})"
                for r in self.refs]
        return out
