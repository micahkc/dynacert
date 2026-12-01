"""Validators: Monte Carlo and falsification inside the spec's assumption sets.

    from dynacert.validate import run
    ev = run(problem, kept={"REQ-12": Fraction(9, 10)}, n=200, budget_s=60)
    ev["REQ-12"].margin.verdict

The rules (DynaCert 2.0 spec, "Validation and verdicts"), each enforced here:

* sample only inside the assumption sets (`space.ScenarioSpace`): Interval, VaryingInterval,
  Box, PeakBounded, BallBounded, Reference/ReferenceEnvelope;
* simulate over the spec's horizon; when the spec claims every T, the documented default
  `space.DEFAULT_T` is used and every Evidence says so (`horizon`);
* compare against the kept (tightest) certified bound per guarantee, whichever method produced
  it (`kept`);
* read the same spec as the prover (`problem.spec`; nothing else is consulted).

Simulation is evidence about tightness, never a certificate: `worst` is an achieved value, so it
gives the upper end of the margin interval (`dynacert.verdict.margin`). A violating run (margin
upper end < 0) or a run above the kept bound is written as an MA-HS-CSV counterexample
(`mahscsv`). See docs/validation.md.
"""

from __future__ import annotations

import re
import tempfile
import time
from collections.abc import Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

import numpy as np

from ..spec import sets as S
from ..verdict import Margin, margin
from . import falsify as fz
from . import mahscsv
from . import montecarlo as mc
from .sim import SympyBackend, backend as make_backend
from .space import DEFAULT_T, Distribution, ScenarioSpace, horizon
from .symbolic import ScalarModel

__all__ = ["Evidence", "run", "DEFAULT_T", "kind_of", "tightest"]

METHODS = ("montecarlo", "falsify")


@dataclass
class Evidence:
    """Validation evidence for one guarantee."""
    guarantee: str                  # Guarantee.id
    kind: str                       # "bound" | "upper" | "lower"
    target: str
    worst: float | None             # sup|y| (Bound), sup y (Upper), inf y (Lower) found
    runs: int                       # simulations behind it (all methods)
    method: str                     # what found `worst` ("montecarlo", "falsify/adjoint/...")
    seconds: float
    counterexample: Path | None     # MA-HS-CSV of the worst run, if it violates
    margin: Margin                  # [(L - b)/s, (L - a)/s] from the kept bound and `worst`
    bound: Fraction | None = None   # the kept bound compared against
    bound_source: str | None = None
    T: float = DEFAULT_T
    horizon: str = ""               # how T was chosen
    complete: bool = True           # False: a budget stopped a method; partial result
    exceeds_bound: bool = False     # a run beyond the kept bound: simulator vs theorem
    probability: dict | None = None  # Monte Carlo scenario-bound statements
    methods: dict = field(default_factory=dict)   # per method: worst, runs, seconds, complete
    notes: list = field(default_factory=list)
    backend: str = ""

    @property
    def verdict(self):
        return self.margin.verdict


def kind_of(g) -> str:
    if isinstance(g, S.Bound):
        return "bound"
    if isinstance(g, S.Upper):
        return "upper"
    if isinstance(g, S.Lower):
        return "lower"
    raise TypeError(g)


def _value(kind: str, score: float | None) -> float | None:
    """Extremity score (larger is worse) -> the guarantee's worst value."""
    if score is None:
        return None
    return -score if kind == "lower" else score


def tightest(kind: str, entry) -> tuple[Fraction | None, str | None]:
    """The tightest of the kept bounds for one guarantee: a number, a sequence of numbers, or a
    mapping method -> number. Smallest for Bound/Upper, largest for Lower."""
    if entry is None:
        return None, None
    if isinstance(entry, Mapping):
        items = [(Fraction(v), str(k)) for k, v in entry.items()]
    elif isinstance(entry, (list, tuple, set)):
        items = [(Fraction(v), None) for v in entry]
    else:
        return Fraction(entry), None
    if not items:
        return None, None
    return (max if kind == "lower" else min)(items, key=lambda it: it[0])


def cert_dir(spec) -> Path | None:
    """`<checkout>/certs/Certs/<spec model>` if the spec source lies in a DynaCert 2 checkout
    (an ancestor with pyproject.toml and lean/), else None."""
    if not spec.source:
        return None
    here = Path(spec.source).resolve()
    for d in here.parents:
        if (d / "pyproject.toml").is_file() and (d / "lean").is_dir():
            return d / "certs" / "Certs" / spec.model
    return None


def _slug(s: str) -> str:
    return re.sub(r"[^A-Za-z0-9_.-]+", "_", s)


def run(problem, *, kept: dict | None = None, n: int = 200, seed: int = 0,
        T: float | None = None, budget_s: float | None = None, methods=METHODS,
        backend: str = "auto", out_dir: str | Path | None = None,
        runs_dir: str | Path | None = None, samples: int = 5, segments: int | None = None,
        beta=mc.BETA, verbose=None, worst_dir: str | Path | None = None,
        falsify_dir: str | Path | None = None) -> dict[str, Evidence]:
    """Validate every guarantee of `problem.spec` against `problem.model`.

    `kept` maps a guarantee id to its kept certified bound (or to several, e.g. per method; the
    tightest is used). `n` is the Monte Carlo sample size; `T` overrides the horizon; `budget_s`
    caps wall-clock time for the whole call (each method stops with its best value so far and
    the Evidence is marked incomplete). `backend` is "rumoca", "sympy", or "auto" (rumoca when
    its binding and the plant source are available).

    Files (MA-HS-CSV, each with a JSON sidecar): counterexamples go to `out_dir`, and the first
    `samples` Monte Carlo runs to `runs_dir/sample_<k>.csv` (for the report). Defaults: the
    spec's certificate directory `<checkout>/certs/Certs/<spec model>/` (`counterexamples/` and
    `runs/`) when the spec source lies in a DynaCert 2 checkout; else a temporary directory for
    counterexamples and no sample runs."""
    t_start = time.time()
    deadline = None if budget_s is None else t_start + float(budget_s)
    unknown = set(methods) - set(METHODS)
    if unknown:
        raise ValueError(f"unknown methods {sorted(unknown)} (choose from {METHODS})")
    spec = getattr(problem, "spec", None)
    if spec is None or getattr(problem, "model", None) is None:
        raise ValueError("validators need a problem with a Python model and a spec "
                         "(dynacert.frontend.load); got " + type(problem).__name__)
    Tsim, hnote = horizon(spec, T)
    sm = ScalarModel(problem.model)
    gs = list(spec.guarantees)
    kinds = {g.id: kind_of(g) for g in gs}
    kept = dict(kept or {})
    bounds = {g.id: tightest(kinds[g.id], kept.get(g.id)) for g in gs}
    notes_all: list[str] = []
    per: dict = {g.id: {} for g in gs}            # gid -> method -> dict
    best: dict = {g.id: [] for g in gs}           # gid -> [(score, method, scenario, space, be)]
    probability: dict = {}
    complete = {g.id: True for g in gs}
    used_backend = ""
    sample_runs: list = []                        # (scenario, space, backend) for runs/

    if "montecarlo" in methods and n > 0:
        space = ScenarioSpace(sm, spec, Tsim, Distribution(segments=segments or 40))
        be = make_backend(problem, space, backend)
        used_backend = be.name
        varies = bool(space.params or space.box or space.channels or space.refs)
        nn = n if varies else 1
        if not varies:
            notes_all.append("nothing in the spec varies: one deterministic run")
        mc_deadline = deadline
        if deadline is not None and "falsify" in methods:
            mc_deadline = t_start + 0.35 * float(budget_s)
        res = mc.run(space, be, kinds, nn, seed, mc_deadline)
        any_r = next(iter(res.values()), None)
        if any_r is not None:
            sample_runs = [(any_r.scenarios[i], space, be) for i in any_r.ok[:samples]]
        for gid, r in res.items():
            sc, scn = r.best
            b = bounds[gid][0]
            bsc = None if b is None else (-float(b) if kinds[gid] == "lower" else float(b))
            probability[gid] = r.statement(beta, bsc) if varies else None
            per[gid]["montecarlo"] = {"worst": _value(kinds[gid], sc), "runs": r.runs,
                                      "seconds": r.seconds, "complete": r.complete,
                                      "errors": r.errors[:5], "backend": be.name}
            complete[gid] &= r.complete or not varies
            if sc is not None:
                best[gid].append((sc, "montecarlo", scn, space, be))
            if r.errors and not r.ok:
                notes_all.append(f"montecarlo: every simulation failed; first: {r.errors[0][1]}")
        if getattr(be, "fallbacks", None):
            notes_all.append(f"montecarlo: rumoca's default solver failed on "
                             f"{len(be.fallbacks)} runs (first: {be.fallbacks[0][1]}); re-solved "
                             "with rk-like" + (", used for the rest" if be.solver == "rk-like"
                                               else ""))

    if "falsify" in methods:
        fspace = ScenarioSpace(sm, spec, Tsim, Distribution(segments=segments or 60))
        fbe = make_backend(problem, fspace, backend)
        used_backend = used_backend or fbe.name
        fwd = None
        try:
            fwd = fbe if isinstance(fbe, SympyBackend) else SympyBackend(problem, fspace)
        except Exception as e:  # noqa: BLE001 - gradient methods need the explicit ODE
            notes_all.append(f"falsify: no explicit ODE from the sympy export ({e}); "
                             "cross-entropy only")
        strategies = ("adjoint", "collocation", "ce") if fwd is not None else ("ce",)
        varies = bool(fspace.params or fspace.box or fspace.channels or fspace.refs)
        for k, g in enumerate(gs):
            if not varies:
                break
            gdl = None
            if deadline is not None:
                gdl = time.time() + max(0.0, deadline - time.time()) / (len(gs) - k)
            starts = []
            f = fz.search(problem, fspace, fbe, fwd, g.id, kinds[g.id], deadline=gdl,
                          strategies=strategies, seed=seed, starts=starts, verbose=verbose)
            per[g.id]["falsify"] = {"worst": _value(kinds[g.id], f.value), "runs": f.runs,
                                    "seconds": f.seconds, "complete": f.complete,
                                    "by": f.method, "candidates": f.candidates,
                                    "notes": f.notes, "backend": fbe.name}
            complete[g.id] &= f.complete
            if f.value is not None:
                best[g.id].append((f.value, f"falsify/{f.method}", f.scenario, fspace, fbe))
        if getattr(fbe, "fallbacks", None):
            notes_all.append(f"falsify: rumoca's default solver failed on {len(fbe.fallbacks)} "
                             f"runs (first: {fbe.fallbacks[0][1]}); re-solved with rk-like")

    cdir = cert_dir(spec)
    out_path = Path(out_dir) if out_dir is not None else (
        cdir / "counterexamples" if cdir else None)
    rdir = Path(runs_dir) if runs_dir is not None else (cdir / "runs" if cdir else None)
    ycols = {g.id: f"{g.name}.u" for g in gs}
    if rdir is not None and samples and sample_runs:
        rdir.mkdir(parents=True, exist_ok=True)
        for old in rdir.glob("sample_*.*"):
            old.unlink()
        for k, (scn, spc, be) in enumerate(sample_runs[:samples]):
            try:
                mahscsv.write_run(rdir / f"sample_{k + 1}.csv", be.run(scn), spc, scn, ycols,
                                  {"spec": spec.model, "kind": "Monte Carlo sample",
                                   "T": Tsim, "backend": be.name})
            except Exception as e:  # noqa: BLE001
                notes_all.append(f"sample run {k + 1} not written: {e}")
                break
    # (additive, for `dynacert plot`) the worst run per guarantee, and the falsifier's best
    # scenario, whether or not they violate anything; inputs (disturbances) included
    for d, pick in ((worst_dir, lambda cs: cs), (falsify_dir,
                    lambda cs: [c for c in cs if c[1].startswith("falsify")])):
        if d is None:
            continue
        d = Path(d)
        d.mkdir(parents=True, exist_ok=True)
        for g in gs:
            cs = pick(best[g.id])
            if not cs:
                continue
            sc, how, scn, spc, be = max(cs, key=lambda c: c[0])
            b = bounds[g.id][0]
            try:
                mahscsv.write_run(d / f"{_slug(g.id)}.csv", be.run(scn), spc, scn, ycols,
                                  {"spec": spec.model, "guarantee": g.id, "kind": kinds[g.id],
                                   "target": g.target, "y": ycols[g.id],
                                   "limit": str(g.limit),
                                   "kept_bound": None if b is None else str(b),
                                   "worst": _value(kinds[g.id], sc), "T": Tsim,
                                   "method": how, "backend": be.name})
            except Exception as e:  # noqa: BLE001
                notes_all.append(f"{g.id}: worst-run export failed: {e}")
    evidence = {}
    for g in gs:
        gid, kind = g.id, kinds[g.id]
        b, bsrc = bounds[gid]
        cands = best[gid]
        sc, how, scn, spc, be = max(cands, key=lambda c: c[0]) if cands else \
            (None, "none", None, None, None)
        worst = _value(kind, sc)
        m = margin(g, None if b is None else float(b), worst)
        exceeds = False
        if b is not None and worst is not None:
            tol = 1e-6 * max(1.0, abs(float(b)))
            exceeds = worst < float(b) - tol if kind == "lower" else worst > float(b) + tol
        cex = None
        violated = m.hi is not None and m.hi < 0
        if scn is not None and (violated or exceeds):
            if out_path is None:
                out_path = Path(tempfile.mkdtemp(prefix="dynacert-counterexamples-"))
            out_path.mkdir(parents=True, exist_ok=True)
            try:
                r = be.run(scn)
                cex = mahscsv.write_run(
                    out_path / f"{_slug(gid)}.csv", r, spc, scn, ycols,
                    {"spec": spec.model, "source": spec.source, "guarantee": gid,
                     "kind": kind, "target": g.target, "limit": str(g.limit),
                     "kept_bound": None if b is None else str(b), "worst": worst,
                     "T": Tsim, "method": how, "backend": be.name,
                     "reason": "violates the guarantee" if violated
                     else "exceeds the kept certified bound"})
            except Exception as e:  # noqa: BLE001
                notes_all.append(f"{gid}: counterexample export failed: {e}")
        notes = list(notes_all)
        if not complete[gid]:
            notes.append("partial result: the wall-clock budget stopped at least one method")
        if exceeds:
            notes.append("a run exceeds the kept certified bound: the simulator disagrees with "
                         "the theorem (transcription, spec reading, or simulator); replay the "
                         "counterexample")
        for meth, d in per[gid].items():
            notes += [f"{meth}: {x}" for x in d.get("notes", [])]
        evidence[gid] = Evidence(
            gid, kind, g.target, worst, sum(d["runs"] for d in per[gid].values()), how,
            time.time() - t_start, cex, m, b, bsrc, Tsim, hnote, complete[gid], exceeds,
            probability.get(gid), per[gid], notes, used_backend)
    return evidence


def replay(problem, csv_path: str | Path, T: float | None = None):
    """Re-simulate a counterexample file with the sympy backend: inputs from its columns,
    parameters and start values from its sidecar. Returns the `sim.Run`."""
    import json

    from .space import Scenario

    csv_path = Path(csv_path)
    side = json.loads(csv_path.with_suffix(".json").read_text())
    cols = mahscsv.read(csv_path)
    Tsim = float(T if T is not None else side["T"])
    sm = ScalarModel(problem.model)
    space = ScenarioSpace(sm, problem.spec, Tsim)
    be = SympyBackend(problem, space)
    sig, ev = mahscsv.signals(cols, side["inputs"])
    scn = Scenario(dict(side["parameters"]), dict(side["start"]))
    return be.run(scn, signals=sig, events=ev)
