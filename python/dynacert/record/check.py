"""The `check` engine: run the portfolio, emit and build what can be built.

Portfolio policy (open decision 11): `all` (the recommendation, default) runs every applicable
method, cheapest first, and the record keeps the tightest built bound per guarantee; `first`
stops once the built results prove every guarantee.

Building is a hook: `builder(lean_text, method_name, spec) -> BuildResult`. Until the claim
generator and the Lean build step exist, no builder is passed, every method that produced a
candidate ends in status "not built", and no verdict can be "proved".
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Callable

from .. import verdict as _verdict


@dataclass
class BuildResult:
    ok: bool
    theorem: str | None = None
    file: str | None = None
    kernel_seconds: float | None = None
    axioms: list[str] = field(default_factory=list)
    error: str = ""


Builder = Callable[[str, str, object], BuildResult]


@dataclass
class MethodRun:
    name: str
    cost: int | None
    stub: bool
    applies: bool | None
    status: str                         # see schema.json $defs/method/status
    reason: str = ""
    candidate: object = None            # contract.Candidate
    search_seconds: float | None = None
    kernel_seconds: float | None = None
    theorem: str | None = None
    file: str | None = None
    notes: list[str] = field(default_factory=list)


def _proves_all(spec, runs) -> bool:
    for g in spec.guarantees:
        ok = False
        for r in runs:
            if r.status == "built" and r.candidate and g.id in r.candidate.bounds:
                if _verdict.margin(g, r.candidate.bounds[g.id], None).verdict \
                        is _verdict.Verdict.PROVED:
                    ok = True
        if not ok:
            return False
    return True


def run(model, spec, methods, *, policy: str = "all", builder: Builder | None = None,
        say=lambda *a: None) -> list[MethodRun]:
    if policy not in ("all", "first"):
        raise ValueError(f"unknown portfolio policy {policy!r} (all, first)")
    runs: list[MethodRun] = []
    done = False
    for m in methods:
        stub = bool(getattr(m, "stub", False))
        r = MethodRun(m.name, getattr(m, "cost", None), stub, None, "skipped")
        runs.append(r)
        if done:
            r.reason = "policy 'first': every guarantee already proved"
            continue
        try:
            a = m.applies(model, spec)
        except Exception as e:  # noqa: BLE001  (one method's bug never stops the portfolio)
            r.status, r.reason = "error", f"applies raised {type(e).__name__}: {e}"
            say(f"{m.name}: {r.reason}")
            continue
        r.applies = bool(a)
        if not a:
            r.status, r.reason = "refused", getattr(a, "reason", "") or "does not apply"
            say(f"{m.name}: refused: {r.reason}")
            continue
        t0 = time.perf_counter()
        try:
            cand = m.search(model, spec)
        except Exception as e:  # noqa: BLE001
            r.search_seconds = time.perf_counter() - t0
            r.status, r.reason = "error", f"search raised {type(e).__name__}: {e}"
            say(f"{m.name}: {r.reason}")
            continue
        r.search_seconds = (cand.search_seconds if cand is not None and cand.search_seconds
                            else time.perf_counter() - t0)
        if cand is None:
            r.status, r.reason = "no candidate", "search found no certificate data"
            say(f"{m.name}: no candidate")
            continue
        cand.bounds = {k: Fraction(v) for k, v in cand.bounds.items()}
        r.candidate, r.notes = cand, list(cand.notes)
        try:
            text = m.emit(cand, model, spec)
        except NotImplementedError as e:
            r.status = "not built"
            r.reason = f"emit not available: {e}" if str(e) else "emit not available yet"
            say(f"{m.name}: candidate found, not built ({r.reason})")
            continue
        except Exception as e:  # noqa: BLE001
            r.status, r.reason = "error", f"emit raised {type(e).__name__}: {e}"
            continue
        if builder is None:
            r.status, r.reason = "not built", "no Lean build step available yet"
            say(f"{m.name}: candidate found, not built ({r.reason})")
            continue
        b = builder(text, m.name, spec)
        r.kernel_seconds, r.theorem, r.file = b.kernel_seconds, b.theorem, b.file
        if b.ok:
            r.status = "built"
            say(f"{m.name}: built {b.theorem}")
        else:
            r.status, r.reason = "build failed", b.error or "Lean build failed"
            say(f"{m.name}: build failed: {r.reason}")
        if policy == "first" and _proves_all(spec, runs):
            done = True
    return runs
