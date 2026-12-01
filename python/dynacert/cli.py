"""Command line. Details: docs/cli.md.

    dynacert prove    [PLANT.mo] SPEC.mo -o OUT   prove every guarantee: claim (Spec.lean),
                                                  method portfolio, emit (Cert.lean), lake
                                                  build, record and report
    dynacert validate [PLANT.mo] SPEC.mo -o OUT   Monte Carlo and falsification inside the
                                                  assumption sets; worst runs into the record
    dynacert report   [PLANT.mo] SPEC.mo -o OUT   the report (OUT/report.pdf) from the record
    dynacert maximize [PLANT.mo] SPEC.mo --scale BLOCK[,BLOCK] -o OUT
                                                  the largest common factor on those
                                                  assumption blocks' bounds that still proves
    dynacert plot OUT [--what runs|worst|both] [-o FILE.png]
                                                  figures from OUT only: Monte Carlo runs,
                                                  the falsifier's worst-case disturbance
    dynacert check ...                            alias of prove

OUT is a standalone Lean project: `cd OUT && lake build` re-checks Spec.lean, Model.lean and
Cert.lean without this Python package. Without PLANT.mo the plant class is resolved from the
spec's directory and MODELICAPATH.

Exit codes: 0 ok, 1 failed, 2 not applicable / nothing to work on, 64 usage.
  prove     0 every guarantee proved in the --check mode ('proved' for kernel, 'proved
            (native)' for native, 'certified (not kernel-checked)' for none); 1 any not
            (undecided, violated, not built), a method errored, or the claim could not be
            stated; 2 no method applies
  validate  0 no guarantee violated; 1 a guarantee violated or a built bound exceeded;
            2 no validators or no guarantees
  report    0 PDF written; 1 rendering failed; 2 no record, or it is stale (--allow-stale)
  maximize  0 the best level proved; 1 it did not, or no level screened; 2 bad blocks
"""

from __future__ import annotations

import argparse
import importlib
import json
import os
import re
import shutil
import subprocess
import sys
import textwrap
import time
from . import verdict as _verdict
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

EXIT_OK, EXIT_FAILED, EXIT_INFEASIBLE, EXIT_USAGE = 0, 1, 2, 64

VERBS = ("prove", "check", "validate", "report", "plot", "maximize")
HEAVY = ("prove", "check", "validate", "maximize")
NO_EMITTER = "undecided: no emitter (dynacert.emit is not available yet)"


class Unavailable(Exception):
    """A package this verb needs is not in the tree yet (another work package)."""


def _missing(e: ImportError, *names) -> bool:
    return isinstance(e, ModuleNotFoundError) and e.name in names


# ---- inputs ----------------------------------------------------------------------------------

@dataclass
class Inputs:
    spec: Path
    plant: Path | None
    model: str | None
    out: Path
    root: Path
    search: list = field(default_factory=list)      # extra Modelica search dirs


def inputs(a) -> Inputs:
    from .record import hashing, versions
    files = [Path(f) for f in a.files]
    for f in files:
        if not f.is_file():
            raise FileNotFoundError(f"{f}: no such file")
    spec = files[-1].resolve()
    plant = files[0].resolve() if len(files) == 2 else None
    model = a.model or hashing.last_model(spec)
    if not model:
        raise ValueError(f"{spec}: no model found (use --model)")
    root = Path(a.root).resolve() if a.root else versions.repo_root(spec.parent, spec.parent)
    out = Path(a.out).resolve() if a.out else (Path.cwd() / "out" / model)
    search = [str(Path(p).resolve()) for p in a.path]
    if plant is not None and str(plant.parent) not in search:
        search.append(str(plant.parent))
    return Inputs(spec, plant, model, out, root, search)


def _roots(inp: Inputs) -> list[str]:
    return [p for p in inp.search if Path(p).is_dir() and Path(p) != inp.spec.parent]


def load_claim(inp: Inputs):
    from . import claim
    return claim.build(inp.spec, inp.plant, model=inp.model, roots=_roots(inp))


def load_frontend(inp: Inputs, keep: Path | None):
    """The untrusted Python model the methods and validators use (`dynacert.frontend`)."""
    from . import frontend
    roots = ([str(inp.plant)] if inp.plant else []) + _roots(inp)
    return frontend.load(str(inp.spec), model=inp.model, roots=roots, keep=keep)


def reader_name() -> str:
    from .claim import provenance
    return f"dynacert.claim ({provenance.RECOGNIZER})"


# ---- methods and emitters --------------------------------------------------------------------

def emitter():
    """`dynacert.emit.emit(candidate, claim, model=...) -> Cert.lean text`, or None."""
    try:
        mod = importlib.import_module("dynacert.emit")
    except ImportError as e:
        if _missing(e, "dynacert.emit"):
            return None
        raise
    return getattr(mod, "emit", None)


class Emitting:
    """A registered method whose `emit` goes through `dynacert.emit` and the claim."""

    def __init__(self, m, claim, emit_fn, check: str = "kernel"):
        self.m, self.claim, self.emit_fn, self.check = m, claim, emit_fn, check
        self.name, self.cost = m.name, getattr(m, "cost", None)
        self.stub = bool(getattr(m, "stub", False))

    def applies(self, model, spec):
        return self.m.applies(model, spec)

    def search(self, model, spec):
        return self.m.search(model, spec)

    def emit(self, cand, model, spec):
        if self.stub:
            return self.m.emit(cand, model, spec)
        if self.emit_fn is None:
            raise NotImplementedError(NO_EMITTER)
        kw = {"check": "native"} if self.check == "native" else {}
        ewb = getattr(importlib.import_module(self.emit_fn.__module__), "emit_with_bounds",
                      None) if getattr(self.emit_fn, "__module__", "") == "dynacert.emit" else None
        if ewb is None:
            return self.emit_fn(cand, self.claim, model=model, spec=spec, **kw)
        text, bounds = ewb(cand, self.claim, model=model, spec=spec, **kw)
        # the record must carry the bounds the theorem states (the emitter recomputes them
        # exactly and may round them up from the search's), never the search's own
        for gid, b in bounds.items():
            if gid in cand.bounds and b != cand.bounds[gid]:
                cand.notes.append(f"{gid}: search bound {cand.bounds[gid]} -> certified {b}")
            cand.bounds[gid] = b
        return text


def portfolio(stubs: bool, only: list[str] | None, say) -> list:
    if stubs:
        from .record import stubs as _stubs
        ms = _stubs.methods()
    else:
        from .methods import contract
        try:
            importlib.import_module("dynacert.methods")
        except ImportError as e:   # a half-ported method must not hide the registered ones
            say(f"dynacert.methods: import failed ({e})")
        ms = contract.portfolio()
    if only:
        known = {m.name for m in ms}
        bad = [n for n in only if n not in known]
        if bad:
            raise ValueError(f"unknown method(s) {', '.join(bad)}; known: "
                             f"{', '.join(sorted(known)) or 'none'}")
        ms = [m for m in ms if m.name in only]
    return ms


def validators(stubs: bool):
    if stubs:
        from .record import stubs as _stubs
        return _stubs.validate, "stub"
    try:
        v = importlib.import_module("dynacert.validate")
    except ImportError as e:
        if _missing(e, "dynacert.validate"):
            raise Unavailable("validators are not available yet (dynacert.validate)") from None
        raise
    if not hasattr(v, "run"):
        raise Unavailable("dynacert.validate has no run() yet")
    return v.run, "dynacert.validate"


# ---- the output project ----------------------------------------------------------------------

def library(a):
    from .claim import project
    if a.lean_git:
        return project.Library(path=None, git=a.lean_git, rev=a.lean_rev)
    return project.Library(path=Path(a.lean).resolve() if a.lean else project.LEAN)


def write_spec(out: Path, claim) -> Path:
    from .claim import render
    p = out / "Spec.lean"
    p.write_text(render.spec_lean(claim))
    return p


def write_model(out: Path, claim, inp: Inputs, lib, say) -> str:
    """Model.lean (rumoca's shallow lean-dae model of the plant) and Model/Sem.lean (the deep
    `<Plant>.Sem.model` with `agrees`), from the dynacert-sem export the claim was built on;
    the raw files go to backend/rumoca/sem/. Returns a note ('' when written)."""
    from .claim import project
    s = claim.sem
    raw = out / "backend" / "rumoca" / "sem"
    shutil.rmtree(raw, ignore_errors=True)
    for path, text in s.files.items():
        f = raw / path
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(text)
    plant = claim.plant_class
    shallow = s.files.get(f"{plant.replace('.', '/')}.lean")
    deep = s.files.get(s.sem_path)
    lib_dir = Path(lib.path or project.LEAN)
    for path, text in s.files.items():             # rumoca's shared modules must be the library's
        if path.startswith("Rumoca/"):
            mine = lib_dir / path
            if not mine.is_file() or mine.read_text() != text:
                raise ValueError(f"rumoca's {path} differs from (or is missing in) the dynacert "
                                 f"Lean library ({mine}); OUT could not build Model.lean")
    (out / "Model").mkdir(exist_ok=True)
    (out / "Model.lean").write_text(shallow)
    deep = re.sub(rf"^import {re.escape(plant)}$", "import Model", deep, flags=re.M)
    (out / "Model" / "Sem.lean").write_text(deep)
    return ""


README_LINES = {
    "flat/{spec}.flat.mo": "rumoca's flat Modelica of the spec model (plant and blocks), the "
                           "claim generator's input",
    "flat/{spec}.dae.json": "rumoca's DAE of the spec model as data (variables, declaration "
                            "spans, source map)",
    "provenance.json": "rumoca's class provenance of every component of the spec model "
                       "(Model.provenance()), and the DynaCert blocks recognized from it",
    "sem/{plantpath}/Sem.lean": "rumoca dynacert-sem export of the plant: Dynacert.Sem.ODE "
                                "with `agrees` (copied to OUT/Model/Sem.lean, import renamed)",
    "sem/{plantpath}.lean": "rumoca lean-dae export of the plant, the shallow Equations "
                            "(copied to OUT/Model.lean)",
    "sem/Rumoca/Prelude.lean": "rumoca's Lean prelude (must equal the library's "
                               "lean/Rumoca/Prelude.lean)",
    "sympy/{spec}_problem.mo": "the problem model: the plant with each block replaced by its "
                               "meaning (untrusted, for methods and validators)",
    "sympy/py/{spec}_problem.py": "rumoca sympy-dae export of the problem model (the Python "
                                  "model the methods and validators use)",
}


def write_rumoca_backend(out: Path, claim) -> None:
    """OUT/backend/rumoca: every intermediate rumoca file for this plant and spec, and a
    README.txt with one line per file."""
    from .claim import provenance
    d = out / "backend" / "rumoca"
    (d / "flat").mkdir(parents=True, exist_ok=True)
    c = claim.compiled
    spec = claim.model.rsplit(".", 1)[-1]
    (d / "flat" / f"{spec}.flat.mo").write_text(c.flat_text)
    (d / "flat" / f"{spec}.dae.json").write_text(json.dumps(c.dae, indent=1, default=str))
    insts = provenance.recognize(c)
    (d / "provenance.json").write_text(json.dumps({
        "recognizer": provenance.RECOGNIZER, "library_version": provenance.library_version(c),
        "plant": claim.spec.plant, "plant_class": claim.plant_class,
        "blocks": [{"instance": i.name, "class": i.cls, "kind": i.kind,
                    "interface": i.marker} for i in insts],
        "components": c.provenance}, indent=1, default=str) + "\n")
    names = {"spec": spec, "plantpath": claim.plant_class.replace(".", "/")}
    lines = [f"{k.format(**names)}  {v}" for k, v in README_LINES.items()
             if (d / k.format(**names)).exists()]
    (d / "README.txt").write_text(
        "Intermediate files from rumoca for this plant and spec (untrusted; the claim is "
        "OUT/Spec.lean):\n\n" + "\n".join(lines) + "\n")


def _plant_source(claim) -> Path | None:
    c = claim.compiled
    for v in c.dae["storage"]["variables"]:
        if v["name"].startswith(claim.spec.plant + "."):
            span = (v.get("declaration") or {}).get("span")
            for f in c.dae["source_map"]["files"]:
                if span and f[0] == span["source"]:
                    return Path(f[1])
    return None


def _lake_timed(args: list[str], cwd: Path, memory: str, timeout, say) -> tuple:
    """A capped `lake …` whose time excludes waiting for the machine-wide Lean lock: the lock is
    taken here (the same lock file as scripts/lean-capped.sh), then lake runs capped without
    taking it again. Returns (project.Run, seconds waited for the lock)."""
    import fcntl
    import time as _t
    from .claim import project
    project.LOCK.parent.mkdir(parents=True, exist_ok=True)
    with open(project.LOCK, "a") as fh:
        t0 = _t.perf_counter()
        try:
            fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            say("waiting for the Lean lock (another Lean build is running)")
            fcntl.flock(fh, fcntl.LOCK_EX)
        wait = _t.perf_counter() - t0
        env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "3"))
        t1 = _t.perf_counter()
        unit = project.scope_unit()
        try:
            r = subprocess.run(project.capped(["lake", *args], memory, lock=False, unit=unit),
                               cwd=cwd, env=env, capture_output=True, text=True,
                               timeout=timeout)
            text, code = (r.stdout or "") + (r.stderr or ""), r.returncode
        except subprocess.TimeoutExpired as e:
            text, code = f"timeout after {timeout}s\n{e.stdout or ''}", -1
        secs = _t.perf_counter() - t1
    oom = code not in (0, -1) and project.cap_killed(unit, code, text)
    if code not in (0, -1) and not oom and "error" not in text.lower():
        text += (f"\n(lake exited with status {code} and no error message; the memory cap "
                 "did not report an OOM kill)")
    return project.Run(code == 0, code, text, secs, oom), wait


def _lake_build_seq(out: Path, memory: str, timeout, say) -> tuple:
    """`lake build` one lean_lib at a time (Spec, Model, CertCommon, CertM0, …, Cert): a
    certificate split into modules must never build them in parallel under one memory cap.
    Each target takes the Lean lock separately (other agents may interleave)."""
    from .claim import project
    runs, wait = [], 0.0
    for t in project.libs(out) or [None]:
        rt, wt = _lake_timed(["build"] + ([t] if t else []), out, memory, timeout, say)
        runs.append((t, rt))
        wait += wt
        if not rt.ok:
            break
    r = project.Run(all(x.ok for _, x in runs), runs[-1][1].code,
                    "\n".join(f"== lake build {t or ''} ({x.seconds:.0f} s)\n{x.out}"
                              for t, x in runs),
                    sum(x.seconds for _, x in runs), runs[-1][1].killed_for_memory)
    return r, wait


AUDIT = Path(__file__).resolve().parents[2] / "scripts" / "audit_cert.py"


def _audit(out: Path, check: str) -> tuple[bool, str]:
    """scripts/audit_cert.py --strict (plus --allow-native for --check native) on OUT's
    Spec.lean and certificate modules. Returns (passed, last line)."""
    from .claim import project
    if not AUDIT.is_file():
        return True, "audit_cert.py not found; not run"
    files = [out / "Spec.lean"] + [out / f"{m}.lean" for m in project.libs(out)
                                   if m.startswith("Cert")]
    args = ["--strict"] + (["--allow-native"] if check == "native" else [])
    r = subprocess.run([sys.executable, str(AUDIT), *args, *map(str, files)],
                       capture_output=True, text=True)
    last = (r.stdout.strip().splitlines() or [""])[-1]
    return r.returncode == 0, f"audit_cert.py {' '.join(args)}: {last}" + (
        "" if r.returncode == 0 else "\n" + r.stdout[-2000:])


def native_axioms(out: Path, memory: str) -> list[str]:
    """The axioms `native_decide` adds, read from `#print axioms` of a probe theorem in OUT
    (cached in OUT/backend/native_axioms.txt), minus the trust policy's own."""
    from .claim import project
    cache = out / "backend" / "native_axioms.txt"
    if cache.is_file():
        return cache.read_text().split()
    probe = out / "backend" / "NativeProbe.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("theorem native_probe : (2 : Nat) + 2 = 4 := by native_decide\n"
                     "#print axioms native_probe\n")
    r = project.lake(["env", "lean", str(probe.relative_to(out))], out, memory)
    m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", r.out, re.S)
    extra = sorted(x.strip() for x in m.group(1).split(",")
                   if x.strip() and x.strip() not in project.AXIOMS_OK) if m else []
    cache.write_text(" ".join(extra) + "\n")
    return extra


def native_patterns(probe_axioms: list[str]) -> list[str]:
    """Regexes for the axioms native_decide adds, from the probe's: Lean names them after the
    declaration and number them (`native_probe._native.native_decide.ax_1`), so the probe's
    names generalize to `<decl>._native.native_decide.ax_<n…>`; global ones (like
    `Lean.ofReduceBool`) are kept literally."""
    pats = []
    for x in probe_axioms:
        if x.startswith("native_probe."):
            rest = re.sub(r"\d+(_\d+)*$", "", x[len("native_probe."):])
            pats.append(r".+\." + re.escape(rest) + r"\d+(_\d+)*")
        else:
            pats.append(re.escape(x))
    return pats


def make_builder(out: Path, lib, memory: str, say, timeout, check: str = "kernel"):
    """`check` kernel/native: lake build (one module at a time), audit, `#print axioms`;
    native accepts the axioms native_decide adds (probe). none: no Lean build; the emitter's
    exact Python re-check (it refuses to emit a fact that fails) and the audit only."""
    from .claim import project
    from .record import check as chk
    certs = out / "backend" / "certs"

    def builder(text: str, method: str, spec) -> "chk.BuildResult":
        saved = project.save_cert(certs, method, text)
        if "theorem certified" not in text:
            return chk.BuildResult(False, error="Cert.lean must end in `theorem certified : "
                                   "problem.Claim`")
        project.write_cert(out, text)
        project.write_project(out, lib)
        ok_a, alog = _audit(out, check)
        (certs / f"{method}.audit.log").write_text(alog + "\n")
        if not ok_a:
            return chk.BuildResult(False, error=f"certificate audit failed: {alog}")
        if check == "none":
            say(f"{method}: --check none: not built; every fact was re-checked exactly in "
                "Python by the emitter")
            return chk.BuildResult(True, theorem="certified", file=str(saved))
        say(f"{method}: Lean build of Cert.lean (capped at {memory}, check {check})")
        r, wait = _lake_build_seq(out, memory, timeout, say)
        say(f"{method}: Lean build {'ok' if r.ok else 'failed'} in {r.seconds:.0f} s" +
            (f" (after {wait:.0f} s waiting for the Lean lock)" if wait >= 1 else ""))
        (certs / f"{method}.build.log").write_text(r.out)
        if r.killed_for_memory:
            return chk.BuildResult(False, error=f"Lean build killed at the {memory} memory "
                                   "cap (not retried)", kernel_seconds=r.seconds)
        if not r.ok:
            tail = "\n".join(r.out.strip().splitlines()[-5:])
            return chk.BuildResult(False, error=f"Lean build failed: {tail}",
                                   kernel_seconds=r.seconds)
        ax, raw = project.axioms(out, "certified", memory)
        (certs / f"{method}.axioms.log").write_text(raw)
        if not ax and "depends on axioms" not in raw and "does not depend" not in raw:
            return chk.BuildResult(False, error="built, but `#print axioms certified` "
                                   "gave no answer; not counted", kernel_seconds=r.seconds)
        allowed = [re.escape(x) for x in project.AXIOMS_OK]
        if check == "native":
            allowed += native_patterns(native_axioms(out, memory))
        bad = [x for x in ax if not any(re.fullmatch(p_, x) for p_ in allowed)]
        if bad:
            what = ("built, but depends on sorryAx (a sorry in the library or the "
                    "certificate); not counted as proved" if "sorryAx" in bad else
                    "built, but uses axioms outside the trust policy; not counted as proved")
            return chk.BuildResult(False, error=f"{what}: {', '.join(bad)}",
                                   kernel_seconds=r.seconds, axioms=ax)
        return chk.BuildResult(True, theorem="certified", file=str(saved),
                               kernel_seconds=r.seconds, axioms=ax)
    return builder


def finish_project(out: Path, lib, rec: dict | None, memory: str, say, build: bool,
                   timeout, why_not: str = "--no-build") -> tuple[bool, str]:
    """OUT/Cert.lean = the kept built certificate (or none); write the lake files; build."""
    from .claim import project
    cert = out / "Cert.lean"
    keep = None
    if rec is not None and rec["theorem"].get("built"):
        name = next((m["name"] for m in rec["methods"] if m["status"] == "built"), None)
        keep = name if name and project.restore_cert(out, out / "backend" / "certs", name) \
            else None
    if keep is None:
        for g in [cert, *out.glob("Cert?*.lean")]:
            if g.exists():
                g.unlink()
    project.write_project(out, lib)
    if not build:
        return True, f"not built ({why_not})"
    say(f"lake build of {out} (capped at {memory})")
    r, wait = _lake_build_seq(out, memory, timeout, say)
    (out / "backend" / "lake-build.log").write_text(r.out)
    if r.killed_for_memory:
        return False, f"lake build killed at the {memory} memory cap (not retried)"
    if not r.ok:
        return False, "lake build failed: " + "\n".join(r.out.strip().splitlines()[-8:])
    return True, f"lake build ok ({', '.join(project.libs(out))}, {r.seconds:.0f} s)"


# ---- output ----------------------------------------------------------------------------------

def _emit(a, payload: dict, lines: list[str]) -> None:
    if a.json:
        print(json.dumps(payload, indent=1, default=str))
    else:
        for ln in lines:
            print(ln)


def _verdict_lines(rec: dict) -> list[str]:
    from .report import text as T
    out = []
    for g in rec["guarantees"]:
        k = g["kept"]
        if not k:
            m = next((m for m in rec["methods"] if m["status"] == "not built"
                      and m.get("reason", "").startswith("emit not available")), None)
            kept = "no candidate"
        else:
            kept = (f"kept {T.num(k['bound'])} from {k['method']}" +
                    ("" if k["built"] else " (not built)") + (" [stub]" if k["stub"] else ""))
        ev = g["evidence"]
        worst = "" if not ev or ev["worst"] is None else f", worst run {ev['worst']:.4g}" + (
            " [stub]" if ev.get("stub") else "")
        m = g["margin"]
        out.append(f"{g['id']}: {g['verdict']}  margin [{T.fnum(m['lo'])}, {T.fnum(m['hi'])}]"
                   f"  ({kept}{worst})")
    return out


def _method_lines(runs) -> list[str]:
    out = []
    for r in runs:
        why = f": {r.reason}" if r.reason else ""
        if r.candidate is not None:
            b = ", ".join(f"{k} {float(v):.4g}" for k, v in r.candidate.bounds.items())
            why += f" [{b}]"
        out.append(f"  {r.name}: {r.status}{why}")
    return out


# ---- verbs -----------------------------------------------------------------------------------

def cmd_prove(a, say, inp: Inputs | None = None, extra_lines=()) -> int:
    from . import record
    from .claim import project
    from .record import check
    from .spec.read import SpecError
    inp = inp or inputs(a)
    out = inp.out
    out.mkdir(parents=True, exist_ok=True)
    (out / "backend").mkdir(exist_ok=True)
    lib = library(a)
    project.check_library(lib)
    timeout = a.timeout or None
    mode = getattr(a, "check", "kernel") or "kernel"

    # 1. the claim: depends on plant + spec only
    try:
        cl = load_claim(inp)
    except SpecError as e:
        print(f"dynacert: cannot state the claim: {e}", file=sys.stderr)
        return EXIT_FAILED
    spec_lean = write_spec(out, cl)
    P = cl.problem
    say(f"{cl.model}: claim about {cl.plant_class} ({P.n} states, {P.m} inputs, {P.k} "
        f"parameters, {P.g} guarantees) -> {spec_lean}")
    note = write_model(out, cl, inp, lib, say)
    if note:
        say(note)

    # 2. search: the untrusted Python model
    try:
        prob = load_frontend(inp, keep=out / "backend" / "rumoca" / "sympy")
        model, spec = prob.model, prob.spec
    except SpecError as e:
        say(f"front end failed (methods cannot run): {e}")
        model, spec = None, cl.spec
    spec.source = str(inp.spec)
    methods = portfolio(a.stubs, a.methods.split(",") if a.methods else None, say)
    runs = []
    if not methods:
        say("no methods registered (dynacert.methods)")
    elif model is None and not a.stubs:
        say("no Python model: methods skipped")
    else:
        emit_fn = emitter()
        if emit_fn is None and not a.stubs:
            say(NO_EMITTER)
        wrapped = [Emitting(m, cl, emit_fn, mode) for m in methods]
        say(f"{len(wrapped)} method(s), policy {a.policy}")
        runs = check.run(model, spec, wrapped, policy=a.policy,
                         builder=make_builder(out, lib, a.memory, say, timeout, mode),
                         say=say)

    write_rumoca_backend(out, cl)

    # 3. record, project, report
    rec = record.new(spec, runs, root=inp.root, policy=a.policy, model=model,
                     reader=reader_name(), spec_lean=spec_lean, search_dirs=inp.search,
                     check=mode)
    if not runs:
        rec["theorem"]["note"] = ("no methods registered" if not methods else
                                  "the Python model could not be built; no method ran")
    elif all(r.status == "not built" and NO_EMITTER in (r.reason or "") for r in runs
             if r.candidate is not None):
        rec["theorem"]["note"] = NO_EMITTER
    ok, built_note = finish_project(out, lib, rec, a.memory, say,
                                    not a.no_build and mode != "none", timeout,
                                    "--check none" if mode == "none" else "--no-build")
    _provenance(rec, out, inp.root, mode)
    rpath = record.write(rec, record.path_for(out))
    report = _report(rec, out, say)
    lines = [*extra_lines, f"check: {CHECK_LINE[mode]}", *_verdict_lines(rec),
             f"out: {out}" + ("  (report.pdf, record.json, Cert.lean)" if (out / "Cert.lean")
                              .is_file() else "  (report.pdf, record.json)")]
    if not ok:
        lines.insert(0, f"build: {built_note}")
    _emit(a, {"verb": "prove", "out": str(out), "record": str(rpath), "record_data": rec,
              "build": built_note}, lines)
    if not ok:
        return EXIT_FAILED
    if runs and all(r.status in ("refused", "skipped") for r in runs):
        return EXIT_INFEASIBLE
    if not methods:
        return EXIT_INFEASIBLE
    want = _verdict.proved_label(mode)
    if rec["guarantees"] and all(g["verdict"] == want for g in rec["guarantees"]) and \
            not any(r.status == "error" for r in runs):
        return EXIT_OK
    return EXIT_FAILED


CHECK_LINE = {"kernel": "kernel (decide +kernel; verdict 'proved')",
              "native": "native (native_decide, trusts the compiler; verdict 'proved (native)')",
              "none": "none (no Lean build; exact Python re-check; verdict 'certified (not "
                      "kernel-checked)')"}


def _provenance(rec: dict, out: Path, root: Path, check: str = "kernel") -> None:
    """What prove checked, in the record: the axioms `#print axioms certified` printed for the
    kept certificate, the theorem's file (OUT/Cert.lean) and the rumoca build used."""
    import re as _re
    from .claim import rumoca_env
    from .record import hashing
    try:
        rec["versions"]["rumoca"] = rumoca_env.ensure()["version"]
    except Exception:  # noqa: BLE001
        pass
    th = rec["theorem"]
    if th.get("built") and (out / "Cert.lean").is_file():
        th["file"] = "Cert.lean"          # relative to OUT, where the record lives
        name = next((m["name"] for m in rec["methods"] if m["status"] == "built"), None)
        log = out / "backend" / "certs" / f"{name}.axioms.log"
        if log.is_file():
            m = _re.search(r"depends on axioms:\s*\[([^\]]*)\]", log.read_text(), _re.S)
            ax = [x.strip() for x in m.group(1).split(",")] if m else []
            rec["axioms"] = {"audited": True, "list": ax}
        if check == "native":
            from .claim import project as _p
            nat = out / "backend" / "native_axioms.txt"
            probe = nat.read_text().split() if nat.is_file() else []
            pats = native_patterns(probe)
            extra = [x for x in rec["axioms"]["list"] if x not in _p.AXIOMS_OK]
            used = [x for x in extra if any(_re.fullmatch(q, x) for q in pats)]
            rec["axioms"]["list"] = [x for x in rec["axioms"]["list"] if x in _p.AXIOMS_OK]
            rec["axioms"]["native"] = [
                f"{len(used)} axioms <decl>._native.native_decide.ax_<n> (one per "
                f"native_decide use; read from #print axioms of a probe: {', '.join(probe)})"]
    if th.get("built"):
        name = next((m["name"] for m in rec["methods"] if m["status"] == "built"), None)
        alog = out / "backend" / "certs" / f"{name}.audit.log"
        if alog.is_file():
            rec["axioms"]["audit"] = alog.read_text().strip().splitlines()[-1]


def _report(rec, out: Path, say) -> Path | None:
    from .report import render
    try:
        return render(rec, out, out / "report.pdf")
    except Exception as e:  # noqa: BLE001  (a report problem never hides the result)
        say(f"report not written: {e}")
        return None


def cmd_validate(a, say) -> int:
    from . import record
    from .spec.read import SpecError
    inp = inputs(a)
    out = inp.out
    try:
        prob = load_frontend(inp, keep=out / "backend" / "rumoca" / "sympy")
    except SpecError as e:
        print(f"dynacert: {e}", file=sys.stderr)
        return EXIT_FAILED
    spec = prob.spec
    spec.source = str(inp.spec)
    if not spec.guarantees:
        print(f"dynacert: {spec.model} has no guarantees to validate", file=sys.stderr)
        return EXIT_INFEASIBLE
    run, vname = validators(a.stubs)
    rpath = record.path_for(out)
    rec = None
    if rpath.is_file():
        rec = record.load(rpath)
        why = record.stale(rec, inp.root, inp.search)
        if why:
            say(f"record is stale ({'; '.join(why)}): validating without a kept bound; run "
                "`dynacert prove` again")
            rec = None
    if rec is None:
        rec = record.new(spec, [], root=inp.root, model=prob.model, reader=reader_name(),
                         search_dirs=inp.search)
    kept = record.kept_bounds(rec)
    if vname == "stub":
        evidence = run(spec, kept=kept or None, n=a.n, seed=a.seed)
    else:
        b = out / "backend"
        evidence = run(prob, kept=kept or None, n=a.n, seed=a.seed,
                       out_dir=b / "counterexamples", runs_dir=b / "runs",
                       samples=min(a.n, a.samples), worst_dir=b / "runs" / "worst",
                       falsify_dir=b / "falsify")
    rec = record.apply_evidence(rec, evidence, n=a.n, seed=a.seed, stub=(vname == "stub"),
                                root=inp.root)
    _provenance(rec, out, inp.root)
    path = record.write(rec, rpath)
    report = _report(rec, out, say)
    alarms = []
    for g in rec["guarantees"]:
        k, ev = g["kept"], g["evidence"]
        if not (k and ev and ev["worst"] is not None):
            continue
        b, w = float(Fraction(k["bound"])), ev["worst"]
        if (w < b) if g["kind"] == "Lower" else (w > b):
            what = "SOUNDNESS ALARM: built" if k["built"] else "unbuilt"
            alarms.append((k["built"], f"{g['id']}: {what} bound {b:.4g} from {k['method']} "
                                       f"exceeded by a run ({w:.4g})"))
    lines = [*_verdict_lines(rec), *[m for _, m in alarms],
             f"out: {out}  (report.pdf updated)" if report else f"record: {path}"]
    _emit(a, {"verb": "validate", "record": str(path), "record_data": rec,
              "alarms": [m for _, m in alarms]}, lines)
    if any(built for built, _ in alarms) or any(g["verdict"] == "violated"
                                                 for g in rec["guarantees"]):
        return EXIT_FAILED
    return EXIT_OK


def cmd_report(a, say) -> int:
    from . import record
    from .report import render
    inp = inputs(a)
    rpath = record.path_for(inp.out)
    if not rpath.is_file():
        print(f"dynacert: no record at {rpath}: run `dynacert prove` first", file=sys.stderr)
        return EXIT_INFEASIBLE
    rec = record.load(rpath)
    errs = record.check_schema(rec)
    if errs:
        print(f"dynacert: {rpath} does not match the record schema: {errs[0]}",
              file=sys.stderr)
        return EXIT_FAILED
    why = record.stale(rec, inp.root, inp.search)
    if why and not a.allow_stale:
        print(f"dynacert: the record is stale ({'; '.join(why)}): run `dynacert prove` again, "
              "or pass --allow-stale", file=sys.stderr)
        return EXIT_INFEASIBLE
    pdf = Path(a.output).resolve() if a.output else inp.out / "report.pdf"
    try:
        render(rec, inp.out, pdf, stale=why, keep_tex=a.keep_tex)
    except (RuntimeError, OSError) as e:
        print(f"dynacert: report: {e}", file=sys.stderr)
        return EXIT_FAILED
    _emit(a, {"verb": "report", "record": str(rpath), "pdf": str(pdf), "stale": why},
          [f"report: {pdf}"])
    return EXIT_OK


def cmd_plot(a, say) -> int:
    from . import record
    from .report import plots
    out = Path(a.outdir).resolve()
    if not record.path_for(out).is_file():
        print(f"dynacert: no record in {out}: run `dynacert prove`/`validate -o {a.outdir}` "
              "first", file=sys.stderr)
        return EXIT_INFEASIBLE
    written = plots.plot(out, a.what, Path(a.output) if a.output else None)
    if not written:
        print(f"dynacert: nothing to plot in {out}/backend (run `dynacert validate ... -o "
              f"{a.outdir}`)", file=sys.stderr)
        return EXIT_INFEASIBLE
    rep_ = _report(record.load(record.path_for(out)), out, say)
    _emit(a, {"verb": "plot", "files": [str(p) for p in written]},
          [f"plot: {p}" for p in written] + ([f"report: {rep_} (updated)"] if rep_ else []))
    return EXIT_OK


# ---- maximize --------------------------------------------------------------------------------

def cmd_maximize(a, say) -> int:
    from .claim import maximize as mx
    inp = inputs(a)
    names = [n.strip() for n in a.scale.split(",") if n.strip()]
    try:
        res = mx.search(inp, names, lo=Fraction(a.min), hi=Fraction(a.max),
                        steps=a.steps, stubs=a.stubs,
                        methods=a.methods.split(",") if a.methods else None, say=say)
    except mx.BadBlocks as e:
        print(f"dynacert: {e}", file=sys.stderr)
        return EXIT_INFEASIBLE
    lines = [f"{'pass' if ok else 'fail'} at {float(s):.6g}  ({why})" for s, ok, why in res.log]
    if res.best is None:
        _emit(a, {"verb": "maximize", "levels": res.json()},
              [*lines, "no level screened: nothing to prove"])
        return EXIT_FAILED
    say(f"best screened level {float(res.best):.6g}: proving {res.spec_file.name}")
    sub = mx.scaled_inputs(inp, res.spec_file, res.model)
    return cmd_prove(a, say, sub, [*lines, f"scale: {float(res.best):.6g} on "
                                           f"{', '.join(names)} ({res.spec_file.name})"])


# ---- parser ----------------------------------------------------------------------------------

def parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("files", nargs="+", metavar="FILE.mo",
                        help="PLANT.mo SPEC.mo: the plant's file and the spec's file. PLANT.mo "
                             "may be left out when the plant's class is found next to SPEC.mo "
                             "or on MODELICAPATH")
    common.add_argument("-o", "--out", metavar="OUT",
                        help="output directory, a standalone Lean project (default ./out/<Spec>)")
    common.add_argument("--model", help="spec model (default: the last model in SPEC.mo)")
    common.add_argument("--root", help="project directory for relative paths in the record")
    common.add_argument("-I", "--path", action="append", default=[], metavar="DIR",
                        help="extra Modelica search directory (repeatable)")
    common.add_argument("--stubs", action="store_true",
                        help="stand-in methods and validator (marked as stubs)")
    common.add_argument("--json", action="store_true", help="print the result as JSON")
    common.add_argument("-q", "--quiet", action="store_true", help="no progress messages")
    common.add_argument("--memory", default="8G",
                        help="memory cap for this process and for each Lean build (default 8G)")
    common.add_argument("--no-cap", action="store_true",
                        help="do not re-run this process under a systemd memory cap")

    lean = argparse.ArgumentParser(add_help=False)
    lean.add_argument("--lean", metavar="DIR",
                      help="the dynacert Lean library, built (default: this checkout's lean/)")
    lean.add_argument("--lean-git", metavar="URL", help="require the library from git instead")
    lean.add_argument("--lean-rev", metavar="REV", help="git revision for --lean-git")
    lean.add_argument("--policy", choices=["all", "first"], default="all",
                      help="portfolio policy: all methods, keep the tightest (default), or stop "
                           "once every guarantee is proved")
    lean.add_argument("--methods", metavar="A,B", help="run only these methods")
    lean.add_argument("--no-build", action="store_true",
                      help="write OUT but do not run the final lake build")
    lean.add_argument("--check", choices=["kernel", "native", "none"], default="kernel",
                      help="how certificates are checked: kernel (default; decide +kernel, "
                           "verdict 'proved'), native (native_decide, trusts the compiler, "
                           "verdict 'proved (native)'), none (no Lean build; the emitter's "
                           "exact re-check, verdict 'certified (not kernel-checked)')")
    lean.add_argument("--timeout", type=float, default=0,
                      help="seconds per Lean build (default: none)")

    ap = argparse.ArgumentParser(prog="dynacert", description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 epilog="Exit codes: 0 ok, 1 failed, 2 not applicable, "
                                        "64 usage. See docs/cli.md.")
    ap.add_argument("--version", action="store_true", help="print the version and exit")
    sub = ap.add_subparsers(dest="verb", metavar="VERB")
    raw = argparse.RawDescriptionHelpFormatter
    T = "examples/tutorial/"
    ex_files = f"{T}MassSpringDamper.mo {T}MassSpringDamperSpec.mo"

    def verb(name, parents, help_, usage, desc, examples):
        return sub.add_parser(
            name, parents=parents, help=help_, formatter_class=raw,
            usage=f"dynacert {name} {usage}",
            description="\n\n".join(textwrap.fill(x, 88) for x in (
                [desc, "PLANT.mo is optional: without it the plant's class is found next to "
                       "SPEC.mo or on MODELICAPATH."] if "PLANT.mo" in usage else [desc])),
            epilog="examples:\n" + "\n".join(f"  {e}" for e in examples))

    for name in ("prove", "check"):
        verb(name, [common, lean],
             "prove every guarantee" if name == "prove" else "alias of prove",
             "PLANT.mo SPEC.mo -o OUT [options]",
             "Write the claim (OUT/Spec.lean), search for certificates, emit and build "
             "OUT/Cert.lean, write OUT/record.json and OUT/report.pdf. OUT is a standalone "
             "Lean project: `cd OUT && lake build` re-checks it.",
             [f"dynacert {name} {ex_files} -o out/msd",
              f"dynacert {name} {T}MassSpringDamperSpec.mo -o out/msd      (plant found "
              "beside the spec)",
              f"dynacert {name} {ex_files} -o out/msd --methods lmi --policy first"])
    v = verb("validate", [common], "Monte Carlo and falsification inside the assumption sets",
             "PLANT.mo SPEC.mo -o OUT [-n N] [--seed S]",
             "Simulate inside the assumption sets (Monte Carlo, then an optimizer that searches "
             "for the worst case), merge each guarantee's worst run into OUT/record.json and "
             "refresh OUT/report.pdf. Runs are kept in OUT/backend/runs and "
             "OUT/backend/falsify for `dynacert plot`.",
             [f"dynacert validate {ex_files} -o out/msd",
              f"dynacert validate {ex_files} -o out/msd -n 500 --seed 1"])
    v.add_argument("-n", type=int, default=100, help="number of runs (default 100)")
    v.add_argument("--seed", type=int, default=0)
    v.add_argument("--samples", type=int, default=50,
                   help="Monte Carlo runs kept as CSV in OUT/backend/runs (default 50)")
    r = verb("report", [common], "the report as one PDF",
             "PLANT.mo SPEC.mo -o OUT [--output FILE.pdf]",
             "Render OUT/report.pdf from OUT/record.json (prove and validate already do).",
             [f"dynacert report {ex_files} -o out/msd",
              f"dynacert report {ex_files} -o out/msd --output msd.pdf --keep-tex"])
    r.add_argument("--output", metavar="FILE.pdf",
                   help="where to write it (default OUT/report.pdf)")
    r.add_argument("--allow-stale", action="store_true", help="render a stale record")
    r.add_argument("--keep-tex", action="store_true", help="keep the LaTeX source beside it")
    pl = verb("plot", [], "figures from OUT (no recomputation)",
              "OUT [--what runs|worst|both] [-o FILE.png]",
              "Plot from what `dynacert validate` saved in OUT, without simulating again: the "
              "Monte Carlo runs of each guaranteed output against its limit and certified bound, "
              "and the worst-case disturbance the optimizer found with the trajectory it causes. "
              "Also refreshes OUT/report.pdf.",
              ["dynacert plot out/msd", "dynacert plot out/msd --what worst -o worst.png"])
    pl.add_argument("outdir", metavar="OUT",
                    help="an output directory written by `dynacert prove`/`validate -o OUT`")
    pl.add_argument("--what", choices=["runs", "worst", "both"], default="both",
                    help="Monte Carlo runs, the optimizer's worst case, or both (default)")
    pl.add_argument("-o", "--output", metavar="FILE.png",
                    help="image file (default OUT/plots/<what>.png; with both: FILE_runs.png "
                         "and FILE_worst.png)")
    pl.add_argument("--json", action="store_true", help="print the result as JSON")
    pl.add_argument("-q", "--quiet", action="store_true", help="no progress messages")
    m = verb("maximize", [common, lean],
             "largest common factor on assumption bounds that still proves",
             "PLANT.mo SPEC.mo --scale BLOCK[,BLOCK] -o OUT [options]",
             "Find the largest factor s on the bounds of the named Assume blocks for which a "
             "method still proves every guarantee (search only, bisection), then prove that "
             "level in full. The scaled spec is written to OUT/<Spec>Scaled.mo.",
             [f"dynacert maximize {ex_files} --scale d -o out/msd-max",
              f"dynacert maximize {ex_files} --scale d -o out/msd-max --max 4 --steps 8"])
    m.add_argument("--scale", required=True, metavar="BLOCK[,BLOCK]",
                   help="Assume blocks whose bounds are scaled together")
    m.add_argument("--min", default="1/64", help="smallest factor tried (default 1/64)")
    m.add_argument("--max", default="16", help="largest factor tried (default 16)")
    m.add_argument("--steps", type=int, default=6, help="bisection steps (default 6)")
    return ap


def _self_cap(a, argv) -> int | None:
    """Re-run under `systemd-run --user --scope -p MemoryMax=…` (heavy verbs, real CLI only).
    No lock here: the Lean builds inside take the machine-wide Lean lock themselves."""
    from .claim import project
    if a.no_cap or os.environ.get("DYNACERT_CAPPED") or a.verb not in HEAVY or \
            not project.have_systemd_user():
        return None
    cmd = ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={a.memory}",
           "-p", "MemorySwapMax=0", "nice", "-n", "10", sys.executable, "-m", "dynacert",
           *argv]
    env = dict(os.environ, DYNACERT_CAPPED="1",
               PYTHONPATH=os.pathsep.join([str(Path(__file__).resolve().parents[1]),
                                           os.environ.get("PYTHONPATH", "")]).rstrip(os.pathsep))
    r = subprocess.run(cmd, env=env)
    if r.returncode in (137, -9):
        print(f"dynacert: killed at the {a.memory} memory cap (not retried)", file=sys.stderr)
        return EXIT_FAILED
    return r.returncode


def main(argv=None) -> int:
    real = argv is None
    argv = sys.argv[1:] if argv is None else list(argv)
    ap = parser()
    try:
        a = ap.parse_args(argv)
    except SystemExit as e:                   # argparse exits 2 on usage errors; v1 uses 64
        return EXIT_OK if e.code == 0 else EXIT_USAGE
    if a.version:
        from .record import versions
        print(f"dynacert {versions.dynacert(versions.repo_root())}")
        return EXIT_OK
    if not a.verb:
        ap.print_help(sys.stderr)
        return EXIT_USAGE
    if a.verb == "plot":
        say = (lambda *m: None) if (a.quiet or a.json) else (
            lambda *m: print(*m, file=sys.stderr))
        return cmd_plot(a, say)
    if len(a.files) > 2:
        print("dynacert: give PLANT.mo SPEC.mo, or SPEC.mo", file=sys.stderr)
        return EXIT_USAGE
    for f in a.files:
        if not Path(f).is_file():
            print(f"dynacert: {f}: no such file", file=sys.stderr)
            return EXIT_USAGE
    if real:
        code = _self_cap(a, argv)
        if code is not None:
            return code
    say = (lambda *m: None) if (a.quiet or a.json) else (
        lambda *m: print(*m, file=sys.stderr))
    from .claim.project import LibraryMissing
    from .claim.rumoca_env import RumocaMissing, ensure
    try:
        if a.verb in HEAVY:
            say(f"rumoca: {ensure()['version']}")
        return {"prove": cmd_prove, "check": cmd_prove, "validate": cmd_validate,
                "report": cmd_report, "maximize": cmd_maximize}[a.verb](a, say)
    except Unavailable as e:
        print(f"dynacert: {e}", file=sys.stderr)
        return EXIT_INFEASIBLE
    except RumocaMissing as e:
        print(f"dynacert: {e}", file=sys.stderr)
        return EXIT_INFEASIBLE
    except LibraryMissing as e:
        print(f"dynacert: {e}", file=sys.stderr)
        return EXIT_FAILED
    except (ValueError, OSError, KeyError) as e:
        print(f"dynacert: {type(e).__name__ if isinstance(e, KeyError) else ''}"
              f"{': ' if isinstance(e, KeyError) else ''}{e}", file=sys.stderr)
        return EXIT_FAILED


if __name__ == "__main__":
    sys.exit(main())
