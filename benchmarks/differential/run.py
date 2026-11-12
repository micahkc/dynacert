#!/usr/bin/env python3
"""Differential testing of rumoca against OpenModelica (spec: transcription evidence item 2).

Every model is simulated by rumoca (Python binding, its native solver) and by OpenModelica
(`omc`, DASSL), on the same horizon with tight tolerances, through the same generated wrapper:

    model DiffWrap_<M>
      <M> sys;
    equation
      sys.u = 0.1*sin(0.5*time + 0.3);     // one deterministic signal per scalar input
    end DiffWrap_<M>;

Both trajectories are interpolated onto one time grid and compared per variable (every state
and algebraic rumoca reports that OpenModelica also writes):

    abs  = max_t |x_rumoca(t) - x_omc(t)|
    rel  = abs / max(max_t |x_omc(t)|, FLOOR)

A model is flagged when its worst `rel` exceeds the threshold. A tool failure (compile,
initialization, solver, timeout) is recorded with the tool and its message.

Usage:
    /usr/bin/python3 benchmarks/differential/run.py                    # all DynaCert 1 examples
    /usr/bin/python3 benchmarks/differential/run.py --only ClosedLoop PendulumPD -j 2
    /usr/bin/python3 benchmarks/differential/run.py --file my.mo --model My --out /tmp/d

Results: benchmarks/differential/results.json and results.md (or --out DIR).
"""

from __future__ import annotations

import argparse
import json
import math
import os
import re
import resource
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass, field
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEV = Path("/home/micah/Research/development")
EXAMPLES = Path(os.environ.get("DYNACERT1_EXAMPLES", DEV / "dynacert" / "examples"))
LIEGROUPS = Path(os.environ.get("DYNACERT_LIEGROUPS", DEV / "modelica_models" / "LieGroups"))

RTOL, ATOL = 1e-8, 1e-10
NPOINTS = 501            # common grid, inclusive of both ends
FLOOR = 1e-3             # scale floor for the relative deviation
THRESHOLD = 1e-3         # flag a model whose worst relative deviation exceeds this
DEFAULT_T = 10.0
AMPLITUDE = 0.1
MEM_LIMIT = 6 << 30      # address-space cap per case (bytes); the machine is shared

# Files that are packages: which classes in them are simulated.
PACKAGE_MODELS = {
    "QuadrotorFullStack": ["QuadrotorFullStack.ClosedLoopHover",
                           "QuadrotorFullStack.ClosedLoopPIDHover",
                           "QuadrotorFullStack.Maneuver",
                           "QuadrotorFullStack.ManeuverPID"],
}


@dataclass
class Case:
    id: str
    file: str
    model: str
    roots: list[str] = field(default_factory=list)   # extra library roots (LieGroups, ...)
    T: float = DEFAULT_T


# --- discovery ---------------------------------------------------------------------------------

def horizon(text: str) -> float:
    m = re.search(r"StopTime\s*=\s*([0-9.eE+-]+)", text)
    if m:
        return float(m.group(1))
    m = re.search(r"__Dynacert\(\s*horizon\s*=\s*([0-9.eE+-]+)", text)
    return float(m.group(1)) if m else DEFAULT_T


def discover(root: Path = EXAMPLES) -> list[Case]:
    """Every self-contained model in DynaCert 1's examples: the class named after the file, or
    the listed classes of a package file."""
    cases = []
    for f in sorted(root.rglob("*.mo")):
        text = f.read_text()
        stem = f.stem
        roots = [str(LIEGROUPS)] if "LieGroups." in text else []
        T = horizon(text)
        if stem in PACKAGE_MODELS:
            for m in PACKAGE_MODELS[stem]:
                cases.append(Case(m, str(f), m, roots, T))
        elif re.search(rf"^\s*(model|block|class)\s+{re.escape(stem)}\b", text, re.M):
            cases.append(Case(stem, str(f), stem, roots, T))
        else:
            print(f"skip {f}: no class named {stem}", file=sys.stderr)
    return cases


# --- wrapper -----------------------------------------------------------------------------------

def scalar_names(name: str, dims) -> list[str]:
    dims = [int(d) for d in (dims or [])]
    if not dims:
        return [name]
    out = [""]
    for d in dims:
        out = [f"{p},{i}" if p else str(i) for p in out for i in range(1, d + 1)]
    return [f"{name}[{p}]" for p in out]


def signal_expr(k: int) -> str:
    """The deterministic test signal for the k-th scalar input (same text in both tools)."""
    w = 0.5 + 0.25 * (k % 4)
    ph = 0.3 * (k % 5)
    return f"{AMPLITUDE}*sin({w}*time + {ph})"


def wrapper(model: str, inputs: list[tuple[str, list]]) -> tuple[str, str, dict]:
    cls = "DiffWrap_" + re.sub(r"\W", "_", model)
    eqs, signals, k = [], {}, 0
    for name, dims in inputs:
        for s in scalar_names(name, dims):
            e = signal_expr(k)
            eqs.append(f"  sys.{s} = {e};")
            signals[s] = e
            k += 1
    src = "\n".join([f"model {cls}", f"  {model} sys;", "equation", *eqs, f"end {cls};", ""])
    return cls, src, signals


# --- one case (runs in a child process) --------------------------------------------------------

def _limit():
    try:
        resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT, MEM_LIMIT))
    except (ValueError, OSError):
        pass


def prepare(case: Case, work: Path) -> tuple[str, str, dict]:
    """The wrapper for `case`: inputs from rumoca's view of the bare model, or (when rumoca
    cannot load it) from the `input` declarations in the source text."""
    try:
        import rumoca
        m = rumoca.Session(roots=[case.file, *case.roots]).load(case.file, model=case.model)
        inputs = [(v, list(m.inputs[v].dims or [])) for v in m.inputs.names]
    except Exception:
        text = Path(case.file).read_text()
        inputs = [(n, [int(x) for x in re.findall(r"\d+", d or "")])
                  for n, d in re.findall(r"^\s*input\s+Real\s+(\w+)\s*(\[[\d,\s]+\])?",
                                         text, re.M)]
    cls, src, signals = wrapper(case.model, inputs)
    (work / f"{cls}.mo").write_text(src)
    return cls, src, signals


def run_rumoca(case: Case, work: Path, cls: str, src: str, T: float, tol: float = RTOL) -> dict:
    import numpy as np
    import rumoca

    # The wrapper goes in one file with the model's source: rumoca 0.10.3 does not resolve
    # library functions (LieGroups) called by a class in a second root file
    # (benchmarks/coverage/repros/LibFnFromSecondFile).
    rdir = work / f"rumoca_{tol:g}"
    rdir.mkdir()
    comb = rdir / f"{cls}.mo"
    comb.write_text(Path(case.file).read_text() + "\n" + src)
    w = rumoca.Session(roots=[str(comb), *case.roots]).load(str(comb), model=cls)
    cfg = rumoca.SimConfig(rtol=tol, atol=tol * ATOL / RTOL)
    t0 = time.time()
    r = w.simulate((0.0, T), dt=T / (NPOINTS - 1), config=cfg)
    series = {n: np.asarray(r[n], float).tolist() for n in r.names if n.startswith("sys.")}
    return {"time": np.asarray(r.time, float).tolist(), "series": series,
            "states": list(w.states.names), "seconds": time.time() - t0}


def run_omc(case: Case, work: Path, cls: str, T: float, timeout: float,
            tol: float = RTOL) -> dict:
    loads = [f'loadFile("{r}/package.mo")' if Path(r).is_dir() else f'loadFile("{r}")'
             for r in case.roots]
    script = "\n".join([
        *[f"{l}; getErrorString();" for l in loads],
        f'loadFile("{case.file}"); getErrorString();',
        f'loadFile("{work / (cls + ".mo")}"); getErrorString();',
        f'res := simulate({cls}, startTime=0, stopTime={T!r}, numberOfIntervals={NPOINTS - 1},'
        f' tolerance={tol!r}, method="dassl", outputFormat="csv",'
        f' simflags="-emit_protected"); getErrorString();',
        'res.messages;',
        'res.resultFile;',
    ]) + "\n"
    (work / "run.mos").write_text(script)
    (work / f"{cls}_res.csv").unlink(missing_ok=True)
    t0 = time.time()
    p = subprocess.run(["omc", "run.mos"], cwd=work, capture_output=True, text=True,
                       timeout=timeout)
    out = p.stdout + p.stderr
    csv = work / f"{cls}_res.csv"
    if not csv.exists():
        raise ToolError("omc", _tail(out))
    import numpy as np
    import csv as csvmod
    with open(csv, newline="") as fh:
        header = [h.strip() for h in next(csvmod.reader(fh))]
    data = np.genfromtxt(csv, delimiter=",", skip_header=1)
    data = np.atleast_2d(data)
    t = data[:, 0]
    series = {h: data[:, i].tolist() for i, h in enumerate(header)
              if h.startswith("sys.") and not h.startswith("der(")}
    warn = [l for l in out.splitlines() if "Warning" in l or "Error" in l]
    return {"time": t.tolist(), "series": series, "seconds": time.time() - t0,
            "warnings": warn[:5]}


class ToolError(Exception):
    def __init__(self, tool, msg):
        super().__init__(msg)
        self.tool, self.msg = tool, msg


def _tail(s: str, n: int = 1200) -> str:
    s = re.sub(r"\n\s*\n", "\n", s.strip())
    return s if len(s) <= n else "..." + s[-n:]


def compare(a: dict, b: dict, T: float) -> dict:
    import numpy as np
    grid = np.linspace(0.0, T, NPOINTS)
    ta, tb = np.asarray(a["time"]), np.asarray(b["time"])
    out = {}
    for n in sorted(set(a["series"]) & set(b["series"])):
        xa = np.interp(grid, ta, np.asarray(a["series"][n]))
        xb = np.interp(grid, tb, np.asarray(b["series"][n]))
        if not (np.all(np.isfinite(xa)) and np.all(np.isfinite(xb))):
            out[n] = {"abs": math.inf, "rel": math.inf, "peak": math.nan, "t_worst": None}
            continue
        d = np.abs(xa - xb)
        i = int(np.argmax(d))
        peak = float(np.max(np.abs(xb)))
        out[n] = {"abs": float(d[i]), "rel": float(d[i] / max(peak, FLOOR)), "peak": peak,
                  "t_worst": float(grid[i])}
    return out


def recheck(case, work, cls, src, T, timeout, var) -> dict:
    """A flagged model again at 100x tighter tolerances in both tools: a deviation that
    shrinks with the tolerance is solver error, one that stays is a transcription suspect."""
    tol = RTOL / 100
    out = {"rtol": tol}
    try:
        ra = run_rumoca(case, work, cls, src, T, tol)
        rb = run_omc(case, work, cls, T, timeout, tol)
        v = compare(ra, rb, T)
        worst = max(v, key=lambda n: v[n]["rel"])
        out.update({"variable": worst, **v[worst], "flagged_var": v.get(var)})
        out["verdict"] = "solver tolerance" if v[worst]["rel"] <= THRESHOLD else "persists"
    except Exception as e:
        out["error"] = _tail(f"{type(e).__name__}: {e}", 400)
    return out


def run_case(case: Case, timeout: float) -> dict:
    res = {"case": asdict(case), "status": "ok", "failures": []}
    work = Path(tempfile.mkdtemp(prefix=f"diff_{case.id.replace('.', '_')}_"))
    try:
        T = case.T
        cls, src, signals = prepare(case, work)
        res["inputs"] = signals
        try:
            ra = run_rumoca(case, work, cls, src, T)
        except Exception as e:  # rumoca: compile or simulate
            res["failures"].append({"tool": "rumoca", "error": _tail(f"{type(e).__name__}: {e}")})
            ra = None
        try:
            rb = run_omc(case, work, cls, T, timeout)
        except ToolError as e:
            res["failures"].append({"tool": e.tool, "error": e.msg})
            rb = None
        except subprocess.TimeoutExpired:
            res["failures"].append({"tool": "omc", "error": f"timeout after {timeout} s"})
            rb = None
        if ra:
            res["rumoca_seconds"] = ra["seconds"]
        if rb:
            res["omc_seconds"] = rb["seconds"]
            res["omc_warnings"] = rb["warnings"]
        if ra and rb:
            ra_end, rb_end = ra["time"][-1] if ra["time"] else 0, rb["time"][-1]
            if ra_end < T * (1 - 1e-9) or rb_end < T * (1 - 1e-9):
                res["failures"].append({"tool": "rumoca" if ra_end < rb_end else "omc",
                                        "error": f"stopped early: rumoca t={ra_end}, "
                                                 f"omc t={rb_end}"})
            Tc = min(T, ra_end, rb_end)
            v = compare(ra, rb, Tc)
            res["variables"] = v
            res["compared"] = len(v)
            res["only_rumoca"] = sorted(set(ra["series"]) - set(rb["series"]))[:20]
            if v:
                worst = max(v, key=lambda n: (v[n]["rel"], v[n]["abs"]))
                res["worst"] = {"variable": worst, **v[worst]}
                res["status"] = "flagged" if v[worst]["rel"] > THRESHOLD else "ok"
                if res["status"] == "flagged":
                    res["tight"] = recheck(case, work, cls, src, Tc, timeout, worst)
            else:
                res["status"] = "no-common-variables"
        else:
            res["status"] = "failed"
    finally:
        shutil.rmtree(work, ignore_errors=True)
    return res


# --- driver ------------------------------------------------------------------------------------

def run_child(case: Case, timeout: float) -> dict:
    """One case in its own process group, so a timeout kills omc and its compiler too."""
    t0 = time.time()
    with tempfile.NamedTemporaryFile("r", suffix=".json", delete=False) as fh:
        out = fh.name
    cmd = [sys.executable, str(Path(__file__).resolve()), "--case", json.dumps(asdict(case)),
           "--case-out", out, "--timeout", str(timeout)]
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True, preexec_fn=_limit)
    try:
        log, _ = p.communicate(timeout=timeout * 2 + 30)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        res = {"case": asdict(case), "status": "failed",
               "failures": [{"tool": "harness", "error": f"timeout after {timeout * 2 + 30} s"}]}
    else:
        try:
            res = json.loads(Path(out).read_text())
        except (OSError, json.JSONDecodeError):
            res = {"case": asdict(case), "status": "failed",
                   "failures": [{"tool": "harness", "error": _tail(
                       f"child exited {p.returncode}: {log}")}]}
    Path(out).unlink(missing_ok=True)
    res["seconds"] = time.time() - t0
    return res


def fmt(x) -> str:
    if x is None:
        return "-"
    if isinstance(x, float) and (math.isinf(x) or math.isnan(x)):
        return str(x)
    return f"{x:.2e}"


def write_md(results: list[dict], path: Path, meta: dict):
    ok = [r for r in results if r["status"] == "ok"]
    fl = [r for r in results if r["status"] == "flagged"]
    fa = [r for r in results if r["status"] not in ("ok", "flagged")]
    L = ["# Differential testing: rumoca vs OpenModelica", "",
         f"Generated by `benchmarks/differential/run.py` on {meta['date']}. "
         f"rumoca {meta['rumoca']} (Python binding, native solver), {meta['omc']} (DASSL).",
         f"Tolerances rtol = {RTOL:g}, atol = {ATOL:g}; common grid of {NPOINTS} points; "
         f"relative deviation = max abs deviation / max(peak |x_omc|, {FLOOR:g}); "
         f"flag threshold {THRESHOLD:g}. Inputs are bound to `{AMPLITUDE}*sin(w*time + phi)` "
         "(w, phi fixed per input index) in both tools.", "",
         f"**{len(results)} models: {len(ok)} agree, {len(fl)} flagged, {len(fa)} failed.**", "",
         "| model | status | vars | worst variable | max abs | max rel | t worst | note |",
         "|---|---|---:|---|---:|---:|---:|---|"]
    for r in sorted(results, key=lambda r: r["case"]["id"]):
        w = r.get("worst", {})
        note = "; ".join(f"{f['tool']}: {f['error'].splitlines()[0][:120]}"
                         for f in r["failures"]).replace("|", "\\|")
        L.append(f"| {r['case']['id']} | {r['status']} | {r.get('compared', '-')} | "
                 f"{w.get('variable', '-')} | {fmt(w.get('abs'))} | {fmt(w.get('rel'))} | "
                 f"{w.get('t_worst', '-') if w else '-'} | {note} |")
    if fl:
        L += ["", "## Flagged models: variables over the threshold", ""]
        for r in fl:
            bad = sorted(((n, v) for n, v in r["variables"].items() if v["rel"] > THRESHOLD),
                         key=lambda x: -x[1]["rel"])
            t = r.get("tight", {})
            tnote = (f" At rtol {t['rtol']:g}: worst `{t['variable']}` rel {fmt(t['rel'])} "
                     f"({t['verdict']})." if "verdict" in t else
                     f" Recheck failed: {t.get('error', '-')}")
            L.append(f"- **{r['case']['id']}**{tnote} At rtol {RTOL:g}: " + ", ".join(
                f"`{n}` rel {fmt(v['rel'])} abs {fmt(v['abs'])}" for n, v in bad[:8])
                + (f" (+{len(bad) - 8} more)" if len(bad) > 8 else ""))
    if fa:
        L += ["", "## Failures", ""]
        for r in fa:
            for f in r["failures"]:
                msg = f["error"].strip().replace("\n", "\n    ")
                L.append(f"- **{r['case']['id']}** ({f['tool']}):\n\n    {msg}\n")
    L += ["", "Per-variable deviations for every model are in `results.json` "
          "(`variables`: abs, rel, peak, t_worst).", ""]
    path.write_text("\n".join(L))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--examples", type=Path, default=EXAMPLES)
    ap.add_argument("--only", nargs="*", help="case ids to run (default: all)")
    ap.add_argument("--file", type=Path, help="a single .mo file (with --model)")
    ap.add_argument("--model")
    ap.add_argument("--root", action="append", default=[], help="extra library root")
    ap.add_argument("--T", type=float, help="horizon override")
    ap.add_argument("-j", "--jobs", type=int, default=3)
    ap.add_argument("--timeout", type=float, default=240.0, help="per tool, per model [s]")
    ap.add_argument("--out", type=Path, default=HERE)
    ap.add_argument("--case", help=argparse.SUPPRESS)
    ap.add_argument("--case-out", help=argparse.SUPPRESS)
    a = ap.parse_args(argv)

    if a.case:   # child mode
        case = Case(**json.loads(a.case))
        try:
            res = run_case(case, a.timeout)
        except Exception as e:
            res = {"case": asdict(case), "status": "failed",
                   "failures": [{"tool": "harness", "error": _tail(f"{type(e).__name__}: {e}")}]}
        Path(a.case_out).write_text(json.dumps(res))
        return 0

    if a.file:
        cases = [Case(a.model or a.file.stem, str(a.file.resolve()), a.model or a.file.stem,
                      [str(Path(r).resolve()) for r in a.root],
                      a.T or horizon(a.file.read_text()))]
    else:
        cases = discover(a.examples)
        if a.only:
            cases = [c for c in cases if c.id in set(a.only)]
        if a.T:
            for c in cases:
                c.T = a.T
    jobs = max(1, min(a.jobs, 4))
    results = []
    with ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(lambda c: run_child(c, a.timeout), cases):
            w = r.get("worst", {})
            print(f"{r['case']['id']:40s} {r['status']:10s} {w.get('variable', ''):28s} "
                  f"rel {fmt(w.get('rel'))}  ({r['seconds']:.0f} s)", flush=True)
            results.append(r)
    import rumoca
    omc = subprocess.run(["omc", "--version"], capture_output=True, text=True).stdout.strip()
    meta = {"date": time.strftime("%Y-%m-%d"), "rumoca": rumoca.version(), "omc": omc,
            "rtol": RTOL, "atol": ATOL, "points": NPOINTS, "floor": FLOOR,
            "threshold": THRESHOLD, "examples": str(a.examples)}
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "results.json").write_text(json.dumps({"meta": meta, "results": results},
                                                   indent=1))
    write_md(results, a.out / "results.md", meta)
    n_ok = sum(r["status"] == "ok" for r in results)
    print(f"{n_ok}/{len(results)} agree; results in {a.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
