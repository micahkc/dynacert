#!/usr/bin/env python3
"""rumoca coverage on third-party Modelica (spec: "Coverage targets"; work package D12).

For each candidate model, four questions, each answered by running the tool:

    compile   rumoca flattens it and builds the DAE        `rumoca compile --emit dae-json`
    simulate  rumoca simulates it                          `rumoca sim` (inputs bound to 0)
    lean      the pinned Lean-target binary exports it     `rumoca-dynacert-pinned --target lean_dae`
    sympy     the same binary exports the Python view      `... --target sympy_dae`

plus `omc checkModel` as a reference that the model itself is valid. A failing stage records
the first error and the construct it is attributed to (`CONSTRUCTS` below; refined by hand in
docs/transcription.md).

Usage:
    /usr/bin/python3 benchmarks/coverage/run.py               # all candidates
    /usr/bin/python3 benchmarks/coverage/run.py --only MSL.PID_Controller -j 2

Results: benchmarks/coverage/results.json and results.md.
"""

from __future__ import annotations

import argparse
import json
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
RUMOCA = os.environ.get("RUMOCA", str(Path.home() / ".cargo/bin/rumoca"))
PINNED = os.environ.get("DYNACERT_RUMOCA", str(DEV / "rumoca/lean_target/rumoca-dynacert-pinned"))
TARGETS = Path(os.environ.get("DYNACERT_TARGETS",
                              DEV / "rumoca/rumoca-dynacert/examples/codegen"))
# CogniPilot modelica_models: the public repo (Geodesy, LieGroup, LieGroups, RigidBody) and the
# full working tree that has Vehicles, Control, Estimation, Tests (a snapshot of the rdd2
# models, efc2300, 2026-10-21).
CP_PUBLIC = Path(os.environ.get("CP_PUBLIC", DEV / "modelica_models"))
CP_FULL = Path(os.environ.get("CP_FULL", DEV / "backstepping/cognipilot/modelica_models_W"))
# MSL 4.1.0 as rumoca's own MSL tests use it (OpenModelica's 4.0.0 copy has a ModelicaServices
# that calls OpenModelica builtins); omc checks against its installed MSL 4.0.0.
MSL = Path(os.environ.get("MSL", DEV / "rumoca/rumoca/target/msl/ModelicaStandardLibrary-4.1.0"))
MSL_PKG = MSL / "Modelica 4.1.0" / "package.mo"
HARNESS = HERE / "harness"

TIMEOUT = 300.0
MEM_LIMIT = 10 << 30


@dataclass
class Candidate:
    id: str
    group: str
    file: str                 # file handed to rumoca
    model: str
    roots: list[str] = field(default_factory=list)
    omc: list[str] = field(default_factory=list)   # files omc loads ("MSL" = loadModel)
    T: float | None = None    # None: the model's experiment(StopTime)
    note: str = ""


def _cp_full_pkgs() -> list[str]:
    return [str(p) for p in sorted(CP_FULL.glob("*/package.mo"))]


def dynacert1_candidates() -> list[Candidate]:
    """DynaCert 1's examples (the models of the differential run), as a transcription baseline."""
    sys.path.insert(0, str(HERE.parent / "differential"))
    import run as diff
    return [Candidate(f"DC1.{c.id}", "DynaCert 1 examples", c.file, c.model, c.roots,
                      [*(str(Path(r) / "package.mo") for r in c.roots), c.file], c.T)
            for c in diff.discover()]


def probe_candidates() -> list[Candidate]:
    """One small model per Modelica construct (probes/): the transcribed-vs-rejected list."""
    return [Candidate(f"probe.{f.stem}", "construct probes", str(f), f.stem, [], [str(f)], 1.0)
            for f in sorted((HERE / "probes").glob("*.mo"))]


def candidates() -> list[Candidate]:
    C = []
    pub, full = str(CP_PUBLIC), str(CP_FULL)
    pub_pkgs = [str(CP_PUBLIC / p / "package.mo") for p in ("LieGroup", "LieGroups", "RigidBody",
                                                            "Geodesy")]
    rb = str(CP_PUBLIC / "RigidBody/package.mo")
    for m in ("QuadrotorSIL", "RoverPlant", "FixedWingPlant"):
        C.append(Candidate(f"CP.RigidBody.{m}", "CogniPilot (public)", rb,
                           f"RigidBody.Examples.{m}", [pub], pub_pkgs, 1.0))
    C.append(Candidate("CP.LieGroup.SO3.Quaternion", "CogniPilot (public)",
                       str(CP_PUBLIC / "LieGroup/package.mo"), "LieGroup.SO3.Quaternion",
                       [pub], pub_pkgs, 1.0))
    for h in ("LieGroupsAttitude", "GeodesyTrack"):
        f = str(HARNESS / f"{h}.mo")
        C.append(Candidate(f"CP.{h}", "CogniPilot (public)", f, h, [pub], [*pub_pkgs, f], 1.0,
                           "harness model calling the library's functions"))
    fp = _cp_full_pkgs()
    veh = str(CP_FULL / "Vehicles/package.mo")
    for m in ("Templates.QuadrotorPlant", "Rdd2.LogLinearController", "Rdd2.Plant",
              "Rdd2.WaypointVehicleSystem", "Templates.FixedWingPlant",
              "Cubs2.ClosedLoopVehicle"):
        C.append(Candidate(f"CP.Vehicles.{m}", "CogniPilot (full tree)", veh, f"Vehicles.{m}",
                           [full], fp, 1.0))
    tests = str(CP_FULL / "Tests/package.mo")
    for m in ("LieGroupsTests", "GeodesyTests", "LogLinearTests"):
        C.append(Candidate(f"CP.Tests.{m}", "CogniPilot (full tree)", tests, f"Tests.{m}",
                           [full], fp, 1.0, "assertion-based test model"))
    for m in ("Blocks.Examples.PID_Controller",
              "Blocks.Examples.Filter",
              "Mechanics.Rotational.Examples.First",
              "Mechanics.Rotational.Examples.CoupledClutches",
              "Mechanics.Translational.Examples.SignConvention",
              "Electrical.Analog.Examples.ChuaCircuit",
              "Electrical.Machines.Examples.DCMachines.DCPM_Start",
              "Thermal.HeatTransfer.Examples.TwoMasses",
              "Mechanics.MultiBody.Examples.Elementary.DoublePendulum",
              "Fluid.Examples.HeatingSystem"):
        C.append(Candidate(f"MSL.{m.split('.')[-1]}", "Modelica Standard Library 4.1.0",
                           str(MSL_PKG), f"Modelica.{m}", [str(MSL)], ["MSL"]))
    return C


# --- construct attribution ---------------------------------------------------------------------

# (pattern on the error text, construct). First match wins; refined by hand in the docs.
CONSTRUCTS = [
    (r"feature 'clocks'", "clocks (when sample(...) partitions)"),
    (r"ED019.*function conditional", "function output unassigned on a branch"),
    (r"ED019.*while", "while loop without a static bound (function)"),
    (r"ED019.*function statement", "function statement without a DAE owner (while)"),
    (r"partial class .*Medium", "replaceable Medium package (Modelica.Media)"),
    (r"unbalanced model", "when / pre / discrete equations (unbalanced in the DAE)"),
    (r"external C function|ModelicaStandardTables", "external functions / tables"),
    (r"function assertion failed", "assert in a function (constant evaluation)"),
    (r"feature 'initialization'", "initial equations"),
    (r"unsupported-feature:dae-modelica-scalar:enumeration", "enumerations"),
    (r"initial equation|feature 'initialization'", "initial equations"),
    (r"\bwhen\b|feature 'events'|discrete|sample\(|\bpre\(|reinit", "when / pre / sample (events)"),
    (r"external function|external", "external functions"),
    (r"stream|inStream|actualStream", "stream connectors"),
    (r"enumeration", "enumerations"),
    (r"record", "records"),
    (r"assert", "assert"),
    (r"String", "strings"),
    (r"Boolean|Integer", "Boolean/Integer variables"),
    (r"algorithm", "algorithm sections"),
    (r"pure-call|slot interface", "function calls in the solve IR"),
    (r"unresolved function call", "function resolution across roots"),
    (r"unresolved", "name resolution"),
    (r"for-loop|for loop", "for loops"),
    (r"has neither a checked default nor a runtime value", "unbound inputs"),
    (r"timeout", "timeout"),
]


LEAN_FEATURES = {
    "events": "when / pre / sample / discrete variables / assert",
    "initial-equations": "initial equations",
    "external-function": "external functions",
    "multiple-outputs": "functions with several outputs",
    "loop-carried-values": "for loops carrying several values (functions)",
    "function-statement": "function statement form (while / return / ...)",
    "dynamic-subscript": "dynamic subscripts",
    "subscript": "slices / subscripts",
    "array-builtin": "array builtins",
    "builtin": "builtin functions",
    "scalar": "Integer / Boolean / String / enumeration variables",
    "role": "variable role (discrete / Integer / Boolean)",
    "array-power": "array power",
    "literal": "literals (String / enumeration)",
    "expression": "expression form",
}


def attribute(err: str) -> str:
    err = re.sub(r"-?\s*\n?\s*│\s*", lambda m: "-" if m.group(0).startswith("-") else " ", err)
    m = re.search(r"unsupported-feature:(?:lean|sympy)-dae-([a-z-]+)", err)
    if m:
        return "lean-dae: " + LEAN_FEATURES.get(m.group(1), m.group(1))
    for pat, name in CONSTRUCTS:
        if re.search(pat, err):
            return name
    return "other"


ANSI = re.compile(r"\x1b\[[0-9;]*m")


def errors(text: str, n: int = 6) -> str:
    """The error lines of a rumoca/omc log (warnings dropped)."""
    text = ANSI.sub("", text)
    lines = [l.rstrip() for l in text.splitlines() if l.strip()]
    keep = [l for l in lines if not re.search(r"warning\[|^\[rumoca\] warning|Warning:", l)]
    hits = [i for i, l in enumerate(keep) if re.search(r"error|Error|\[E[A-Z]\d+|unsupported|"
                                                       r"not supported|failed|Failed|panick", l)]
    if hits:
        i = hits[0]
        return "\n".join(keep[i:i + n])
    return "\n".join(keep[-n:])


# --- stages ------------------------------------------------------------------------------------

def _limit():
    try:
        resource.setrlimit(resource.RLIMIT_AS, (MEM_LIMIT, MEM_LIMIT))
    except (ValueError, OSError):
        pass


def sh(cmd, cwd, timeout=TIMEOUT) -> tuple[int, str, float]:
    t0 = time.time()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, start_new_session=True, preexec_fn=_limit)
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return -1, f"timeout after {timeout:.0f} s", time.time() - t0
    return p.returncode, out, time.time() - t0


def roots_args(c: Candidate) -> list[str]:
    return [a for r in c.roots for a in ("--source-root", r)]


def dae_inputs(path: Path) -> list[tuple[str, str, list[int]]]:
    d = json.loads(path.read_text())["storage"]
    vt = d["value_types"]
    out = []
    for v in d["variables"]:
        if v["role"] == "input":
            t = vt[v["value_type"]] if isinstance(v["value_type"], int) else {}
            out.append((v["name"], t.get("scalar", "real"), t.get("dimensions") or []))
    return out


def wrapper(c: Candidate, inputs) -> tuple[str, str]:
    cls = "Cov_" + re.sub(r"\W", "_", c.model)
    zero = {"real": "0.0", "integer": "0", "boolean": "false"}
    eqs = []
    for name, kind, dims in inputs:
        z = zero.get(str(kind).lower(), "0.0")
        rhs = f"fill({z}, {', '.join(map(str, dims))})" if dims else z
        eqs.append(f"  sys.{name} = {rhs};")
    return cls, "\n".join([f"model {cls}", f"  {c.model} sys;", "equation", *eqs,
                           f"end {cls};", ""])


def stage_compile(c, work):
    rc, out, dt = sh([RUMOCA, "compile", c.file, "-m", c.model, *roots_args(c),
                      "--emit", "dae-json", "-o", "dae.json"], work)
    ok = rc == 0 and (work / "dae.json").exists()
    return {"ok": ok, "seconds": dt, **({} if ok else {"error": errors(out)})}


def stage_sim(c, work, inputs):
    T = c.T or (1.0 if inputs else None)    # wrappers have no experiment annotation
    tend = ["--t-end", repr(T)] if T else []
    if inputs:
        cls, src = wrapper(c, inputs)
        wf = work / f"{cls}.mo"
        if any(Path(c.file).resolve().is_relative_to(Path(r).resolve()) for r in c.roots):
            wf.write_text(src)
        else:   # a standalone file goes in one file with its wrapper (repros/LibFnFromSecondFile)
            wf.write_text(Path(c.file).read_text() + "\n" + src)
        cmd = [RUMOCA, "sim", str(wf), "-m", cls, *roots_args(c), *tend, "-o", "sim.csv"]
    else:
        cmd = [RUMOCA, "sim", c.file, "-m", c.model, *roots_args(c), *tend, "-o", "sim.csv"]
    rc, out, dt = sh(cmd, work)
    csv = work / "sim.csv"
    ok = rc == 0 and csv.exists()
    res = {"ok": ok, "seconds": dt, "wrapped_inputs": len(inputs)}
    if ok:
        with open(csv) as fh:
            rows = fh.read().splitlines()
        res["points"] = len(rows) - 1
        try:
            res["t_end"] = float(rows[-1].split(",")[0])
        except (ValueError, IndexError):
            pass
    else:
        res["error"] = errors(out)
    return res


def stage_export(c, work, target, binary=PINNED):
    outdir = work / f"{target}_{Path(binary).name}"
    rc, out, dt = sh([binary, "compile", c.file, "--model", c.model, *roots_args(c),
                      "--target", str(TARGETS / target), "--output", str(outdir)], work)
    files = list(outdir.rglob("*.lean" if target == "lean_dae" else "*.py")) \
        if outdir.exists() else []
    ok = rc == 0 and bool(files)
    res = {"ok": ok, "seconds": dt}
    if ok and target == "lean_dae":
        res["fn_modules"] = len([f for f in files if "/Fn/" in str(f)])
        main = [f for f in files if "Rumoca" not in f.parts]
        if main:
            res["lean_lines"] = sum(len(f.read_text().splitlines()) for f in main)
    if not ok:
        res["error"] = errors(out)
    return res


def stage_omc(c, work):
    loads = ["loadModel(Modelica); getErrorString();" if f == "MSL" else
             f'loadFile("{f}"); getErrorString();' for f in c.omc]
    model = c.model
    script = "\n".join([*loads, f"checkModel({model});", "getErrorString();"]) + "\n"
    (work / "check.mos").write_text(script)
    rc, out, dt = sh(["omc", "check.mos"], work)
    ok = "completed successfully" in out
    res = {"ok": ok, "seconds": dt}
    if ok:
        m = re.search(r"has (\d+) equation\(s\) and (\d+) variable\(s\)", out)
        if m:
            res["equations"], res["variables"] = int(m.group(1)), int(m.group(2))
    else:
        res["error"] = errors(out)
    return res


def run_candidate(c: Candidate) -> dict:
    work = Path(tempfile.mkdtemp(prefix=f"cov_{re.sub(r'\W', '_', c.id)}_"))
    r = {"candidate": asdict(c), "stages": {}}
    try:
        S = r["stages"]
        S["compile"] = stage_compile(c, work)
        inputs = dae_inputs(work / "dae.json") if S["compile"]["ok"] else []
        r["inputs"] = [f"{n}:{k}{list(d) if d else ''}" for n, k, d in inputs]
        (work / "dae.json").unlink(missing_ok=True)
        S["simulate"] = stage_sim(c, work, inputs) if S["compile"]["ok"] else \
            {"ok": False, "skipped": "compile failed"}
        S["lean"] = stage_export(c, work, "lean_dae")
        S["sympy"] = stage_export(c, work, "sympy_dae")
        S["omc"] = stage_omc(c, work)
        for s in S.values():
            if not s["ok"] and "error" in s:
                s["construct"] = attribute(s["error"])
    finally:
        shutil.rmtree(work, ignore_errors=True)
    return r


def verdict(r) -> str:
    S = r["stages"]
    if S["lean"]["ok"]:
        return "Lean export"
    if S["simulate"]["ok"]:
        return "simulates, no Lean"
    if S["compile"]["ok"]:
        return "compiles only"
    return "rejected"


def write_md(results, path: Path, meta: dict):
    def cell(s):
        if s.get("ok"):
            return "yes"
        if s.get("skipped"):
            return "-"
        return f"no ({s.get('construct', 'other')})"

    L = ["# rumoca coverage on third-party Modelica", "",
         f"Generated by `benchmarks/coverage/run.py` on {meta['date']}. compile/simulate: "
         f"rumoca {meta['rumoca']} (`{meta['rumoca_bin']}`); lean/sympy: the pinned Lean-target "
         f"binary ({meta['pinned_version']}, `{meta['pinned']}`); reference: {meta['omc']} "
         "`checkModel`. Top-level inputs are bound to 0 by a wrapper for the simulate stage.", ""]
    from collections import Counter
    cnt = Counter(verdict(r) for r in results)
    L += [f"**{len(results)} candidates: " + ", ".join(f"{k}: {v}" for k, v in cnt.items())
          + ".** (The current rumoca cannot run the lean_dae target: its target.toml uses the "
          "per-function `each = \"function\"` entry of the dynacert branch.)", "",
          "| model | group | compile | simulate | Lean export (pinned) | sympy export (pinned) | "
          "omc check | first failure |",
          "|---|---|---|---|---|---|---|---|"]
    for r in results:
        c, S = r["candidate"], r["stages"]
        first = next((f"{k}: {S[k]['error'].splitlines()[0][:140]}" for k in
                      ("compile", "simulate", "lean", "sympy") if not S[k]["ok"]
                      and "error" in S[k]), "")
        first = first.replace("|", "\\|")
        L.append(f"| {c['id']} | {c['group']} | {cell(S['compile'])} | {cell(S['simulate'])} | "
                 f"{cell(S['lean'])} | {cell(S['sympy'])} | {cell(S['omc'])} | {first} |")
    L += ["", "## Errors", ""]
    for r in results:
        for k, s in r["stages"].items():
            if not s["ok"] and "error" in s:
                msg = s["error"].replace("\n", "\n    ")
                L.append(f"- **{r['candidate']['id']}** {k} ({s['construct']}):\n\n    {msg}\n")
    path.write_text("\n".join(L) + "\n")


def version(b):
    try:
        return subprocess.run([b, "--version"], capture_output=True, text=True,
                              timeout=30).stdout.strip()
    except OSError:
        return "?"


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("-j", "--jobs", type=int, default=2)
    ap.add_argument("--out", type=Path, default=HERE)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--dynacert1", action="store_true",
                    help="run DynaCert 1's examples instead (results-dynacert1.{json,md})")
    ap.add_argument("--probes", action="store_true",
                    help="run the construct probes instead (results-probes.{json,md})")
    a = ap.parse_args(argv)
    cs = dynacert1_candidates() if a.dynacert1 else probe_candidates() if a.probes \
        else candidates()
    if a.only:
        cs = [c for c in cs if c.id in set(a.only)]
    if a.list:
        for c in cs:
            print(c.id, c.model)
        return 0
    results = []
    with ThreadPoolExecutor(max(1, min(a.jobs, 4))) as ex:
        for r in ex.map(run_candidate, cs):
            S = r["stages"]
            print(f"{r['candidate']['id']:45s} " + " ".join(
                f"{k}={'ok' if s['ok'] else 'FAIL'}" for k, s in S.items()), flush=True)
            results.append(r)
    meta = {"date": time.strftime("%Y-%m-%d"), "rumoca": version(RUMOCA), "rumoca_bin": RUMOCA,
            "pinned": PINNED, "pinned_version": version(PINNED), "omc": version("omc"),
            "msl": str(MSL), "cp_public": str(CP_PUBLIC), "cp_full": str(CP_FULL)}
    a.out.mkdir(parents=True, exist_ok=True)
    stem = "results-dynacert1" if a.dynacert1 else "results-probes" if a.probes else "results"
    (a.out / f"{stem}.json").write_text(json.dumps({"meta": meta, "results": results}, indent=1))
    write_md(results, a.out / f"{stem}.md", meta)
    return 0


if __name__ == "__main__":
    sys.exit(main())
