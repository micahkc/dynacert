#!/usr/bin/env python3
"""ARCH-COMP AFF comparison (evaluation question Q4): each benchmark in CORA and JuliaReach,
and DynaCert 1's LMI bound where it applies; results in results.json and results.md.

    /usr/bin/python3 benchmarks/arch/run.py                 # everything
    /usr/bin/python3 benchmarks/arch/run.py --tools cora    # one tool (cora, jr, dynacert)
    /usr/bin/python3 benchmarks/arch/run.py --only BLDF01 HEAT01

Steps: ``fetch.py`` must have run (tools/CORA, models/*.xml; the Julia env in tools/jl). Each
benchmark's model is read back from its SpaceEx XML (``spaceex.parse_xml``), written as
work/<name>.json, and handed to one MATLAB batch (``cora_run.m``) and one Julia run
(``jr_run.jl``), so the tool startup is paid once. Tool times are the reach call only (CORA
tic/toc; JuliaReach the second, warm solve). DynaCert's bound is the infinite-horizon peak
bound of the invariant ellipsoid (DynaCert 1 ``methods/lti``), computed in a child process
with a timeout; for the DynaCert 1 models it is the kernel-checked bound from the certificate
sidecar, and the search is rerun only for its time.

What is compared: the tools bound the output over [0, T]; DynaCert bounds it for all t >= 0
(and over every input signal in the box, time-varying). A DynaCert bound can only be larger.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import benchmarks as bm  # noqa: E402

WORK = HERE / "work"
MATLAB = "/usr/local/bin/matlab"
JULIA = str(Path.home() / ".juliaup" / "bin" / "julia")
TOOL_TIMEOUT_S = 1800
TOOL_MEM = "6G"
# every tool run goes through scripts/lean-capped.sh: the machine-wide lock (one heavy job at a
# time across agents) and a memory cap. An OOM-killed run is recorded, never retried larger.
CAP = [str(HERE.parents[1] / "scripts" / "lean-capped.sh"), "-m", TOOL_MEM]
DYNACERT_TIMEOUT_S = 1200


def _timed_out(log: str) -> bool:
    m = re.search(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)", log)
    if not m:
        return False
    secs = 0.0
    for p in m.group(1).split(":"):
        secs = secs * 60 + float(p)
    return secs >= TOOL_TIMEOUT_S - 5


def run_cora(names: list[str]) -> dict:
    """One capped MATLAB run per benchmark (an OOM kill loses only that benchmark)."""
    out = {}
    logs = []
    for n in names:
        b = json.loads((WORK / f"{n}.json").read_text())
        res_p = WORK / f"{n}.cora.json"
        res_p.unlink(missing_ok=True)
        if b["cora"].get("alg") == "skip":
            out[n] = {"tool": "CORA", "status": "skipped", "reason": b["cora"]["reason"]}
            continue
        expr = (f"cd('{HERE}'); cora_run('{HERE / 'tools' / 'CORA'}', '{WORK}', "
                f"{{'{WORK / (n + '.json')}'}})")
        t = time.perf_counter()
        try:
            r = subprocess.run([*CAP, "timeout", "-s", "KILL", str(TOOL_TIMEOUT_S),
                                "/usr/bin/time", "-v", MATLAB, "-batch", expr],
                               capture_output=True, text=True)
            log, rc = r.stdout + r.stderr, r.returncode
        except subprocess.TimeoutExpired as e:   # not reached: the timeout runs in the lock
            log, rc = f"timeout after {TOOL_TIMEOUT_S} s\n{e.stdout or ''}", 124
        logs.append(f"== {n} (rc {rc})\n{log}")
        res = _read(res_p, "CORA")
        if not res_p.exists():
            res["status"] = (f"timeout ({TOOL_TIMEOUT_S} s)" if rc == 124 or _timed_out(log) else
                             f"out of memory at {TOOL_MEM}" if rc in (137, -9) or
                             "signal 9" in log else f"crash (rc {rc})")
        m = re.search(r"Maximum resident set size \(kbytes\): (\d+)", log)
        if m:
            res["peak_rss_mb"] = int(m.group(1)) / 1024
        out[n] = res
        print(f"cora {n}: {res['status']} {time.perf_counter() - t:.0f} s", flush=True)
    (WORK / "cora.log").write_text("\n".join(logs))
    return out


def run_jr(names: list[str]) -> dict:
    for n in names:
        (WORK / f"{n}.jr.json").unlink(missing_ok=True)
    cmd = [*CAP, "timeout", "-s", "KILL", str(TOOL_TIMEOUT_S), JULIA, f"--project={HERE / 'tools' / 'jl'}", str(HERE / "jr_run.jl"),
           str(WORK)] + [str(WORK / f"{n}.json") for n in names]
    t = time.perf_counter()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=TOOL_TIMEOUT_S,
                           env=dict(os.environ, JULIA_NUM_THREADS="1"))
        log = r.stdout + r.stderr
    except subprocess.TimeoutExpired as e:
        log = f"timeout after {TOOL_TIMEOUT_S} s\n{e.stdout or ''}"
    (WORK / "jr.log").write_text(log)
    print(f"juliareach: batch {time.perf_counter() - t:.0f} s", flush=True)
    return {n: _read(WORK / f"{n}.jr.json", "JuliaReach") for n in names}


def _read(p: Path, tool: str) -> dict:
    if p.exists():
        return json.loads(p.read_text())
    return {"tool": tool, "status": "no-result (timeout or crash; see work/*.log)"}


def dynacert_one(name: str, float_only: bool = False) -> dict:
    b = next(x for x in bm.all_benches() if x.name == name)
    import dc1
    if float_only:
        return dc1.float_bound(b.model, b.output)
    r = dc1.lmi_bound(b.model, b.output)
    if b.source == "DynaCert 1":
        r["searched_bound"] = r.get("sup")
        r["certified"] = b.dynacert["certified"]
        r["theorem"] = b.dynacert["theorem"]
    return r


def _child(args: list[str], timeout: int) -> dict:
    try:
        r = subprocess.run([*CAP, "timeout", "-s", "KILL", str(timeout), sys.executable,
                            str(Path(__file__).resolve()), *args], capture_output=True, text=True)
        if r.returncode == 137:
            return {"status": f"timeout ({timeout} s) or out of memory at {TOOL_MEM}",
                    "search_s": timeout}
        return json.loads(r.stdout.strip().splitlines()[-1]) if r.returncode == 0 else {
            "status": "error", "error": (r.stdout + r.stderr)[-2000:]}
    except subprocess.TimeoutExpired:
        return {"status": f"timeout ({timeout} s)", "search_s": timeout}


def run_dynacert(names: list[str]) -> dict:
    out = {}
    for n in names:
        b = next(x for x in bm.all_benches() if x.name == n)
        if b.dynacert.get("constant_input_equivalent") and "BLDF01" in out:
            # constant input is a special case of the time-varying one; same problem
            out[n] = dict(out["BLDF01"], note="same LMI problem as BLDF01")
            continue
        t = time.perf_counter()
        res = _child(["--dynacert-one", n], DYNACERT_TIMEOUT_S)
        if res.get("status") != "ok" and b.source != "DynaCert 1":
            fl = _child(["--dynacert-one", n, "--float-only"], DYNACERT_TIMEOUT_S)
            res["float"] = fl
        res["tool"] = "DynaCert"
        out[n] = res
        print(f"dynacert {n}: {res['status']} {time.perf_counter() - t:.0f} s", flush=True)
    return out


def _bound_of(b: bm.Bench, r: dict):
    """The compared number: sup of the quantity (sup y, or sup |y|)."""
    if r.get("tool") == "DynaCert":
        if r.get("status") != "ok":
            return None
        if "certified" in r:
            return r["certified"]
        return max(abs(r["sup"]), abs(r["inf"])) if b.quantity == "maxabs" else r["sup"]
    return r.get("bound") if r.get("status") == "ok" else None


def write_tables(benches, res):
    rows = []
    for b in benches:
        r = res.get(b.name, {})
        row = {"name": b.name, "source": b.source, "n": b.model.n, "inputs": b.model.B.shape[1],
               "params": len(b.model.params), "T": b.model.T, "quantity": b.quantity,
               "output": b.model.outputs[b.output] if b.model.outputs else "", "spec": b.spec}
        for tool in ("cora", "jr", "dynacert"):
            if tool in r:
                row[tool] = r[tool]
                row[f"{tool}_bound"] = _bound_of(b, r[tool])
                row[f"{tool}_time_s"] = r[tool].get("time_s", r[tool].get("search_s"))
        rows.append(row)
    meta = {"generated": time.strftime("%Y-%m-%d %H:%M"), "machine": os.uname().nodename,
            "cora": "CORA " + bm_cora_version(), "julia": jr_version(res)}
    (HERE / "results.json").write_text(json.dumps({"meta": meta, "benchmarks": rows}, indent=1))
    L = ["# ARCH-COMP AFF comparison: CORA, JuliaReach, DynaCert",
         "",
         f"Generated by `benchmarks/arch/run.py` on {meta['generated']} ({meta['machine']}); "
         f"{meta['cora']}, {meta['julia']}. See `docs/benchmarks.md`.",
         "",
         "Bound: sup of the quantity over [0, T] (CORA, JuliaReach) and over all t >= 0 "
         "(DynaCert, invariant ellipsoid). Time: reach call (CORA), warm solve (JuliaReach), "
         "LMI search with exact rounding (DynaCert, no Lean; for DynaCert 1 models the bound "
         "is the kernel-checked certificate's).",
         "",
         "| benchmark | n | m | T | quantity | CORA bound | CORA s | JuliaReach bound | JR s | "
         "DynaCert bound | DynaCert s | spec |",
         "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    fmt = lambda v: "-" if v is None else f"{v:.4g}"  # noqa: E731
    for row in rows:
        q = {"max": f"sup {row['output']}", "maxabs": f"sup abs({row['output']})"}[row["quantity"]]
        cells = []
        for tool in ("cora", "jr", "dynacert"):
            r = row.get(tool, {})
            bnd = row.get(f"{tool}_bound")
            fl = r.get("float", {}) if r else {}
            if bnd is None and fl.get("status") == "ok":
                fb = max(abs(fl["sup"]), abs(fl["inf"])) if row["quantity"] == "maxabs" else fl["sup"]
                row["dynacert_float_bound"] = fb
                cells.append(f"{r.get('status', '')[:20]}; float SDP only: {fmt(fb)}")
                cells.append(f"({fmt(fl['search_s'])})")
                continue
            cells.append(fmt(bnd) if bnd is not None else (r.get("status", "-") if r else "-")[:40])
            cells.append(fmt(row.get(f"{tool}_time_s")) if bnd is not None else "")
        L.append(f"| {row['name']} | {row['n']} | {row['inputs']} | {row['T']:g} | {q} | "
                 + " | ".join(cells) + f" | {row['spec']} |")
    notes = []
    for row in rows:
        for tool in ("cora", "jr", "dynacert"):
            r = row.get(tool, {})
            if r and r.get("status") not in (None, "ok"):
                msg = (r.get("reason") or r.get("error") or r.get("status")).splitlines()
                notes.append(f"- {row['name']} / {tool}: {msg[0][:200] if msg else ''}")
    if notes:
        L += ["", "Failures and non-applicable cases:", ""] + notes
    (HERE / "results.md").write_text("\n".join(L) + "\n")


def bm_cora_version() -> str:
    for p in WORK.glob("*.cora.json"):
        v = json.loads(p.read_text()).get("cora")
        if v:
            return str(v)
    return bm_cora_tag()


def bm_cora_tag() -> str:
    import fetch
    return fetch.CORA_TAG


def jr_version(res) -> str:
    for r in res.values():
        v = r.get("jr", {}).get("versions")
        if v:
            return f"Julia {v['julia']}, ReachabilityAnalysis {v['ReachabilityAnalysis']}"
    return "JuliaReach"


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--tools", nargs="*", default=["cora", "jr", "dynacert"])
    ap.add_argument("--no-dc1", action="store_true", help="skip the DynaCert 1 models")
    ap.add_argument("--dynacert-one", help=argparse.SUPPRESS)
    ap.add_argument("--float-only", action="store_true", help=argparse.SUPPRESS)
    a = ap.parse_args(argv)
    if a.dynacert_one:
        print(json.dumps(dynacert_one(a.dynacert_one, a.float_only)))
        return 0
    WORK.mkdir(exist_ok=True)
    benches = bm.all_benches(include_dc1=not a.no_dc1)
    sel = [b for b in benches if not a.only or b.name in a.only]
    for b in sel:
        bm.write_json(b, WORK / f"{b.name}.json")
    names = [b.name for b in sel]
    prev = HERE / "results.json"
    res = {}
    if prev.exists():   # keep other tools' / benchmarks' earlier results
        for row in json.loads(prev.read_text())["benchmarks"]:
            res[row["name"]] = {t: row[t] for t in ("cora", "jr", "dynacert") if t in row}
    for tool, fn in (("cora", run_cora), ("jr", run_jr), ("dynacert", run_dynacert)):
        if tool in a.tools:
            for n, r in fn(names).items():
                res.setdefault(n, {})[tool] = r
    write_tables(benches, res)
    print((HERE / "results.md").read_text())
    return 0


if __name__ == "__main__":
    sys.exit(main())
