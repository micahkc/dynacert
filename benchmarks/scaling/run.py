#!/usr/bin/env python3
"""Kernel-check scaling benchmark (spec: Kernel-check scaling; evaluation question Q3).

For each member of the synthetic family (``family.py``) this times, with DynaCert 1's code:

* export: rumoca's lean-dae and sympy-dae targets (DynaCert 1's pinned binary);
* search: DynaCert 1's LMI search (``pipeline.lti_search``: SDP plus exact rounding and the
  rational LDLᵀ PSD witnesses), with and without symmetry reduction;
* emit: ``emit_lti.emit_spec`` and ``emit_cert``;
* kernel: ``lean`` on the generated ``Cert.lean`` (elaboration plus kernel check, the
  ``decide +kernel`` side conditions dominate), with peak RSS from ``/usr/bin/time -v``.

DynaCert 1 is used read-only: its Python package is imported from ``../dynacert/python``
(timing records disabled), its ``.lake`` oleans are put on ``LEAN_PATH``, and the model's own
modules are compiled into ``work/`` (gitignored). Every Lean call goes through
``scripts/lean-capped.sh`` (global lock, 8 GB cap). Lock waits are excluded from the times
(``/usr/bin/time`` runs inside the lock).

    /usr/bin/python3 benchmarks/scaling/run.py            # run all pending cases
    /usr/bin/python3 benchmarks/scaling/run.py --plot     # only redraw scaling.png/pdf
    /usr/bin/python3 benchmarks/scaling/run.py --only chain

Results accumulate in ``results.json`` (one record per case, keyed by name); finished cases
are skipped on rerun. A sweep stops at the first case that exceeds the kernel time limit or
the memory cap (recorded as the scaling limit).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]                      # dynacert2
DC1 = ROOT.parent / "dynacert"              # DynaCert 1 (read-only)
WORK = HERE / "work"
RESULTS = HERE / "results.json"
CAPPED = ROOT / "scripts" / "lean-capped.sh"
MEM = "8G"
KERNEL_LIMIT_S = 600          # the scaling limit: a kernel check longer than this
SEARCH_LIMIT_S = 3600
# DynaCert 1's lakefile leanOptions (lake passes these to every module it builds)
LEAN_OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
             "-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.style.header=false",
             "-DmaxSynthPendingDepth=3"]

sys.path.insert(0, str(HERE))
import family  # noqa: E402

# --- the sweeps ----------------------------------------------------------------------------------
# (case name, family call, symmetry flag). Each sweep is ordered by size; it stops at the limit.
SWEEPS = {
    # vertex count 2^k at fixed n = 12 (ring of 6, first k frictions uncertain), no reduction
    "vertices": [(f"ring6-k{k}", ("ring", 6, k), False) for k in range(0, 7)],
    # symmetric family: ring of N with all N frictions uncertain (2^N vertices, dihedral group)
    "ring-sym": [(f"ringN{N}-sym", ("ring", N, N), True) for N in range(3, 9)],
    "ring-nosym": [(f"ringN{N}-nosym", ("ring", N, N), False) for N in range(3, 9)],
    # state dimension n = 2N, one vertex
    "chain": [(f"chain-N{N}", ("chain", N), False) for N in (1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 20, 24, 32)],
}


def _model(spec):
    if spec[0] == "chain":
        return family.chain(spec[1])
    return family.ring(spec[1], spec[2])


# --- DynaCert 1 ----------------------------------------------------------------------------------

def _dc1():
    os.environ["DYNACERT_TIMINGS"] = "0"      # never append to ../dynacert/bench/timings.jsonl
    if str(DC1 / "python") not in sys.path:
        sys.path.insert(0, str(DC1 / "python"))
    from dynacert import emit_lti, model, pipeline, spec  # noqa: F401
    return pipeline, model, spec, emit_lti


def export(mo: Path, name: str, out: Path):
    """rumoca lean-dae + sympy-dae (DynaCert 1's `pipeline.export` without `sync_rumoca`, which
    may add files to ../dynacert/Rumoca; here the prelude is only compared)."""
    pipeline, *_ = _dc1()
    lean_out, py_out = out / "lean", out / "py"
    pipeline.run_rumoca(mo, name, pipeline.DEFAULT_TARGETS / "lean_dae", lean_out)
    pipeline.run_rumoca(mo, name, pipeline.DEFAULT_TARGETS / "sympy_dae", py_out)
    if (lean_out / "Rumoca/Prelude.lean").read_text() != (DC1 / "Rumoca/Prelude.lean").read_text():
        raise RuntimeError("rumoca prelude differs from DynaCert 1's")
    if (lean_out / "Rumoca" / "Fn").exists():
        raise RuntimeError("model uses Modelica functions (not expected in the family)")
    return lean_out / f"{name}.lean", py_out / f"{name}.py"


def _bits(fr) -> int:
    return Fraction(fr).denominator.bit_length()


def witness_stats(cert) -> dict:
    """Size of the PSD witnesses the kernel has to check (where `decide +kernel` time goes)."""
    if hasattr(cert, "witnesses"):
        ws = [w for w in cert.witnesses if w is not None]
    else:
        ws = [(cert.lmi_L, cert.lmi_d)]
    nnz, maxbits, tot = 0, 0, 0
    for L, d in ws:
        for r in L:
            for v in r:
                if v != 0:
                    nnz += 1
                    b = _bits(v)
                    maxbits = max(maxbits, b)
                    tot += b
        for v in d:
            maxbits = max(maxbits, _bits(v))
    pbits = max(_bits(v) for r in cert.P for v in r)
    return {"witness_den_digits_max": int(maxbits * 0.30103) + 1,
            "dc1_emit_would_fail": maxbits * 0.30103 > 4300,   # Python's int->str limit
            "witnesses": len(ws), "witness_nnz": nnz, "witness_den_bits_max": maxbits,
            "witness_den_bits_mean": round(tot / nnz, 1) if nnz else 0, "P_den_bits_max": pbits}


def search_case(name: str, spec, symmetry: bool) -> dict:
    """Generate, export, search, emit; writes work/<name>/src/Certs/<ns>/*.lean."""
    pipeline, model_mod, spec_mod, emit_lti = _dc1()
    # witness denominators pass Python's 4300-digit int->str limit from n ~ 24 (DynaCert 1's
    # emitter then fails with ValueError); lifted here to measure beyond it
    sys.set_int_max_str_digits(0)
    d = WORK / name
    if d.exists():
        shutil.rmtree(d)
    mname, src = _model(spec)
    mo = family.write(d, (mname, src))
    rec = {"case": name, "model": mname, "family": spec[0], "symmetry": symmetry}
    t = time.perf_counter()
    lean_file, py_file = export(mo, mname, d / "export")
    rec["export_s"] = time.perf_counter() - t
    m = model_mod.load(py_file)
    lean_src = lean_file.read_text()
    sp_ = spec_mod.from_model(m)
    t = time.perf_counter()
    pb = pipeline.linear_problem(m, sp_, lean_src)
    rec["problem_s"] = time.perf_counter() - t
    rec["n"] = len(pb.coords)
    rec["m"] = len(pb.dists)
    rec["vertices"] = 1 if pb.vertices is None else len(pb.vertices)
    t = time.perf_counter()
    cert = pipeline.lti_search(pb, symmetry=symmetry)
    rec["search_s"] = time.perf_counter() - t
    if cert is None:
        rec["status"] = "search-failed"
        return rec
    red = getattr(cert, "reduction", None)
    rec["reduced"] = red is not None
    if red is not None:
        rec["group_order"] = None if red.group is None else len(red.group)
        rec["orbits"] = len(red.reps)
    rec["bounds"] = [float(b.bound) for b in cert.boxes]
    rec.update(witness_stats(cert))
    t = time.perf_counter()
    spec_txt = emit_lti.emit_spec(pb)
    cert_txt = emit_lti.emit_cert(pb, cert)
    rec["emit_s"] = time.perf_counter() - t
    out = d / "src" / "Certs" / m.ns
    out.mkdir(parents=True, exist_ok=True)
    (out / "Model.lean").write_text(lean_src)
    (out / "Spec.lean").write_text(spec_txt)
    (out / "Cert.lean").write_text(cert_txt)
    rec["ns"] = m.ns
    rec["cert_bytes"] = len(cert_txt.encode())
    rec["status"] = "searched"
    return rec


# --- Lean ----------------------------------------------------------------------------------------

_LEAN_ENV: dict | None = None


def lean_env() -> dict:
    """LEAN_PATH and the lean binary of DynaCert 1's lake project (read via `lake env`)."""
    global _LEAN_ENV
    if _LEAN_ENV is None:
        cache = WORK / "lean_env.json"
        if cache.exists():
            _LEAN_ENV = json.loads(cache.read_text())
        else:
            r = subprocess.run([str(CAPPED), "-m", "2G", "lake", "env", "sh", "-c",
                                'printf "%s\\n%s\\n" "$LEAN_PATH" "$(command -v lean)"'],
                               cwd=DC1, capture_output=True, text=True, check=True)
            lp, lean = r.stdout.strip().splitlines()[-2:]
            _LEAN_ENV = {"LEAN_PATH": lp, "lean": lean}
            WORK.mkdir(parents=True, exist_ok=True)
            cache.write_text(json.dumps(_LEAN_ENV, indent=1))
    return _LEAN_ENV


_TIME_RE = {
    "wall": re.compile(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (.*)"),
    "rss_kb": re.compile(r"Maximum resident set size \(kbytes\): (\d+)"),
    "user": re.compile(r"User time \(seconds\): ([\d.]+)"),
}


def _wall(s: str) -> float:
    parts = [float(p) for p in s.strip().split(":")]
    v = 0.0
    for p in parts:
        v = v * 60 + p
    return v


def lean_compile(src_root: Path, mod_file: Path, olean_root: Path, timeout_s: int,
                 profile: bool = False, extra: list | None = None) -> dict:
    """`lean -o` one module under the cap; returns wall s, peak RSS, exit status."""
    env_ = lean_env()
    rel = mod_file.relative_to(src_root).with_suffix(".olean")
    olean = olean_root / rel
    olean.parent.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=f"{olean_root}:{env_['LEAN_PATH']}")
    cmd = [str(CAPPED), "-m", MEM, "timeout", str(timeout_s), "/usr/bin/time", "-v",
           env_["lean"], "-R", str(src_root), "-o", str(olean), *LEAN_OPTS]
    if profile:
        cmd += ["-Dprofiler=true", "-Dprofiler.threshold=1000"]
    cmd += extra or []
    cmd.append(str(mod_file))
    t = time.perf_counter()
    r = subprocess.run(cmd, capture_output=True, text=True, env=env)
    outer = time.perf_counter() - t
    out = r.stdout + r.stderr
    rec = {"rc": r.returncode, "outer_s": outer}
    m = _TIME_RE["wall"].search(out)
    if m:
        rec["wall_s"] = _wall(m.group(1))
    m = _TIME_RE["rss_kb"].search(out)
    if m:
        rec["peak_rss_mb"] = int(m.group(1)) / 1024
    if r.returncode != 0:
        errs = [ln for ln in out.splitlines() if "error" in ln]
        rec["error"] = "\n".join(errs[:20]) or out[-2000:]
    if profile:
        rec["profile"] = _profile(out)
    return rec


def _profile(out: str) -> dict:
    """Lean's cumulative profile ("type checking 12.3s", "tactic execution 4s", ...)."""
    prof = {}
    if "cumulative profiling times" not in out:
        return prof
    tail = out.split("cumulative profiling times:", 1)[1]
    for ln in tail.splitlines():
        m = re.match(r"\s+(.+?) ([\d.]+)(ms|s)$", ln)
        if m:
            v = float(m.group(2)) / (1000 if m.group(3) == "ms" else 1)
            prof[m.group(1)] = round(v, 3)
    return prof


def kernel_case(rec: dict) -> dict:
    d = WORK / rec["case"]
    src_root = d / "src"
    olean_root = d / "olean"
    mod_dir = src_root / "Certs" / rec["ns"]
    pre = {}
    for mod in ("Model", "Spec"):
        r = lean_compile(src_root, mod_dir / f"{mod}.lean", olean_root, 1800)
        pre[mod] = r
        if r["rc"] != 0:
            rec["status"] = f"{mod.lower()}-failed"
            rec["lean_" + mod.lower()] = r
            return rec
    rec["model_spec_s"] = sum(p.get("wall_s", p["outer_s"]) for p in pre.values())
    r = lean_compile(src_root, mod_dir / "Cert.lean", olean_root, KERNEL_LIMIT_S + 60,
                     profile=True)
    if r["rc"] != 0 and "maximum number of heartbeats" in r.get("error", ""):
        # DynaCert 1's Cert.lean runs with the default maxHeartbeats (200000); from n = 24 the
        # elaboration of the link lemma `f_apply` (simp over the dense A) exceeds it. Record
        # that, and measure on with the heartbeat limit off (the wall-clock limit still holds).
        rec["dc1_heartbeat_limit"] = {"kernel_s": r.get("wall_s"), "error": r["error"][:500]}
        r = lean_compile(src_root, mod_dir / "Cert.lean", olean_root, KERNEL_LIMIT_S + 60,
                         profile=True, extra=["-DmaxHeartbeats=0"])
        rec["max_heartbeats_off"] = True
    # baseline: the same imports and nothing else (import time and the RSS of the loaded
    # environment, mostly Mathlib's mmapped oleans)
    imports = [ln for ln in (mod_dir / "Cert.lean").read_text().splitlines()
               if ln.startswith("import ")]
    base = mod_dir / "Baseline.lean"
    base.write_text("\n".join(imports) + "\n")
    b = lean_compile(src_root, base, olean_root, 600)
    rec["baseline_s"] = b.get("wall_s")
    rec["baseline_rss_mb"] = b.get("peak_rss_mb")
    rec["kernel_s"] = r.get("wall_s", r["outer_s"])
    rec["kernel_peak_rss_mb"] = r.get("peak_rss_mb")
    rec["kernel_profile"] = r.get("profile", {})
    if r["rc"] == 0:
        rec["status"] = "ok" if rec["kernel_s"] <= KERNEL_LIMIT_S else "over-time"
    elif (r["rc"] in (124, 137, -9) or "out of memory" in r.get("error", "").lower()
          or "peak_rss_mb" not in r):   # no /usr/bin/time report: the capped scope was killed
        rec["status"] = ("limit-time" if r["rc"] == 124 or rec["kernel_s"] >= KERNEL_LIMIT_S
                         else "limit-memory")
        rec["lean_error"] = r.get("error", "")[:2000]
    else:
        rec["status"] = "lean-error"
        rec["lean_error"] = r.get("error", "")[:2000]
    # free disk: oleans of big certs are large
    shutil.rmtree(olean_root, ignore_errors=True)
    return rec


# --- driver --------------------------------------------------------------------------------------

def load_results() -> dict:
    if RESULTS.exists():
        return {r["case"]: r for r in json.loads(RESULTS.read_text())["cases"]}
    return {}


def save_results(res: dict):
    meta = {"kernel_limit_s": KERNEL_LIMIT_S, "memory_cap": MEM,
            "dynacert1_commit": subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=DC1,
                                               capture_output=True, text=True).stdout.strip(),
            "machine": os.uname().nodename}
    RESULTS.write_text(json.dumps({"meta": meta, "cases": list(res.values())}, indent=1))


def run_search_subprocess(name: str, spec, symmetry: bool) -> dict:
    """The search in a child process, so a runaway search is bounded by SEARCH_LIMIT_S."""
    # capped like every heavy run (global lock, memory cap); the timeout runs inside the lock
    cmd = [str(CAPPED), "-m", "4G", "timeout", "-s", "KILL", str(SEARCH_LIMIT_S),
           sys.executable, str(Path(__file__).resolve()), "--search-one", name,
           json.dumps([list(spec), symmetry])]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode in (137, -9):
        return {"case": name, "status": "limit-search (time or 4 GB)", "search_s": SEARCH_LIMIT_S}
    if r.returncode != 0:
        return {"case": name, "status": "search-error", "error": (r.stdout + r.stderr)[-3000:]}
    return json.loads(r.stdout.strip().splitlines()[-1])


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", nargs="*", help="sweeps to run (default: all)")
    ap.add_argument("--plot", action="store_true", help="only redraw the plot")
    ap.add_argument("--redo", nargs="*", default=[], help="cases to rerun")
    ap.add_argument("--search-one", nargs=2, help=argparse.SUPPRESS)
    a = ap.parse_args(argv)
    if a.search_one:
        name, payload = a.search_one
        spec, sym = json.loads(payload)
        print(json.dumps(search_case(name, tuple(spec), sym)))
        return 0
    res = load_results()
    if not a.plot:
        for sweep, cases in SWEEPS.items():
            if a.only and sweep not in a.only:
                continue
            for name, spec, sym in cases:
                if name in res and name not in a.redo and res[name]["status"] not in (
                        "search-error", "lean-error", "model-failed", "spec-failed"):
                    st = res[name]["status"]
                    print(f"[{sweep}] {name}: cached ({st})", flush=True)
                    if st.startswith("limit") or st == "over-time":
                        break
                    continue
                print(f"[{sweep}] {name}: search", flush=True)
                rec = run_search_subprocess(name, spec, sym)
                rec["sweep"] = sweep
                if rec["status"] == "searched":
                    print(f"[{sweep}] {name}: n={rec['n']} V={rec['vertices']} "
                          f"search {rec['search_s']:.1f}s cert {rec['cert_bytes']} B; kernel",
                          flush=True)
                    rec = kernel_case(rec)
                res[name] = rec
                save_results(res)
                print(f"[{sweep}] {name}: {rec['status']} kernel {rec.get('kernel_s')} s "
                      f"rss {rec.get('kernel_peak_rss_mb')} MB", flush=True)
                if rec["status"] not in ("ok",):
                    break   # scaling limit (or failure) reached for this sweep
    import plot
    plot.plot(res, HERE / "scaling")
    return 0


if __name__ == "__main__":
    sys.exit(main())
