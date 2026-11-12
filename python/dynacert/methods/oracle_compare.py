"""Compare the ported searches with DynaCert 1's certificates (the oracle).

For every `../dynacert/certs/Certs/<Model>/certificates.json`, load `(Model, Spec)` with the
legacy adapter from the certificate's own sympy export (`model_sympy.py`; `--export` recompiles
`source.mo` with rumoca instead), run the ported method that produced each certificate, and
compare the bounds per output:

    exact     same rational
    rounding  within 0.1 % (both sides round up to small denominators)
    tighter   the new bound is smaller (beyond rounding)
    looser    the new bound is larger (beyond rounding)
    missing   the method refused or found nothing

    PYTHONPATH=python /usr/bin/python3 -m dynacert.methods.oracle_compare [--only A,B]
        [--skip A,B] [--methods lmi,sector] [--timeout 600] [--json out.jsonl] [--markdown]

Searches run sequentially (the machine is shared). Never runs DynaCert 1's CLI or Lean.
"""

from __future__ import annotations

import argparse
import json
import signal
import sys
import time
from fractions import Fraction
from pathlib import Path

OLD = Path(__file__).resolve().parents[4] / "dynacert"
CERTS = OLD / "certs" / "Certs"
PORTED = ("lmi", "polyhedral", "switched", "sector", "compose")
REL_TOL = 1e-3
# too slow for a routine comparison run (see docs/methods.md)
SLOW: dict[str, str] = {}


class Timeout(Exception):
    pass


def _alarm(signum, frame):
    raise Timeout()


def verdict(old: Fraction, new: Fraction | None) -> str:
    if new is None:
        return "missing"
    if new == old:
        return "exact"
    rel = abs(float(new - old)) / max(abs(float(old)), 1e-300)
    if rel <= REL_TOL:
        return "rounding"
    return "tighter" if new < old else "looser"


def load(d: Path, export: bool):
    from . import legacy

    src = d / "source.mo"
    if not export and (d / "model_sympy.py").exists():
        m, s = legacy.from_sympy(d / "model_sympy.py", str(src))
        if s.guarantees:
            return m, s, "model_sympy.py"
    return (*legacy.load(src, d.name), "rumoca export")


def compare_one(d: Path, methods=PORTED, export=False, timeout=600, log=print) -> list[dict]:
    from . import REGISTRY
    from .common import clear_cache

    idx = json.loads((d / "certificates.json").read_text())
    rows = []
    certs = [c for c in idx["certificates"] if c["method"] in methods]
    if not certs:
        return rows
    try:
        model, spec, how = load(d, export)
    except Exception as e:  # noqa: BLE001
        for c in certs:
            rows.append({"model": d.name, "method": c["method"], "error":
                         f"load: {type(e).__name__}: {str(e)[:200]}"})
        return rows
    for c in certs:
        meth = REGISTRY[c["method"]]
        old = {k: Fraction(v) for k, v in c["bounds"].items()}
        row = {"model": d.name, "method": c["method"], "input": how,
               "old": {k: str(v) for k, v in old.items()}}
        t0 = time.time()
        signal.signal(signal.SIGALRM, _alarm)
        signal.alarm(timeout)
        try:
            ok = meth.applies(model, spec)
            if not ok:
                row["refused"] = ok.reason
                cand = None
            else:
                cand = meth.search(model, spec)
                if cand is None:
                    row["refused"] = getattr(meth, "last_failure", "") or "search found nothing"
        except Timeout:
            cand, row["error"] = None, f"timeout after {timeout} s"
        except Exception as e:  # noqa: BLE001
            cand, row["error"] = None, f"{type(e).__name__}: {str(e)[:300]}"
        finally:
            signal.alarm(0)
        row["seconds"] = round(time.time() - t0, 2)
        new = {} if cand is None else cand.bounds
        row["new"] = {k: str(v) for k, v in new.items()}
        row["verdicts"] = {k: verdict(v, new.get(k)) for k, v in old.items()}
        rows.append(row)
        log(f"{d.name:28s} {c['method']:10s} {row['seconds']:7.1f}s  "
            + ", ".join(f"{k}: {v}" for k, v in row["verdicts"].items())
            + (f"  [{row.get('refused') or row.get('error')}]"
               if row.get("refused") or row.get("error") else ""))
    clear_cache()
    return rows


def overall(row) -> str:
    vs = set(row.get("verdicts", {}).values())
    if row.get("error") and not vs - {"missing"}:
        return "error"
    for v in ("missing", "looser", "tighter", "rounding"):
        if v in vs:
            return v
    return "exact" if vs else "error"


def _short(x: str) -> str:
    f = float(Fraction(x))
    return f"{f:.6g}"


def markdown(rows) -> str:
    out = ["| model | method | old bound | new bound | match? | search time (s) |",
           "|---|---|---|---|---|---|"]
    for r in rows:
        old, new = r.get("old", {}), r.get("new", {})
        ob = "; ".join(f"{k} {_short(v)}" for k, v in old.items())
        nb = "; ".join(f"{k} {_short(new[k])}" for k in old if k in new) or "-"
        m = overall(r)
        why = r.get("refused") or r.get("error")
        if why and m in ("missing", "error"):
            m += f" ({why[:90]})"
        out.append(f"| {r['model']} | {r['method']} | {ob} | {nb} | {m} | "
                   f"{r.get('seconds', '-')} |")
    return "\n".join(out)


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--only", default="")
    ap.add_argument("--skip", default="")
    ap.add_argument("--methods", default=",".join(PORTED))
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--export", action="store_true", help="recompile source.mo with rumoca")
    ap.add_argument("--json", default=None, help="append one JSON line per comparison")
    ap.add_argument("--markdown", action="store_true", help="print the table at the end")
    a = ap.parse_args(argv)
    from . import REGISTRY  # noqa: F401  (registers the methods)

    only = {x for x in a.only.split(",") if x}
    skip = {x for x in a.skip.split(",") if x} | (set(SLOW) - only)
    methods = tuple(x for x in a.methods.split(",") if x)
    rows = []
    for d in sorted(CERTS.iterdir()):
        if not (d / "certificates.json").exists() or (only and d.name not in only) \
                or d.name in skip:
            continue
        rs = compare_one(d, methods, a.export, a.timeout)
        rows += rs
        if a.json:
            with open(a.json, "a") as f:
                for r in rs:
                    f.write(json.dumps(r) + "\n")
    if a.markdown:
        print(markdown(rows))
    bad = [r for r in rows if overall(r) in ("missing", "looser", "error")]
    print(f"\n{len(rows)} comparisons: " + ", ".join(
        f"{k} {sum(overall(r) == k for r in rows)}"
        for k in ("exact", "rounding", "tighter", "looser", "missing", "error")),
        file=sys.stderr)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
