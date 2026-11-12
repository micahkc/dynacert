"""CLI: /usr/bin/python3 -m dynacert.convert <old .mo or dir> <outdir> [--check] [--omc] [--json F]"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from . import check, convert_path, results_json


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="python -m dynacert.convert",
                                 description="Convert DynaCert 1 annotated models to DynaCert 2 "
                                             "plant + envelope + guarantees")
    ap.add_argument("source", type=Path, help="a DynaCert 1 .mo file or a directory of them")
    ap.add_argument("outdir", type=Path)
    ap.add_argument("--check", action="store_true", help="compile each spec through rumoca")
    ap.add_argument("--omc", action="store_true", help="also checkModel each spec with omc")
    ap.add_argument("--json", type=Path, help="write a JSON summary here")
    a = ap.parse_args(argv)
    results = convert_path(a.source, a.outdir)
    bad = 0
    for r in results:
        if not r.ok:
            bad += 1
            print(f"FAIL  {r.model}: {r.error}", flush=True)
            continue
        c = r.conversion
        msg = f"ok    {r.model} -> {r.outdir}"
        if a.check:
            for name in (c.envelope_name, c.guarantees_name):
                r.compile[f"rumoca:{name}"] = check.rumoca_check(r.outdir, name)
            ok = all(v[0] for k, v in r.compile.items() if k.startswith("rumoca"))
            bad += not ok
            msg += "  rumoca " + ("ok" if ok else "FAILED: " + next(
                v[1] for k, v in r.compile.items() if k.startswith("rumoca") and not v[0]))
        if a.omc:
            r.compile["omc"] = check.omc_check(r.outdir, c.guarantees_name, c.plant_file,
                                               c.envelope_name)
            msg += "  omc " + ("ok" if r.compile["omc"][0] else "FAILED: " + r.compile["omc"][1])
        print(msg, flush=True)
    if a.json:
        a.json.write_text(results_json(results))
    print(f"{sum(r.ok for r in results)}/{len(results)} converted", flush=True)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
