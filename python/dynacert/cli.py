"""Command line (DynaCert 2.0 spec, "Outputs and project setup"). Details: docs/cli.md.

    dynacert check SPEC.mo      certify every guarantee: run the method portfolio, build what
                                can be built, write the certificate record
    dynacert validate SPEC.mo   Monte Carlo and falsification inside the assumption sets;
                                merge the worst runs into the record's margin intervals
    dynacert report SPEC.mo     the report as one PDF, from the record

Common options: --model NAME (default: the last model in the file), --root DIR (the project,
default: found from SPEC.mo), --out DIR (default <root>/certs/Certs/<Model>), --json, -q,
-I DIR (extra Modelica search directory, repeatable), --stubs (stand-in methods, validator
and spec reader, so the pipeline runs before the real ones exist; marked as stubs everywhere).

Exit codes (DynaCert 1's): 0 ok, 1 failed, 2 not applicable / nothing to work on, 64 usage.
  check     0 every guarantee proved; 1 any not proved (undecided, violated, not built) or a
            method errored; 2 no method applies (all refused, or none registered)
  validate  0 no guarantee violated; 1 a guarantee violated, a built bound exceeded, or the
            validators failed; 2 no validators available or no guarantees
  report    0 PDF written; 1 rendering failed; 2 no record, or the record is stale (use
            --allow-stale to render it anyway, marked stale)
"""

from __future__ import annotations

import argparse
import importlib
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

EXIT_OK, EXIT_FAILED, EXIT_INFEASIBLE, EXIT_USAGE = 0, 1, 2, 64

VERBS = ("check", "validate", "report")


class Unavailable(Exception):
    """A package this verb needs is not in the tree yet (another work package)."""


@dataclass
class Problem:
    """What the front end returns: the Python model (None when only the spec reader ran) and
    the spec."""
    model: object
    spec: object
    reader: str = ""
    raw: object = None          # the front end's own Problem, passed on to validators


def _missing(e: ImportError, *names) -> bool:
    return isinstance(e, ModuleNotFoundError) and e.name in names


# ---- loading ---------------------------------------------------------------------------------

def load_problem(path: Path, model: str | None, stubs: bool, say) -> Problem:
    """dynacert.frontend.load, else dynacert.spec.read.load (spec only), else with --stubs the
    stub reader. A package that exists but fails raises its own error."""
    try:
        frontend = importlib.import_module("dynacert.frontend")
        p = frontend.load(str(path), model=model)
        return Problem(getattr(p, "model", None), p.spec if hasattr(p, "spec") else p,
                       "dynacert.frontend", p)
    except ImportError as e:
        if not _missing(e, "dynacert.frontend"):
            raise
    try:
        read = importlib.import_module("dynacert.spec.read")
        spec = read.load(str(path), model=model)
        say("front end (dynacert.frontend) not available: spec only, no Python model")
        return Problem(None, spec, "dynacert.spec.read")
    except ImportError as e:
        if not _missing(e, "dynacert.spec.read"):
            raise
    if not stubs:
        raise Unavailable("the spec reader is not available yet (dynacert.spec.read, "
                          "package D2); pass --stubs to use the stub reader")
    from .record import stubs as _stubs
    say("spec reader (dynacert.spec.read) not available: using the stub reader")
    return Problem(None, _stubs.read_spec(path, model), "stub")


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
            raise Unavailable("validators are not available yet (dynacert.validate, package "
                              "D4); pass --stubs to use the stub validator") from None
        raise
    if not hasattr(v, "run"):
        raise Unavailable("dynacert.validate has no run() yet (package D4)")
    return v.run, "dynacert.validate"


# ---- paths -----------------------------------------------------------------------------------

def _paths(a):
    from .record import versions
    spec = Path(a.spec).resolve()
    root = Path(a.root).resolve() if a.root else versions.repo_root(spec.parent, spec.parent)
    return spec, root


def _out_dir(a, root: Path, model: str) -> Path:
    return Path(a.out).resolve() if a.out else root / "certs" / "Certs" / model


def _model_name(a, spec: Path) -> str:
    from .record import hashing
    name = a.model or hashing.last_model(spec)
    if not name:
        raise ValueError(f"{spec}: no model found (use --model)")
    return name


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
        kept = "no candidate" if not k else (
            f"kept {T.num(k['bound'])} from {k['method']}" +
            ("" if k["built"] else " (not built)") + (" [stub]" if k["stub"] else ""))
        ev = g["evidence"]
        worst = "" if not ev or ev["worst"] is None else f", worst run {ev['worst']:.4g}" + (
            " [stub]" if ev.get("stub") else "")
        m = g["margin"]
        out.append(f"{g['id']}: {g['verdict']}  margin [{T.fnum(m['lo'])}, {T.fnum(m['hi'])}]"
                   f"  ({kept}{worst})")
    return out


# ---- verbs -----------------------------------------------------------------------------------

def cmd_check(a, say) -> int:
    from . import record
    from .record import check
    spec_path, root = _paths(a)
    prob = load_problem(spec_path, a.model, a.stubs, say)
    spec = prob.spec
    if not Path(spec.source).is_absolute():
        spec.source = str(spec_path)
    methods = portfolio(a.stubs, a.methods.split(",") if a.methods else None, say)
    if not methods:
        print("dynacert: no methods registered yet (dynacert.methods, package D7); pass "
              "--stubs to run the stub portfolio", file=sys.stderr)
        return EXIT_INFEASIBLE
    say(f"{spec.model}: {len(spec.guarantees)} guarantee(s), {len(methods)} method(s), "
        f"policy {a.policy}")
    runs = check.run(prob.model, spec, methods, policy=a.policy, builder=None, say=say)
    out_dir = _out_dir(a, root, spec.model)
    spec_lean = out_dir / "Spec.lean"
    rec = record.new(spec, runs, root=root, policy=a.policy, model=prob.model,
                     reader=prob.reader, spec_lean=spec_lean if spec_lean.is_file() else None,
                     search_dirs=a.path)
    path = record.write(rec, record.path_for(out_dir))
    _emit(a, {"verb": "check", "record": str(path), "record_data": rec},
          [f"record: {path}", *_verdict_lines(rec)])
    if all(r.status in ("refused", "skipped") for r in runs):
        return EXIT_INFEASIBLE
    if rec["guarantees"] and all(g["verdict"] == "proved" for g in rec["guarantees"]) and \
            not any(r.status == "error" for r in runs):
        return EXIT_OK
    return EXIT_FAILED


def cmd_validate(a, say) -> int:
    from . import record
    spec_path, root = _paths(a)
    prob = load_problem(spec_path, a.model, a.stubs, say)
    spec = prob.spec
    if not Path(spec.source).is_absolute():
        spec.source = str(spec_path)
    if not spec.guarantees:
        print(f"dynacert: {spec.model} has no guarantees to validate", file=sys.stderr)
        return EXIT_INFEASIBLE
    run, vname = validators(a.stubs)
    out_dir = _out_dir(a, root, spec.model)
    rpath = record.path_for(out_dir)
    rec = None
    if rpath.is_file():
        rec = record.load(rpath)
        why = record.stale(rec, root, a.path)
        if why:
            say(f"record is stale ({'; '.join(why)}): validating without a kept bound; run "
                f"`dynacert check` again")
            rec = None
    if rec is None:
        rec = record.new(spec, [], root=root, model=prob.model, reader=prob.reader,
                         search_dirs=a.path)
    kept = record.kept_bounds(rec)
    target = prob.raw if (prob.raw is not None and vname != "stub") else spec
    evidence = run(target, kept=kept or None, n=a.n, seed=a.seed)
    rec = record.apply_evidence(rec, evidence, n=a.n, seed=a.seed, stub=(vname == "stub"),
                                root=root)
    path = record.write(rec, rpath)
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
    lines = [f"record: {path}", *_verdict_lines(rec), *[m for _, m in alarms]]
    _emit(a, {"verb": "validate", "record": str(path), "record_data": rec,
              "alarms": [m for _, m in alarms]}, lines)
    if any(built for built, _ in alarms) or any(g["verdict"] == "violated"
                                                 for g in rec["guarantees"]):
        return EXIT_FAILED
    return EXIT_OK


def cmd_report(a, say) -> int:
    from . import record
    from .report import render
    spec_path, root = _paths(a)
    model = _model_name(a, spec_path)
    out_dir = _out_dir(a, root, model)
    rpath = record.path_for(out_dir)
    if not rpath.is_file():
        print(f"dynacert: no record for {model} at {rpath}: run `dynacert check "
              f"{a.spec}` first", file=sys.stderr)
        return EXIT_INFEASIBLE
    rec = record.load(rpath)
    errs = record.check_schema(rec)
    if errs:
        print(f"dynacert: {rpath} does not match the record schema: {errs[0]}",
              file=sys.stderr)
        return EXIT_FAILED
    why = record.stale(rec, root, a.path)
    if why and not a.allow_stale:
        print(f"dynacert: the record for {model} is stale ({'; '.join(why)}): run `dynacert "
              f"check {a.spec}` again, or pass --allow-stale", file=sys.stderr)
        return EXIT_INFEASIBLE
    pdf = Path(a.output).resolve() if a.output else out_dir / "report.pdf"
    try:
        render(rec, out_dir, pdf, stale=why, keep_tex=a.keep_tex)
    except (RuntimeError, OSError) as e:
        print(f"dynacert: report: {e}", file=sys.stderr)
        return EXIT_FAILED
    _emit(a, {"verb": "report", "record": str(rpath), "pdf": str(pdf), "stale": why},
          [f"report: {pdf}"])
    return EXIT_OK


# ---- parser ----------------------------------------------------------------------------------

def parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("spec", metavar="SPEC.mo", help="the spec model's file")
    common.add_argument("--model", help="spec model (default: the last model in the file)")
    common.add_argument("--root", help="project directory (default: found from SPEC.mo)")
    common.add_argument("--out", metavar="DIR",
                        help="certificate directory (default <root>/certs/Certs/<Model>)")
    common.add_argument("-I", "--path", action="append", default=[], metavar="DIR",
                        help="extra Modelica search directory (repeatable)")
    common.add_argument("--stubs", action="store_true",
                        help="stand-in methods, validator and spec reader (marked as stubs)")
    common.add_argument("--json", action="store_true", help="print the result as JSON")
    common.add_argument("-q", "--quiet", action="store_true", help="no progress messages")

    ap = argparse.ArgumentParser(prog="dynacert", description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter,
                                 epilog="Exit codes: 0 ok, 1 failed, 2 not applicable, "
                                        "64 usage. See docs/cli.md.")
    ap.add_argument("--version", action="store_true", help="print the version and exit")
    sub = ap.add_subparsers(dest="verb", metavar="VERB")
    c = sub.add_parser("check", parents=[common], help="certify every guarantee")
    c.add_argument("--policy", choices=["all", "first"], default="all",
                   help="portfolio policy: run all methods and keep the tightest (default), "
                        "or stop once every guarantee is proved")
    c.add_argument("--methods", metavar="A,B", help="run only these methods")
    v = sub.add_parser("validate", parents=[common],
                       help="Monte Carlo and falsification inside the assumption sets")
    v.add_argument("-n", type=int, default=100, help="number of runs (default 100)")
    v.add_argument("--seed", type=int, default=0)
    r = sub.add_parser("report", parents=[common], help="the report as one PDF")
    r.add_argument("-o", "--output", metavar="FILE.pdf",
                   help="where to write it (default <out>/report.pdf)")
    r.add_argument("--allow-stale", action="store_true", help="render a stale record")
    r.add_argument("--keep-tex", action="store_true", help="keep the LaTeX source beside it")
    return ap




def main(argv=None) -> int:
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
    if not Path(a.spec).is_file():
        print(f"dynacert: {a.spec}: no such file", file=sys.stderr)
        return EXIT_USAGE
    say = (lambda *m: None) if (a.quiet or a.json) else (
        lambda *m: print(*m, file=sys.stderr))
    try:
        return {"check": cmd_check, "validate": cmd_validate, "report": cmd_report}[a.verb](
            a, say)
    except Unavailable as e:
        print(f"dynacert: {e}", file=sys.stderr)
        return EXIT_INFEASIBLE
    except (ValueError, OSError, KeyError) as e:
        print(f"dynacert: {type(e).__name__ if isinstance(e, KeyError) else ''}"
              f"{': ' if isinstance(e, KeyError) else ''}{e}", file=sys.stderr)
        return EXIT_FAILED


if __name__ == "__main__":
    sys.exit(main())
