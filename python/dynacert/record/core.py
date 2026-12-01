"""The certificate record: one JSON file per guarantee set (spec model).

Built from a check run (`new`), updated by validation (`apply_evidence`), read by the report.
Schema: `schema.json` next to this file; meaning of every field: docs/record.md.

Honesty rules enforced here, not left to callers:
  - a guarantee's margin lower end comes only from a kept bound whose Lean build succeeded,
    so "proved" needs a built theorem; an unbuilt candidate's would-be lower end is kept as
    `unchecked_margin_lo`, which no verdict reads;
  - stub methods and stub validators are marked `stub: true` wherever their numbers appear.
"""

from __future__ import annotations

import dataclasses
import datetime as _dt
import json
from fractions import Fraction
from pathlib import Path

from .. import verdict as _verdict
from ..spec import sets
from . import hashing, versions

SCHEMA_ID = "dynacert.record/1"
SCHEMA_FILE = Path(__file__).with_name("schema.json")
RECORD_NAME = "record.json"
GUARANTEE_KINDS = {"Bound": sets.Bound, "Upper": sets.Upper, "Lower": sets.Lower}


# ---- numbers ---------------------------------------------------------------------------------

def rat(x) -> str | None:
    """Exact rational string "p/q" (or "n"); floats go through their decimal repr."""
    if x is None:
        return None
    if isinstance(x, float):
        x = Fraction(repr(x))
    f = Fraction(x)
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def unrat(s) -> Fraction | None:
    return None if s is None else Fraction(s)


def _jsonable(v):
    if isinstance(v, (Fraction, float, int)) and not isinstance(v, bool):
        return rat(v)
    if isinstance(v, (list, tuple)):
        return [_jsonable(e) for e in v]
    return v


def _now() -> str:
    return _dt.datetime.now().astimezone().isoformat(timespec="seconds")


# ---- spec blocks -----------------------------------------------------------------------------

def _describe(model, target: str) -> str | None:
    if model is None or not hasattr(model, "find"):
        return None
    try:
        v = model.find(target)
    except Exception:  # noqa: BLE001  (an unknown model shape never breaks the record)
        return None
    return getattr(v, "description", None) if v is not None else None


def block(b, model=None) -> dict:
    d = {"kind": type(b).__name__}
    for f in dataclasses.fields(b):
        v = getattr(b, f.name)
        d[f.name] = int(v) if f.name == "order" else _jsonable(v)
    targets = d.get("targets") or ([d["target"]] if "target" in d else [])
    descs = [_describe(model, t) for t in targets]
    if any(descs):
        d["descriptions"] = descs
    return d


def guarantee_obj(g: dict) -> sets.Guarantee:
    """The `sets` guarantee a record entry describes (for verdict arithmetic)."""
    return GUARANTEE_KINDS[g["kind"]](name=g["name"], target=g["target"],
                                      limit=Fraction(g["limit"]), id=g["id"],
                                      tolerance=Fraction(g["tolerance"]))


def tighter(kind: str, a: Fraction, b: Fraction) -> bool:
    """True when bound a is tighter than b (smaller for Bound/Upper, larger for Lower)."""
    return a > b if kind == "Lower" else a < b


# ---- assembly --------------------------------------------------------------------------------

def _tolerance(g) -> Fraction:
    return Fraction(g.tolerance if g.tolerance is not None else _verdict.DEFAULT_TOLERANCE)


def new(spec: sets.Spec, runs, *, root: Path, policy: str = "all", model=None,
        reader: str = "", spec_lean: Path | None = None, search_dirs=(),
        check: str = "kernel") -> dict:
    """A record from a check run. `runs` are `check.MethodRun`s (any object with the same
    attributes)."""
    root = Path(root)
    src = Path(spec.source).resolve()        # readers give it relative to the cwd
    hashes = hashing.source_hashes(src, spec.model, spec.plant_class, root, search_dirs)
    lean_file = Path(spec_lean) if spec_lean else None
    hashes["spec_lean"] = {
        "file": hashing._rel(lean_file, root) if lean_file else None,
        "sha256": hashing.file_sha256(lean_file) if lean_file else None}

    methods, times = [], {}
    for r in runs:
        m = {"name": r.name, "cost": r.cost, "stub": bool(r.stub), "applies": r.applies,
             "status": r.status, "search_seconds": r.search_seconds,
             "kernel_seconds": r.kernel_seconds, "theorem": r.theorem,
             "file": hashing._rel(Path(r.file), root) if r.file else None,
             "notes": list(r.notes)}
        if r.reason:
            m["reason"] = r.reason
        if r.candidate is not None:
            m["bounds"] = {k: rat(v) for k, v in r.candidate.bounds.items()}
        methods.append(m)
        times[r.name] = {"search_seconds": r.search_seconds,
                         "kernel_seconds": r.kernel_seconds}

    guarantees = []
    for g in spec.guarantees:
        kind = type(g).__name__
        cands = []
        for r in runs:
            if r.candidate is None or g.id not in r.candidate.bounds:
                continue
            cands.append({"method": r.name, "bound": rat(r.candidate.bounds[g.id]),
                          "built": r.status == "built", "stub": bool(r.stub)})
        entry = {"id": g.id, "name": g.name, "kind": kind, "target": g.target,
                 "limit": rat(g.limit), "tolerance": rat(_tolerance(g)),
                 "verdict": "undecided", "margin": {"lo": None, "hi": None},
                 "unchecked_margin_lo": None, "kept": None,
                 "built": [c["method"] for c in cands if c["built"]],
                 "candidates": cands, "evidence": None}
        desc = _describe(model, g.target)
        if desc:
            entry["description"] = desc
        guarantees.append(entry)

    built = [r for r in runs if r.status == "built"]
    theorem = {"name": None, "file": None, "built": False}
    if built and len({r.theorem for r in built}) == 1:
        theorem = {"name": built[0].theorem, "file": methods[runs.index(built[0])]["file"],
                   "built": True}
    elif built:
        theorem["note"] = "several methods built; the combined theorem is not generated yet"
    else:
        theorem["note"] = ("no methods ran" if not runs else "stub methods only" if all(
            r.stub for r in runs) else "emit and the Lean build step are not available yet; "
            "the claim generator waits on research items R1, R3, R4")

    theorem["check"] = check
    rec = {
        "schema": SCHEMA_ID, "created": _now(),
        "spec": {"model": spec.model, "source": hashing._rel(src, root), "plant": spec.plant,
                 "plant_class": spec.plant_class, "horizon": rat(spec.horizon),
                 "library_version": spec.library_version or "", **(
                     {"reader": reader} if reader else {})},
        "theorem": theorem,
        "assumptions": [block(a, model) for a in spec.assumptions],
        "guarantees": guarantees, "methods": methods, "hashes": hashes,
        "versions": versions.collect(root, spec.library_version),
        "axioms": {"audited": False, "list": []},
        "times": times, "policy": policy, "validation": None,
    }
    return recompute(rec)


def recompute(rec: dict) -> dict:
    """Kept candidate, margin and verdict per guarantee, from candidates and evidence."""
    for g in rec["guarantees"]:
        kind = g["kind"]
        best = None
        for c in g["candidates"]:            # built beats unbuilt; then tightest
            if best is None or (c["built"], ) > (best["built"], ) or (
                    c["built"] == best["built"] and tighter(kind, Fraction(c["bound"]),
                                                            Fraction(best["bound"]))):
                best = c
        g["kept"] = dict(best) if best else None
        gobj = guarantee_obj(g)
        worst = g["evidence"]["worst"] if g["evidence"] else None
        certified = Fraction(best["bound"]) if best and best["built"] else None
        m = _verdict.margin(gobj, certified, worst)
        g["margin"] = {"lo": m.lo, "hi": m.hi}
        g["verdict"] = m.verdict.value
        if m.verdict is _verdict.Verdict.PROVED:      # how the certificate was checked
            g["verdict"] = _verdict.proved_label(rec["theorem"].get("check"))
        g["unchecked_margin_lo"] = (
            _verdict.margin(gobj, Fraction(best["bound"]), None).lo
            if best and not best["built"] else None)
    return rec


def kept_bounds(rec: dict, *, built_only: bool = False) -> dict[str, Fraction]:
    """Guarantee id -> kept bound, for validators (they compare against the kept bound)."""
    out = {}
    for g in rec["guarantees"]:
        k = g["kept"]
        if k and (k["built"] or not built_only):
            out[g["id"]] = Fraction(k["bound"])
    return out


def apply_evidence(rec: dict, evidence: dict, *, n: int, seed: int, stub: bool = False,
                   root: Path | None = None, note: str = "") -> dict:
    """Merge validator results (guarantee id -> Evidence) into the record."""
    for g in rec["guarantees"]:
        ev = evidence.get(g["id"])
        if ev is None:
            continue
        cx = getattr(ev, "counterexample", None)
        if cx is not None and root is not None:
            cx = hashing._rel(Path(cx), root)
        worst = getattr(ev, "worst", None)
        g["evidence"] = {"worst": None if worst is None else float(worst),
                         "runs": getattr(ev, "runs", None),
                         "method": getattr(ev, "method", None),
                         "counterexample": None if cx is None else str(cx),
                         **({"stub": True} if stub or getattr(ev, "stub", False) else {})}
    rec["validation"] = {"ran": True, "n": int(n), "seed": int(seed),
                         **({"stub": True} if stub else {}), **({"note": note} if note else {})}
    rec["updated"] = _now()
    return recompute(rec)


# ---- files -----------------------------------------------------------------------------------

def path_for(out_dir: Path) -> Path:
    return Path(out_dir) / RECORD_NAME


def write(rec: dict, path: Path) -> Path:
    errs = check_schema(rec)
    if errs:
        raise ValueError("record does not match schema.json: " + "; ".join(errs[:5]))
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(rec, indent=1) + "\n")
    tmp.replace(path)
    return path


def load(path: Path) -> dict:
    return json.loads(Path(path).read_text())


def stale(rec: dict, root: Path, search_dirs=()) -> list[str]:
    """Why the record no longer describes the sources ([] when current)."""
    root = Path(root)
    src = root / rec["spec"]["source"]           # absolute when outside the root
    if not src.is_file():
        return [f"spec source {rec['spec']['source']} is missing"]
    now = hashing.source_hashes(src, rec["spec"]["model"], rec["spec"]["plant_class"], root,
                                search_dirs)
    out = []
    for key, what in (("plant", "plant"), ("spec", "spec")):
        old, new_ = rec["hashes"][key]["sha256"], now[key]["sha256"]
        if old is None or new_ is None:
            out.append(f"{what} hash unknown ({now[key].get('error', 'not recorded')})")
        elif old != new_:
            out.append(f"{what} source changed ({', '.join(now[key]['files'])})")
    return out


# ---- schema check ----------------------------------------------------------------------------

def schema() -> dict:
    return json.loads(SCHEMA_FILE.read_text())


def check_schema(rec: dict) -> list[str]:
    """Schema violations ([] when valid): `jsonschema` when installed, else a small validator
    covering the keywords schema.json uses."""
    sch = schema()
    try:
        import jsonschema
    except ImportError:
        return _validate(rec, sch, sch, "$")
    v = jsonschema.Draft202012Validator(sch)
    return [f"{'/'.join(map(str, e.absolute_path)) or '$'}: {e.message}"
            for e in sorted(v.iter_errors(rec), key=lambda e: list(map(str, e.path)))]


_TYPES = {"object": dict, "array": list, "string": str, "boolean": bool, "null": type(None)}


def _is(v, t) -> bool:
    if t == "integer":
        return isinstance(v, int) and not isinstance(v, bool)
    if t == "number":
        return isinstance(v, (int, float)) and not isinstance(v, bool)
    return isinstance(v, _TYPES[t])


def _validate(v, s, root, at) -> list[str]:
    import re
    if "$ref" in s:
        node = root
        for part in s["$ref"].lstrip("#/").split("/"):
            node = node[part]
        return _validate(v, node, root, at)
    errs = []
    if "oneOf" in s:
        ok = [sub for sub in s["oneOf"] if not _validate(v, sub, root, at)]
        if len(ok) != 1:
            errs.append(f"{at}: matches {len(ok)} of oneOf")
        return errs
    if "type" in s:
        ts = s["type"] if isinstance(s["type"], list) else [s["type"]]
        if not any(_is(v, t) for t in ts):
            return [f"{at}: expected {s['type']}"]
    if "const" in s and v != s["const"]:
        errs.append(f"{at}: expected {s['const']!r}")
    if "enum" in s and v not in s["enum"]:
        errs.append(f"{at}: {v!r} not in {s['enum']}")
    if "pattern" in s and isinstance(v, str) and not re.search(s["pattern"], v):
        errs.append(f"{at}: {v!r} does not match {s['pattern']}")
    if isinstance(v, dict):
        for k in s.get("required", []):
            if k not in v:
                errs.append(f"{at}: missing {k}")
        props = s.get("properties", {})
        extra = s.get("additionalProperties", True)
        for k, val in v.items():
            if k in props:
                errs += _validate(val, props[k], root, f"{at}/{k}")
            elif extra is False:
                errs.append(f"{at}: unexpected {k}")
            elif isinstance(extra, dict):
                errs += _validate(val, extra, root, f"{at}/{k}")
    if isinstance(v, list) and "items" in s:
        for i, e in enumerate(v):
            errs += _validate(e, s["items"], root, f"{at}/{i}")
    return errs
