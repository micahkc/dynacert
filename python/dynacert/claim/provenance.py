"""Which components of a spec model are DynaCert blocks: recognition by class provenance.

Decision 5: a spec block is recognized by the class it is an instance of, never by an
annotation. rumoca's provenance export (`Model.provenance()`, docs/rumoca-dynacert-v2.md)
gives one record per class-typed component instance: `class_name` (the class instantiated,
fully qualified), `class_file`, `top_package`, `extends`, `redeclared`, `redeclare_modifiers`,
`class_overrides`, `modified_class`, the `modifiers` written on the declaration and the
effective `parameters`.

A record is a block exactly when `class_name` is one of `CLASSES` (the classes of the DynaCert
library package `modelica/DynaCert`) and the class is used as it is (R4):

* `modified_class` false: not extended, redeclared, overridden;
* every modifier names a parameter of the block (internals are `final`, so rumoca rejects
  modifying them already);
* the class comes from the DynaCert library package (`top_package` DynaCert, `class_file`
  inside the library directory).

A component whose class *extends* a DynaCert block (or is a redeclared/modified one) is
rejected with a message, never silently ignored.

`recognize(compiled) -> [Instance]` is the only entry point; `dynacert.spec.read.recognize`
delegates here.
"""

from __future__ import annotations

import os
import re
from dataclasses import dataclass
from pathlib import Path

#: Which recognizer produced the instances (written into the record's `spec.reader`).
RECOGNIZER = "rumoca provenance"

REPO = Path(__file__).resolve().parents[3]
LIBRARY_DIR = Path(os.environ.get("DYNACERT_LIBRARY", REPO / "modelica" / "DynaCert"))

# library class -> (block kind, interface variable)
CLASSES = {
    "DynaCert.Assume.Interval": ("Assume.Interval", "value"),
    "DynaCert.Assume.VaryingInterval": ("Assume.VaryingInterval", "y"),
    "DynaCert.Assume.Box": ("Assume.Box", "value"),
    "DynaCert.Assume.PeakBounded": ("Assume.PeakBounded", "y"),
    "DynaCert.Assume.BallBounded": ("Assume.BallBounded", "y"),
    "DynaCert.Assume.Reference": ("Assume.Reference", "y"),
    "DynaCert.Assume.ReferenceEnvelope": ("Assume.ReferenceEnvelope", "u"),
    "DynaCert.Guarantee.Bound": ("Guarantee.Bound", "u"),
    "DynaCert.Guarantee.Upper": ("Guarantee.Upper", "u"),
    "DynaCert.Guarantee.Lower": ("Guarantee.Lower", "u"),
    "DynaCert.Horizon": ("Horizon", "value"),
}
BLOCK_PREFIXES = ("DynaCert.Assume.", "DynaCert.Guarantee.")


def _spec_error(msg):
    from ..spec.read import SpecError
    return SpecError(msg)


def library_version(c) -> str:
    for f in c.dae["source_map"]["files"]:
        if re.match(r"\s*(?:within\s*;\s*)?package\s+DynaCert\b", f[2]):
            m = re.search(r'annotation\s*\(\s*version\s*=\s*"([^"]*)"', f[2])
            if m:
                return m.group(1)
    return ""


def _is_block_class(name: str) -> bool:
    return name.startswith(BLOCK_PREFIXES) or name == "DynaCert.Horizon"


def _in_library(rec: dict, c) -> bool:
    if rec.get("top_package") != "DynaCert":
        return False
    f = Path(rec.get("class_file") or "")
    if not f.is_absolute():
        f = (Path.cwd() / f)
    try:
        f.resolve().relative_to(LIBRARY_DIR.resolve())
        return True
    except ValueError:
        return False


def records(c) -> list[dict]:
    if c.provenance is None:
        raise _spec_error("rumoca's class provenance is not available (a rumoca binding without "
                          "Model.provenance()); DynaCert 2 needs rumoca's dynacert-v2 build, "
                          "see docs/rumoca-dynacert-v2.md")
    return list(c.provenance)


def component_classes(c) -> dict[str, str]:
    """{block instance path: library class}, with R4 enforced on every record."""
    out = {}
    for rec in records(c):
        path, cls = rec["path"], rec["class_name"]
        bases = [b for b in rec.get("extends", []) if _is_block_class(b)]
        if not _is_block_class(cls):
            if bases or _is_block_class(rec.get("declared_class", "")):
                raise _spec_error(
                    f"{path}: an instance of {cls}, which extends or replaces the DynaCert "
                    f"block {(bases or [rec.get('declared_class')])[0]}. A spec uses the "
                    "DynaCert blocks as they are, modifying parameters only; extending or "
                    "aliasing a block is not allowed (R4)")
            continue
        if cls not in CLASSES:
            raise _spec_error(f"{path}: {cls} is not a DynaCert block")
        why = [k for k in ("redeclared", "redeclare_modifiers", "class_overrides") if rec.get(k)]
        if rec.get("extends"):
            why.append(f"extends {', '.join(rec['extends'])}")
        if why or rec.get("modified_class"):
            raise _spec_error(f"{path}: {cls} is modified ({'; '.join(why) or 'modified class'}); "
                              "a spec may modify the parameters of a DynaCert block only, not "
                              "extend, redeclare or override it (R4)")
        if not _in_library(rec, c):
            raise _spec_error(f"{path}: {cls} does not come from the DynaCert library package "
                              f"({rec.get('class_file')}); use modelica/DynaCert")
        params = {p["name"] for p in rec.get("parameters", [])}
        for m in rec.get("modifiers", []):
            if m.get("redeclare"):
                raise _spec_error(f"{path}: redeclares {m['name']}; a spec may modify the "
                                  f"parameters of {cls} only (R4)")
            if m["name"].split(".")[0].split("(")[0] not in params:
                raise _spec_error(f"{path}: modifies {m['name']}, which is not a parameter of "
                                  f"{cls} (parameters: {', '.join(sorted(params))}) (R4)")
        if "." in re.sub(r"\[[^\]]*\]", "", path):
            raise _spec_error(f"{path}: DynaCert blocks inside a component are not supported "
                              "yet; declare them in the spec model itself")
        out[path] = cls
    return out


@dataclass
class Instance:
    name: str                   # flat instance name: `c`, `d[2]`
    kind: str                   # "Assume.Interval", ...
    version: str
    marker: str                 # flat name of the interface variable
    cls: str = ""               # the library class

    @property
    def base(self) -> str:
        return re.sub(r"\[[^\]]*\]$", "", self.name)

    @property
    def index(self) -> int | None:
        m = re.search(r"\[(\d+)\]$", self.name)
        return int(m.group(1)) if m else None


def recognize(c) -> list[Instance]:
    """Every DynaCert block instance of the compiled spec model, checked against R4."""
    version = library_version(c)
    out = []
    names = {v["name"] for v in c.dae["storage"]["variables"]}
    for inst, cls in component_classes(c).items():
        kind, marker = CLASSES[cls]
        i = Instance(inst, kind, version, f"{inst}.{marker}", cls)
        if not any(n == i.marker or n.startswith(i.marker + "[") for n in names):
            raise _spec_error(f"{i.name}: {cls} without its interface variable {i.marker}")
        out.append(i)
    return out


def plant_record(c, plant: str) -> dict | None:
    """The provenance record of the plant instance (its `modifiers`: what the spec changes)."""
    return next((r for r in records(c) if r["path"] == plant), None)


def plant_file_classes(path) -> set[str]:
    """Top-level class names defined in a .mo file (to check the plant file)."""
    from ..record.hashing import classes_in
    cs = classes_in(Path(path))
    return {c.name for c in cs if not any(o.start < c.start and c.end <= o.end
                                          for o in cs if o is not c)}
