"""Read a DynaCert 1 annotated model: flattened variables and their `__Dynacert` annotations.

DynaCert 1 read its annotations from rumoca's flattened DAE (`dynacert/spec.py`,
`from_model`), so a `certify` written inside a sub-model applies to every instance of it
(`z1.T`, `z2.T`, ...) and a `disturbance` / `reference` on an input that an enclosing model
binds no longer applies. This module reproduces that reading exactly: it renders the
flattened variables with a small raw template (`templates/dc1_vars.jinja`) through DynaCert 1's
pinned rumoca, then applies the same rules as `dynacert/spec.py` (the authoritative parser).
Nothing here is trusted; the DynaCert 2 claim comes from the generated spec model alone.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

VENDOR = "__Dynacert"
TEMPLATE = Path(__file__).with_name("templates") / "dc1_vars.jinja"
PINNED = Path("/home/micah/Research/development/rumoca/lean_target/rumoca-dynacert-pinned")
MODELICA_MODELS = Path("/home/micah/Research/development/modelica_models")  # LieGroups


def reader_binary() -> str:
    """The rumoca that renders DynaCert 1's template context (`vendor_annotations`)."""
    b = os.environ.get("DYNACERT_RUMOCA")
    if b:
        return b
    if PINNED.exists():
        return str(PINNED)
    b = shutil.which("rumoca")
    if not b:
        raise RuntimeError("rumoca not found (set DYNACERT_RUMOCA to DynaCert 1's pinned binary)")
    return b


def needs_libraries(text: str) -> bool:
    """Whether a source uses the LieGroups library (only then is it put on MODELICAPATH: its
    `RigidBody` package would clash with models that define their own `RigidBody`)."""
    return "LieGroups." in text


def modelica_path_env(libraries: bool = False) -> dict:
    env = dict(os.environ)
    if not libraries:
        return env
    mp = [p for p in env.get("MODELICAPATH", "").split(":") if p]
    if MODELICA_MODELS.exists() and str(MODELICA_MODELS) not in mp:
        mp.append(str(MODELICA_MODELS))
    env["MODELICAPATH"] = ":".join(mp)
    return env


# ---- numbers ---------------------------------------------------------------------------

def num(x) -> Fraction:
    if isinstance(x, bool):
        raise ValueError("expected a number")
    if isinstance(x, (int, Fraction)):
        return Fraction(x)
    if isinstance(x, float):
        return Fraction(repr(x))  # exact decimal reading, as DynaCert 1 does
    return Fraction(str(x))


def numv(x):
    if isinstance(x, (list, tuple)):
        return [numv(v) for v in x]
    return num(x)


# ---- the DynaCert 1 spec (mirrors dynacert/spec.py) -------------------------------------

@dataclass
class Var:
    name: str
    role: str
    dims: list
    fixed: object
    start: list | None
    binding: list | None
    ann: dict

    @property
    def size(self) -> int:
        n = 1
        for d in self.dims:
            n *= int(d)
        return n


@dataclass
class Disturbance:
    name: str
    bound: object            # Fraction or list of Fraction (per component)
    norm: str | None = None  # "2": Euclidean ball


@dataclass
class Uncertain:
    name: str
    lo: object
    hi: object


@dataclass
class Reference:
    name: str
    derivative: str | None
    start: object = None
    extra: dict = field(default_factory=dict)  # keys spec.py ignores (e.g. min/max)


@dataclass
class InitialBox:
    name: str
    lo: object
    hi: object


@dataclass
class DC1Spec:
    disturbances: list[Disturbance] = field(default_factory=list)
    certify: list[str] = field(default_factory=list)
    uncertain: list[Uncertain] = field(default_factory=list)
    references: list[Reference] = field(default_factory=list)
    initial: list[InitialBox] = field(default_factory=list)
    method: str | None = None
    horizon: Fraction | None = None
    # annotations DynaCert 1's spec does not read (method hints, ignored keys); each entry is
    # (variable or "<model>", key, value)
    hints: list[tuple[str, str, object]] = field(default_factory=list)
    # annotations dropped by DynaCert 1 because the variable is not a free input
    inactive: list[tuple[str, str]] = field(default_factory=list)


@dataclass
class DC1Model:
    file: Path
    name: str                 # class name, possibly dotted (Package.Model)
    variables: list[Var]
    annotations: dict
    spec: DC1Spec

    def var(self, name: str) -> Var:
        for v in self.variables:
            if v.name == name:
                return v
        raise KeyError(name)


def _ann(attrs) -> dict:
    if not attrs:
        return {}
    for k, v in attrs.items():
        if k.lower() == VENDOR.lower():
            return v if isinstance(v, dict) else {}
    return {}


KNOWN_VAR_KEYS = {"disturbance", "certify", "uncertain", "initialSet", "initial", "reference"}
KNOWN_MODEL_KEYS = {"method", "horizon"}


def spec_from(variables: list[Var], model_ann: dict) -> DC1Spec:
    sp = DC1Spec()
    for v in variables:
        a = dict(v.ann)
        if not a:
            continue
        if v.role != "input":
            for k in ("disturbance", "reference"):
                if k in a:
                    sp.inactive.append((v.name, k))
            a = {k: val for k, val in a.items() if k not in ("disturbance", "reference")}
        for k, val in a.items():
            if k not in KNOWN_VAR_KEYS:
                sp.hints.append((v.name, k, val))
        if "disturbance" in a:
            d = a["disturbance"]
            if not isinstance(d, dict) or "bound" not in d:
                raise ValueError(f"{v.name}: disturbance(bound = ...) is required")
            norm = d.get("norm")
            norm = None if norm is None else str(norm).strip().strip('"')
            if norm not in (None, "2", "inf"):
                raise ValueError(f"{v.name}: bad disturbance norm {norm!r}")
            sp.disturbances.append(Disturbance(v.name, numv(d["bound"]),
                                               "2" if norm == "2" else None))
        if "certify" in a:
            sp.certify.append(v.name)
        if "uncertain" in a:
            u = a["uncertain"]
            sp.uncertain.append(Uncertain(v.name, numv(u["min"]), numv(u["max"])))
        ini = a.get("initialSet", a.get("initial"))
        if ini is not None:
            if v.role != "state":
                raise ValueError(f"{v.name}: initialSet applies to states only")
            sp.initial.append(InitialBox(v.name, numv(ini["min"]), numv(ini["max"])))
        if "reference" in a:
            r = a["reference"]
            r = r if isinstance(r, dict) else {}
            st = r.get("start")
            extra = {k: val for k, val in r.items() if k not in ("derivative", "start")}
            sp.references.append(Reference(v.name, r.get("derivative"),
                                           None if st is None else numv(st), extra))
    m = _ann(model_ann)
    sp.method = m.get("method")
    if "horizon" in m:
        sp.horizon = num(m["horizon"])
    for k, val in m.items():
        if k not in KNOWN_MODEL_KEYS:
            sp.hints.append(("<model>", k, val))
    return sp


def _strip_quotes(x):
    if isinstance(x, str):
        return x.strip().strip('"')
    if isinstance(x, dict):
        return {k: _strip_quotes(v) for k, v in x.items()}
    if isinstance(x, list):
        return [_strip_quotes(v) for v in x]
    return x


def load(file: str | Path, model: str, binary: str | None = None) -> DC1Model:
    """Flatten `model` from `file` with rumoca and read its DynaCert 1 annotations."""
    file = Path(file)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / "vars.json"
        cmd = [binary or reader_binary(), "compile", str(file), "--model", model,
               "--target", str(TEMPLATE), "--output", str(out)]
        libs = needs_libraries(file.read_text())
        r = subprocess.run(cmd, capture_output=True, text=True, env=modelica_path_env(libs),
                           timeout=900)
        if r.returncode != 0 or not out.exists():
            raise RuntimeError(f"rumoca could not flatten {model}:\n{r.stdout}\n{r.stderr}")
        data = json.loads(out.read_text())
    variables = [Var(v["name"], v["role"], list(v.get("dims") or []), v.get("fixed"),
                     v.get("start_values"), v.get("binding_values"),
                     _strip_quotes(_ann(v.get("vendor"))))
                 for v in data["variables"]]
    ann = _strip_quotes(data.get("annotations") or {})
    return DC1Model(file, model, variables, ann, spec_from(variables, ann))
