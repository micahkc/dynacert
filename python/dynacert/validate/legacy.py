"""DynaCert 1 annotated models as DynaCert 2 problems (for tests and regression runs).

DynaCert 1 wrote the spec as `__Dynacert` annotations inside the plant. This adapter compiles
such a model with rumoca's sympy-dae target and translates the annotations into the spec data
model (`dynacert.spec.sets`):

| DynaCert 1 annotation | DynaCert 2 spec |
|---|---|
| `uncertain(min, max)` on a parameter | `Assume.Interval` (nominal: the binding) |
| `initialSet(min, max)` on a state | `Assume.Box` |
| `disturbance(bound)` on an input | `Assume.PeakBounded` (`norm = "2"`: `BallBounded`) |
| `reference(derivative, start)` chains | `Assume.Reference` (the last input of a chain is free) |
| `certify` | `Guarantee.Bound` per scalar component, limit from `limits` |
| model `horizon` | `Spec.horizon` |

Until `dynacert.frontend.load` lands, tests build problems with `load`. Targets are model
variable names (the plant is the whole model here).
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

import sympy as sp

from .. import model as model_mod
from ..spec import sets as S
from .symbolic import ScalarModel

RUMOCAS = (
    "/home/micah/Research/development/rumoca/lean_target/rumoca-dynacert-physical",
    "/home/micah/Research/development/rumoca/lean_target/rumoca-dynacert-pinned",
)
TARGETS = Path(os.environ.get(
    "DYNACERT_TARGETS", "/home/micah/Research/development/rumoca/rumoca-dynacert/examples/codegen"))


def rumoca_bin() -> str:
    b = os.environ.get("DYNACERT_RUMOCA") or next((p for p in RUMOCAS if Path(p).exists()), None)
    b = b or shutil.which("rumoca")
    if not b:
        raise RuntimeError("rumoca not found (set DYNACERT_RUMOCA)")
    return b


@dataclass
class Problem:
    """What validators need: the model, the spec, and where the plant's source is."""
    model: model_mod.Model
    spec: S.Spec
    source: Path
    plant_class: str
    expressions: dict = field(default_factory=dict)   # guarantee target -> sympy expression
    py_file: Path | None = None


def _ann(attrs) -> dict:
    for k, v in (attrs or {}).items():
        if k.lower() == "__dynacert":
            return v if isinstance(v, dict) else {}
    return {}


def _num(x):
    if isinstance(x, (list, tuple)):
        return tuple(_num(v) for v in x)
    if isinstance(x, bool):
        raise ValueError("expected a number")
    if isinstance(x, (int, Fraction)):
        return Fraction(x)
    if isinstance(x, float):
        return Fraction(repr(x))
    return Fraction(str(x))


def _tup(x) -> tuple:
    return x if isinstance(x, tuple) else (x,)


def compile_sympy(mo: Path, model: str, out: Path) -> Path:
    cmd = [rumoca_bin(), "compile", str(mo), "--model", model, "--target",
           str(TARGETS / "sympy_dae"), "--output", str(out)]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"rumoca failed:\n{r.stdout}\n{r.stderr}")
    return next(Path(out).glob("*.py"))


def last_model(mo: Path) -> str:
    src = re.sub(r"//[^\n]*|/\*.*?\*/", "", Path(mo).read_text(), flags=re.S)
    return re.findall(r"(?m)^\s*(?:partial\s+)?model\s+([A-Za-z_]\w*)", src)[-1]


def spec_from_annotations(m: model_mod.Model, source: Path, limits: dict | None = None,
                          default_limit=1) -> S.Spec:
    limits = dict(limits or {})
    sm = ScalarModel(m)
    A, G = [], []
    refs = {}
    for v in m.variables:
        a = _ann(v.annotations)
        if not a:
            continue
        if v.role != "input":
            a = {k: x for k, x in a.items() if k not in ("disturbance", "reference")}
        if "uncertain" in a:
            u = a["uncertain"]
            lo, hi = _num(u["min"]), _num(u["max"])
            vals = sm.param_values()
            for k, e in enumerate([e for e in sm.params if e.base == v.name]):
                nom = sp.sympify(e.symbol).xreplace(vals)
                l_, h_ = (lo[k] if isinstance(lo, tuple) else lo), (hi[k] if isinstance(hi, tuple) else hi)
                A.append(S.Interval(f"{e.name}_set", e.name, l_, h_, Fraction(str(float(nom)))))
        ini = a.get("initialSet", a.get("initial"))
        if ini is not None:
            els = [e.name for e in sm.states if e.base == v.name]
            lo, hi = _num(ini["min"]), _num(ini["max"])
            lo = lo if isinstance(lo, tuple) else (lo,) * len(els)
            hi = hi if isinstance(hi, tuple) else (hi,) * len(els)
            starts = sm.starts()
            idx = [i for i, e in enumerate(sm.states) if e.base == v.name]
            nom = tuple(Fraction(str(float(sp.sympify(starts[i]).xreplace(sm.param_values()))))
                        for i in idx)
            A.append(S.Box(f"{v.name}_box", tuple(els), lo, hi, nom))
        if "disturbance" in a:
            d = a["disturbance"]
            norm = str(d.get("norm", "")).strip().strip('"')
            if norm == "2":
                A.append(S.BallBounded(f"{v.name}_ball", (v.name,), _num(d["bound"])))
            else:
                A.append(S.PeakBounded(f"{v.name}_peak", (v.name,), _tup(_num(d["bound"]))))
        if "reference" in a:
            r = a["reference"] if isinstance(a["reference"], dict) else {}
            refs[v.name] = (r.get("derivative"), r.get("start"))
        if "certify" in a:
            els = [e.name for e in sm.by_name.values() if e.base == v.name]
            for n in els:
                lim = limits.get(n, limits.get(v.name, default_limit))
                G.append(S.Bound(f"{n}_bound", n, _num(lim), f"{m.name}.{n}"))
    # reference chains: x -> v -> a, the head is not anyone's derivative
    derived = {d for d, _ in refs.values() if d}
    for head in [n for n in refs if n not in derived]:
        chain, starts, n = [head], [], head
        while refs.get(n, (None, None))[0]:
            st = refs[n][1]
            starts.append(_num(st) if st is not None else Fraction(0))
            n = refs[n][0]
            chain.append(n)
        top = refs.get(n, (None, None))[1]
        if top is not None and len(chain) == 1:
            starts.append(_num(top))
        A.append(S.Reference(f"{head}_ref", tuple(chain), len(chain) - 1, tuple(starts)))
    ma = _ann(m.annotations)
    hor = _num(ma["horizon"]) if "horizon" in ma else None
    return S.Spec(m.name, str(source), "", m.name, A, G, hor)


def load(mo: str | Path, model: str | None = None, *, limits: dict | None = None,
         default_limit=1, work: Path | None = None) -> Problem:
    """Compile a DynaCert 1 annotated model and read its spec."""
    mo = Path(mo).resolve()
    model = model or last_model(mo)
    out = Path(work) if work else Path(tempfile.mkdtemp(prefix="dynacert-validate-"))
    out.mkdir(parents=True, exist_ok=True)
    py = compile_sympy(mo, model, out)
    m = model_mod.load(py)
    spec = spec_from_annotations(m, mo, limits, default_limit)
    return Problem(m, spec, mo, model, {}, py)
