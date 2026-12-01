"""Front end: a spec model -> the Python model the methods use, plus its Spec.

`load(path, model=None) -> Problem(model, spec, outputs)`. Untrusted and deliberately simple;
the claim (Spec.lean) is generated from the spec model itself, never from this.

1. `dynacert.spec.read` compiles the spec model with rumoca and reads the blocks (Spec).
2. From rumoca's flat Modelica of the spec model, this module writes a *problem model*: the
   plant's declarations and equations with every DynaCert block removed and each block
   output replaced by what it means (docs/spec-library.md, "Front end"):

   | block                | the bound plant name becomes                                  |
   |----------------------|---------------------------------------------------------------|
   | Interval             | a parameter, value = nominal (the uncertain parameter)        |
   | Box                  | the state's start value = nominal (the initial set)           |
   | PeakBounded, BallBounded, VaryingInterval | an `input` (a disturbance input)          |
   | Reference            | one `input` per output y[1..order+1] (reference inputs)       |
   | Guarantee.*          | the plant variable it aliases, or an `output` named `<g>.u`   |
   |                      | defined by its equation (the certified output)                |
   | ReferenceEnvelope, Horizon | nothing (they only restrict the Spec)                   |

   A block output used other than as an alias (`plant.u = 2*d.y`) keeps its own name
   (`d.y`) and is declared as that input or parameter. The binding equations
   (`plant.d = d.y`, the flattened `connect(d.y, plant.d)`) are dropped, as are the blocks'
   own simulation equations (test signals, the reference's integrator chain, margins).
3. rumoca compiles the problem model with the `sympy-dae` target (the binary DynaCert 1 used,
   `DYNACERT_RUMOCA`), and `dynacert.model.load` reads it. Names keep their flattened form
   (`plant.x`), so Spec targets are model variable names.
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

from . import model as model_mod
from .spec import read as rd
from .spec import sets

DEFAULT_TARGETS = Path(os.environ.get(
    "DYNACERT_TARGETS",
    "/home/micah/Research/development/rumoca/rumoca-dynacert/examples/codegen"))
DEFAULT_RUMOCAS = (
    "/home/micah/Research/development/rumoca/lean_target/rumoca-dynacert-physical",
    "/home/micah/Research/development/rumoca/lean_target/rumoca-dynacert-pinned",
)

SIGNALS = ("Assume.PeakBounded", "Assume.BallBounded", "Assume.VaryingInterval",
           "Assume.Reference")
CONSTANTS = ("Assume.Interval", "Assume.Box", "Horizon")


@dataclass
class Problem:
    model: model_mod.Model
    spec: sets.Spec
    outputs: dict = field(default_factory=dict)   # guarantee name -> model variable
    text: str = ""                                # the problem model (flat Modelica)


def rumoca_bin() -> str:
    b = os.environ.get("DYNACERT_RUMOCA")
    if not b:
        b = next((p for p in DEFAULT_RUMOCAS if Path(p).exists()), None)
    b = b or shutil.which("rumoca")
    if not b:
        raise rd.SpecError("rumoca not found (set DYNACERT_RUMOCA)")
    return b


def _lit(v) -> str:
    if isinstance(v, list):
        return "{" + ", ".join(map(_lit, v)) + "}"
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, (int, Fraction)):
        return rd.show(("num", Fraction(v)))
    if isinstance(v, float):
        return repr(v)
    if isinstance(v, str) and "." in v and not v.startswith('"'):
        return v                       # enumeration literal
    return f'"{v}"'


def problem_text(c: rd.Compiled, spec: sets.Spec, b: rd.Binder) -> tuple[str, dict]:
    """The problem model (flat Modelica) and {guarantee name: model variable}."""
    flat, ev = c.flat, rd.Evaluator(c.flat)
    nominal = {}                       # constant block output element -> nominal value
    for i in b.inst:
        if i.kind == "Assume.Interval":
            nominal[i.marker] = ev.name(f"{i.name}.nominal")
        elif i.kind == "Assume.Box":
            for k, e in enumerate(b.elements(i.marker)):
                nominal[e] = ev.name(f"{i.name}.nominal")[k]
        elif i.kind == "Horizon":
            nominal[i.marker] = ev.name(f"{i.name}.T")
    kind_of = {el: inst.kind for el, inst in b.outputs.items()}

    # guarantee inputs that stay as model outputs (their target is their own name)
    outputs, kept_inputs = {}, set()
    for g in spec.guarantees:
        outputs[g.name] = g.target
        if b.block_var(g.target):
            kept_inputs.add(g.target)

    def rename(e):
        r = rd._ref(e)
        if r is None:
            return None
        name, idx = r
        if not b.block_var(name) or name in kept_inputs:
            return None
        el = rd._elem(name, idx)
        if el in b.outputs or name in b.outputs:
            key = el if el in b.outputs else name
            kind = kind_of[key]
            if kind in CONSTANTS:
                return _lit(nominal[key])
            tgt = b.target(key)
            return f"'{tgt}'"
        if idx is None and any(x in b.outputs for x in b.elements(name)):
            els = b.elements(name)
            if all(kind_of.get(x) in CONSTANTS for x in els):
                return _lit([nominal[x] for x in els])
            if all(b.target(x) == x for x in els):
                return None            # declared below under its own name
            return "{" + ", ".join(f"'{b.target(x)}'" for x in els) + "}"
        d = flat.decls.get(name)
        if d is not None and d.parameter:
            try:
                v = ev.name(name)
                return _lit(v[idx[0] - 1] if idx else v)
            except (rd.SpecError, IndexError, TypeError):
                pass
        raise rd.SpecError(f"{name}: an internal variable of a DynaCert block is used "
                           "outside it")

    # plant-side names the blocks bind, by meaning
    as_input, as_param = set(), {}
    for el, inst in b.outputs.items():
        tgt = b.target(el)
        if inst.kind in SIGNALS:
            as_input.add(tgt)
        elif inst.kind == "Assume.Interval":
            as_param[tgt] = nominal[el]

    def whole(name):
        """The declared variable an element name belongs to."""
        return re.sub(r"\[[^\]]*\]$", "", name)

    lines = [f"class {re.sub(r'[^A-Za-z0-9_]', '_', c.model)}_problem"]
    declared = set()
    for d in flat.decls.values():
        if b.block_var(d.name):
            continue
        dims = f"[{', '.join(rd.show(x, True, rename) for x in d.dims)}]" if d.dims else ""
        desc = f' "{d.desc}"' if d.desc else ""
        els = b.elements(d.name)
        if d.name in as_input or all(e in as_input for e in els):
            lines.append(f"  input {d.type}{dims} '{d.name}'{desc};")
            declared.add(d.name)
            continue
        if any(e in as_input for e in els):
            raise rd.SpecError(f"{d.name}: only some elements are bound to signal "
                               "assumptions; bind all or none")
        mods = []
        for each, attr, e in d.mods:
            if e is None:
                continue
            mods.append(f"{'each ' if each else ''}{attr} = {rd.show(e, True, rename)}")
        mod = f"({', '.join(mods)})" if mods else ""
        if d.name in as_param:
            bind = f" = {_lit(as_param[d.name])}"
        elif d.binding is not None:
            bind = f" = {rd.show(d.binding, True, rename)}"
        else:
            bind = ""
        # rumoca 0.10.3's flat Modelica dropped a component's input/output prefixes; the
        # dynacert-v2 build keeps them. Causality here comes from the blocks alone.
        pre = " ".join(x for x in d.prefixes if x not in ("input", "output"))
        lines.append(f"  {pre + ' ' if pre else ''}{d.type}{dims} '{d.name}'{mod}{bind}{desc};")
        declared.add(d.name)
    # block outputs that are their own targets
    for el, inst in b.outputs.items():
        if b.target(el) != el:
            continue
        name = whole(el)
        if name in declared:
            continue
        declared.add(name)
        shape = c.shapes.get(name, ())
        dims = f"[{', '.join(map(str, shape))}]" if shape else ""
        if inst.kind in SIGNALS:
            lines.append(f"  input Real{dims} '{name}';")
        elif inst.kind == "Assume.Interval":
            lines.append(f"  parameter Real '{name}' = {_lit(nominal[el])};")
    for n in sorted(kept_inputs):
        shape = c.shapes.get(n, ())
        dims = f"[{', '.join(map(str, shape))}]" if shape else ""
        lines.append(f"  output Real{dims} '{n}' \"guarantee {n.rsplit('.', 1)[0]}\";")

    defining = {b.inputs[n][1] for n in kept_inputs if b.inputs[n][1] is not None}
    for n in kept_inputs:             # set by a binding: becomes an equation
        if b.inputs[n][1] is None:
            flat.equations.append(("eq", ("name", n), b.inputs[n][0]))
            defining.add(len(flat.equations) - 1)

    aliased = {v[1] for n, v in b.inputs.items() if n not in kept_inputs}

    def keep(k, eq):
        if k in b.alias_eqs:
            return False
        if k in defining:
            return True
        if k in aliased:
            return False
        ns = rd.names_in(eq)
        return not ns or not all(b.block_var(n) for n in ns)

    eqs = [rd.show_equation(eq, rename) for k, eq in enumerate(flat.equations) if keep(k, eq)]
    init = [rd.show_equation(eq, rename) for eq in flat.initial
            if not all(b.block_var(n) for n in rd.names_in(eq))]
    if init:
        lines += ["initial equation", *init]
    lines += ["equation", *eqs, f"end {lines[0].split()[1]};", ""]
    return "\n".join(lines), outputs


_QUOTED = re.compile(r"'([A-Za-z_]\w*(?:\[[\d,]+\])?(?:\.[A-Za-z_]\w*(?:\[[\d,]+\])?)+)'")


def compile_problem(text: str, name: str, work: Path) -> model_mod.Model:
    mo = work / f"{name}.mo"
    mo.write_text(text)
    out = work / "py"
    cmd = [rumoca_bin(), "compile", str(mo), "--model", name, "--target",
           str(DEFAULT_TARGETS / "sympy_dae"), "--output", str(out)]
    r = subprocess.run(cmd, capture_output=True, text=True, cwd=work)
    if r.returncode != 0:
        raise rd.SpecError(f"rumoca could not compile the problem model:\n{r.stdout}\n"
                           f"{r.stderr}\n--- problem model ---\n{text}")
    pys = list(out.glob("*.py"))
    if len(pys) != 1:
        raise rd.SpecError(f"unexpected rumoca output: {pys}")
    # rumoca keeps the quotes of flat names ('plant.x'); drop them so model names are the
    # flattened names the Spec uses
    src = _QUOTED.sub(r"\1", pys[0].read_text())
    pys[0].write_text(src)
    m = model_mod.load(pys[0])
    for v in m.variables:
        v.path = tuple(re.split(r"\.(?![^\[]*\])", v.name))
    return m


def load(path, model: str | None = None, roots=(), keep: Path | None = None) -> Problem:
    """Compile the spec model `model` (default: the last model in the file) into a Problem.
    `keep`: a directory to keep the problem model and rumoca's export in."""
    c = rd.compile_spec(path, model, roots)
    spec, b = rd.read(c)
    spec.expressions = dict(getattr(b, "guarantee_exprs", {}))
    text, outputs = problem_text(c, spec, b)
    name = f"{re.sub(r'[^A-Za-z0-9_]', '_', c.model)}_problem"
    if keep is not None:
        work = Path(keep)
        work.mkdir(parents=True, exist_ok=True)
        m = compile_problem(text, name, work)
    else:
        with tempfile.TemporaryDirectory(prefix="dynacert-frontend-") as tmp:
            m = compile_problem(text, name, Path(tmp))
    return Problem(m, spec, outputs, text)
