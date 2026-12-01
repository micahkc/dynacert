"""Plant + spec -> `Problem` (D15). Untrusted; only the rendered Spec.lean is the claim.

The input is one rumoca compilation of the spec model (which instantiates the plant): its flat
Modelica and its DAE (`dynacert.spec.read.compile_spec`). DynaCert blocks are recognized by
class provenance (`provenance.py`), their outputs bound to plant names (`spec.read.Binder`).

What becomes what (lean/Dynacert/Sem/Spec.lean, the semantics table):

| Modelica | `Problem` |
|---|---|
| plant state (rumoca role `state`) | a state `x i`, declaration order |
| plant variable bound to a PeakBounded/BallBounded/VaryingInterval/Reference output; a block output used directly | an input `w j` |
| plant parameter | a parameter `p l`: `(v, v)` when its binding evaluates to the rational `v`; `(min, max)` when bound to an Interval |
| a parameter whose value depends on an Interval-bound one, or is irrational | substituted by its binding expression |
| algebraic variable | substituted by its defining equation (`v = e` or `e = v`), so the plant is an ODE |
| `der(x) = e` | `f i = e` |
| `start` with `fixed = true` | `init i = some (s, s)` |
| Box | `init i = some (min, max)` (needs `fixed = true`) |
| PeakBounded | `peak (j, bound)` per component |
| VaryingInterval | `range (j, min, max)` |
| BallBounded | `ball ([j…], radius)` |
| Reference | `ref ([j₀ … j_d], [start, derStart…])` |
| ReferenceEnvelope | `peak (jₖ, bounds[k])` |
| Guarantee.Bound/Upper/Lower | `guar`: its input's expression in states, form, limit |
| Horizon | `horizon` |

A guarantee expression must be input-free (`NoInput`), except for inputs of a Reference chain
below its top derivative: those are continuous (`RefOk`), so they may be read at every instant.

**Stand-in.** The plant's right-hand sides come from rumoca's flat Modelica here. rumoca's
`dynacert-sem` target (docs/rumoca-dynacert-v2.md, when it lands) emits the same `ODE` as Lean
with an agreement lemma against lean-dae `Equations`; then `ode_from_flat` is replaced by
reading that export, and everything else stays.
"""

from __future__ import annotations

import itertools
import os
import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from ..spec import read as rd
from ..spec import sets
from . import provenance
from .problem import Expr, Guarantee, Problem

SIGNALS = ("Assume.PeakBounded", "Assume.BallBounded", "Assume.VaryingInterval",
           "Assume.Reference")
GKIND = {sets.Bound: "bound", sets.Upper: "upper", sets.Lower: "lower"}


class ClaimError(rd.SpecError):
    """The plant and spec do not give a claim DynaCert can state."""


@dataclass
class Claim:
    """A `Problem` with where it came from (for Spec.lean's docstring and the record)."""
    problem: Problem
    spec: sets.Spec
    spec_file: Path
    plant_file: Path | None
    model: str                                   # spec model
    plant_class: str
    descriptions: dict = field(default_factory=dict)     # flat name -> Modelica description
    assumption_of: dict = field(default_factory=dict)    # input name -> assumption block name
    compiled: object = None
    sem: object = None            # rumoca's dynacert-sem export of the plant (`sem.Sem`)
    substituted: list = field(default_factory=list)   # params substituted by their bindings


# ---- helpers ---------------------------------------------------------------------------------

def _elem(name, idx):
    return name if not idx else f"{name}[{','.join(map(str, idx))}]"


def _is_rational(v) -> bool:
    return isinstance(v, (int, Fraction)) and not isinstance(v, bool)


class _Ctx:
    """Name resolution and translation of flat-Modelica expressions to `Expr`."""

    def __init__(self, c: rd.Compiled, b: rd.Binder, spec: sets.Spec):
        self.c, self.b, self.spec, self.flat = c, b, spec, c.flat
        self.ev = rd.Evaluator(c.flat)
        roles = {v["name"]: v["role"] for v in c.dae["storage"]["variables"]}
        self.roles = roles
        self.decl_order = {n: k for k, n in enumerate(c.flat.decls)}

        # element names by kind (non-block variables only, except self-targeted outputs)
        self.states: list[str] = []
        self.algebraics: set[str] = set()
        self.params: set[str] = set()
        for name, d in c.flat.decls.items():
            if b.block_var(name):
                continue
            els = b.elements(name)
            r = roles.get(name)
            if r == "state":
                self.states += els
            elif d.parameter:
                self.params.update(els)
            else:
                self.algebraics.update(els)

        # block outputs -> plant names; plant names that are inputs / ranged params / boxed starts
        self.inputs: list[str] = []          # in order of first appearance below
        self.input_kind: dict[str, str] = {}
        self.ranged: dict[str, tuple[Fraction, Fraction]] = {}
        self.boxed: dict[str, tuple[Fraction, Fraction]] = {}
        self.out_target: dict[str, str] = {}  # block output element -> plant-side name
        for inst in b.inst:
            if inst.kind == "Assume.Interval":
                el = inst.marker
                tgt = b.target(el)
                rng = (Fraction(self.ev.name(f"{inst.name}.min")),
                       Fraction(self.ev.name(f"{inst.name}.max")))
                kind = b.alias_kind.get(el)
                if kind == "start":
                    self.boxed[tgt] = rng
                else:
                    self.ranged[tgt] = rng
                    if tgt == el:
                        self.params.add(el)
                self.out_target[el] = tgt
            elif inst.kind == "Assume.Box":
                lo = self.ev.name(f"{inst.name}.min")
                hi = self.ev.name(f"{inst.name}.max")
                for k, el in enumerate(b.elements(inst.marker)):
                    self.boxed[b.target(el)] = (Fraction(lo[k]), Fraction(hi[k]))
                    self.out_target[el] = b.target(el)
            elif inst.kind in SIGNALS:
                for el in b.elements(inst.marker):
                    tgt = b.target(el)
                    self.out_target[el] = tgt
                    if tgt in self.input_kind:
                        raise ClaimError(f"{tgt} is bound to two signal assumptions")
                    self.input_kind[tgt] = inst.base
                    self.inputs.append(tgt)
                    self.algebraics.discard(tgt)
        # Reference chains need every element, also unused ones, as inputs (already added)

        # defining equations
        self.der_eq: dict[str, object] = {}
        self.alg_eq: dict[str, object] = {}
        self.memo: dict[str, Expr] = {}
        self.busy: set[str] = set()

    # -- equations ---------------------------------------------------------------------------

    def scalar_equations(self):
        """The plant's equations, for-loops unrolled, block equations removed."""
        skip = set(self.b.alias_eqs) | {v[1] for v in self.b.inputs.values() if v[1] is not None}
        out = []
        for k, eq in enumerate(self.flat.equations):
            if k in skip:
                continue
            for e in self._unroll(eq, {}):
                ns = rd.names_in(e)
                if ns and all(self.b.block_var(n) for n in ns):
                    continue           # a block's own simulation equation
                out.append(e)
        return out

    def _unroll(self, eq, env):
        if eq[0] == "eq":
            return [("eq", self._fold(eq[1], env), self._fold(eq[2], env))]
        if eq[0] == "for":
            out = []
            (var, rng), rest = eq[1][0], eq[1][1:]
            for v in self.ev.ev(rng, env):
                env2 = dict(env, **{var: v})
                body = ("for", rest, eq[2]) if rest else None
                for e in ([body] if body else eq[2]):
                    out += self._unroll(e, env2)
            return out
        if eq[0] == "ifeq":
            raise ClaimError("if-equations are not supported by the claim generator yet")
        if eq[0] == "stmt":
            ns = rd.names_in(eq)
            if ns and all(self.b.block_var(n) for n in ns):
                return []
            raise ClaimError(f"unsupported statement in the plant: {rd.show_equation(eq)}")
        raise ClaimError(f"unsupported equation {eq[0]}")

    def _fold(self, e, env):
        """Substitute loop variables and evaluate constant subscripts."""
        if not isinstance(e, tuple):
            return e
        k = e[0]
        if k == "id" and e[1] in env:
            return ("num", Fraction(env[e[1]]))
        if k == "sub":
            base = self._fold(e[1], env)
            idx = []
            for i in e[2]:
                try:
                    v = self.ev.ev(i, env)
                except rd.SpecError:
                    v = None
                idx.append(("num", Fraction(int(v))) if _is_rational(v) else self._fold(i, env))
            return ("sub", base, idx)
        if k in ("bin",):
            return (k, e[1], self._fold(e[2], env), self._fold(e[3], env))
        if k == "un":
            return (k, e[1], self._fold(e[2], env))
        if k == "call":
            return (k, e[1], [self._fold(a, env) for a in e[2]])
        if k == "if":
            return (k, [(self._fold(c, env), self._fold(v, env)) for c, v in e[1]],
                    self._fold(e[2], env))
        if k == "array":
            return (k, [self._fold(a, env) for a in e[1]])
        return e

    def _lone(self, e):
        """The element name when `e` is a lone variable reference."""
        r = rd._ref(e)
        return _elem(*r) if r else None

    def _der_of(self, e):
        if e[0] == "call" and e[1] == "der" and len(e[2]) == 1:
            n = self._lone(e[2][0])
            if n is None:
                raise ClaimError(f"der of a non-variable: {rd.show_plain(e)}")
            return n
        return None

    def classify(self, eqs):
        undefined = []
        for eq in eqs:
            _, lhs, rhs = eq
            done = False
            for a, b in ((lhs, rhs), (rhs, lhs)):
                d = self._der_of(a)
                if d is not None:
                    if d not in self.states:
                        raise ClaimError(f"der({d}): {d} is not a plant state")
                    if d in self.der_eq:
                        raise ClaimError(f"two equations for der({d})")
                    self.der_eq[d] = b
                    done = True
                    break
            if done:
                continue
            for a, b in ((lhs, rhs), (rhs, lhs)):
                n = self._lone(a)
                n = self.out_target.get(n, n) if n else n
                if n in self.algebraics and n not in self.alg_eq:
                    self.alg_eq[n] = b
                    done = True
                    break
            if not done:
                undefined.append(eq)
        if undefined:
            raise ClaimError(
                "the claim generator needs explicit equations (`v = expr`, `der(x) = expr`); "
                "not explicit: " + "; ".join(rd.show_equation(e, indent="").strip()
                                             for e in undefined[:3]))
        missing = [s for s in self.states if s not in self.der_eq]
        if missing:
            raise ClaimError(f"no equation for der({missing[0]})")

    # -- expressions -------------------------------------------------------------------------

    def name_expr(self, n: str) -> Expr:
        n = self.out_target.get(n, n)
        if n in self.input_kind:
            return Expr("input", value=n)
        if n in self.states:
            return Expr("state", value=n)
        if n in self.params:
            return self.param_expr(n)
        if n in self.algebraics:
            return self.alg_expr(n)
        if self.b.block_var(n):
            raise ClaimError(f"{n} is an internal variable of a DynaCert block; use the block's "
                             "interface variable")
        base = re.sub(r"\[[^\]]*\]$", "", n)
        if base != n and base in self.flat.decls:
            raise ClaimError(f"{n}: unknown array element")
        raise ClaimError(f"{n}: not a variable of the spec model")

    def depends_on_ranged(self, n, seen=None) -> bool:
        seen = set() if seen is None else seen
        if n in seen:
            return False
        seen.add(n)
        if n in self.ranged:
            return True
        base = re.sub(r"\[[^\]]*\]$", "", n)
        d = self.flat.decls.get(base)
        if d is None or d.binding is None:
            return False
        return any(self.depends_on_ranged(self.out_target.get(m, m), seen)
                   for m in rd.names_in(d.binding))

    def param_value(self, n):
        base = re.sub(r"\[([\d,]+)\]$", "", n)
        v = self.ev.name(base)
        if base != n:
            for i in re.search(r"\[([\d,]+)\]$", n).group(1).split(","):
                v = v[int(i) - 1]
        return v

    def param_expr(self, n: str) -> Expr:
        if n in self.ranged:
            return Expr("param", value=n)
        if not self.depends_on_ranged(n):
            try:
                v = self.param_value(n)
            except rd.SpecError as e:
                raise ClaimError(f"parameter {n} has no value: {e}") from None
            if _is_rational(v):
                return Expr("param", value=n)
        # substitute the binding (depends on an uncertain parameter, or is irrational)
        base = re.sub(r"\[[^\]]*\]$", "", n)
        d = self.flat.decls.get(base)
        if d is None or d.binding is None or base != n:
            raise ClaimError(f"parameter {n}: cannot state its value exactly")
        return self.guarded(n, lambda: self.expr(d.binding))

    def alg_expr(self, n: str) -> Expr:
        if n not in self.alg_eq:
            raise ClaimError(f"{n} has no defining equation (is a plant input missing an "
                             "assumption? bind it to a DynaCert.Assume block)")
        return self.guarded(n, lambda: self.expr(self.alg_eq[n]))

    def guarded(self, n, f):
        if n in self.memo:
            return self.memo[n]
        if n in self.busy:
            raise ClaimError(f"algebraic loop through {n}: the claim generator substitutes "
                             "explicit equations only")
        self.busy.add(n)
        try:
            v = f()
        finally:
            self.busy.discard(n)
        self.memo[n] = v
        return v

    def expr(self, e) -> Expr:
        k = e[0]
        if k == "num":
            return Expr.const(e[1])
        if k in ("name", "sub"):
            r = rd._ref(e)
            if r is None:
                raise ClaimError(f"non-constant subscript in {rd.show_plain(e)}")
            return self.name_expr(_elem(*r))
        if k == "un":
            a = self.expr(e[2])
            if e[1] == "+":
                return a
            if e[1] == "-":
                return Expr("neg", (a,))      # as rumoca's dynacert-sem writes it
            raise ClaimError(f"logical operator in a plant equation: {rd.show_plain(e)}")
        if k == "bin":
            op = e[1]
            if op in ("^", ".^"):
                return self.power(e)
            ops = {"+": "add", "-": "sub", "*": "mul", "/": "div",
                   ".+": "add", ".-": "sub", ".*": "mul", "./": "div"}
            if op not in ops:
                raise ClaimError(f"relation or logic in a plant equation: {rd.show_plain(e)} "
                                 "(if/when are not supported by the claim generator yet)")
            return Expr(ops[op], (self.expr(e[2]), self.expr(e[3])))
        if k == "call":
            f, args = e[1], e[2]
            if f == "der":
                n = self._der_of(e)
                if n not in self.der_eq:
                    raise ClaimError(f"der({n}) used but {n} is not a state")
                return self.guarded("der(" + n + ")", lambda: self.expr(self.der_eq[n]))
            if f in ("sin", "cos", "exp", "sqrt") and len(args) == 1:
                return Expr(f, (self.expr(args[0]),))
            if f == "tan" and len(args) == 1:
                a = self.expr(args[0])
                return Expr("div", (Expr("sin", (a,)), Expr("cos", (a,))))
            raise ClaimError(f"{f}() is not in DynaCert's expression language (Expr: + - * / "
                             "^n sqrt sin cos exp)")
        if k == "id":
            if e[1] == "time":
                raise ClaimError("the plant depends on time explicitly; DynaCert's claim is "
                                 "about autonomous plants (time enters through inputs)")
            raise ClaimError(f"{e[1]}: not a number")
        if k == "if":
            raise ClaimError("if-expressions are not supported by the claim generator yet: "
                             f"{rd.show_plain(e)[:80]}")
        raise ClaimError(f"unsupported expression {rd.show_plain(e)[:80]}")

    def power(self, e) -> Expr:
        base = self.expr(e[2])
        try:
            p = self.ev.ev(e[3], {})
        except rd.SpecError:
            p = None
        if _is_rational(p):
            p = Fraction(p)
            if p.denominator == 1 and p >= 0:
                return Expr("pow", (base,), value=int(p))
            if p.denominator == 1:
                return Expr("div", (Expr.const(1), Expr("pow", (base,), value=int(-p))))
            if p == Fraction(1, 2):
                return Expr("sqrt", (base,))
        raise ClaimError(f"power with a non-integer exponent: {rd.show_plain(e)}")

    # -- start values ------------------------------------------------------------------------

    def init(self, s: str):
        if s in self.boxed:
            if not self.fixed(s):
                raise ClaimError(f"{s}: its start value is bound to an assumption but it is "
                                 "not fixed (add fixed = true)")
            return self.boxed[s]
        if not self.fixed(s):
            return None
        base = re.sub(r"\[[^\]]*\]$", "", s)
        d = self.flat.decls[base]
        st = d.mod("start")
        if st is None:
            return (Fraction(0), Fraction(0))
        if any(self.depends_on_ranged(self.out_target.get(m, m)) for m in rd.names_in(st)):
            raise ClaimError(f"{s}: a start value that depends on an uncertain parameter is "
                             "not supported")
        v = self.ev.ev(st, {})
        if base != s:
            for i in re.search(r"\[([\d,]+)\]$", s).group(1).split(","):
                v = v[int(i) - 1] if isinstance(v, list) else v
        if not _is_rational(v):
            raise ClaimError(f"{s}: start value {v!r} is not an exact number")
        return (Fraction(v), Fraction(v))

    def fixed(self, s: str) -> bool:
        base = re.sub(r"\[[^\]]*\]$", "", s)
        f = self.flat.decls[base].mod("fixed")
        if f is None:
            return False
        v = self.ev.ev(f, {})
        if isinstance(v, list):
            idx = re.search(r"\[([\d,]+)\]$", s)
            if idx:
                for i in idx.group(1).split(","):
                    v = v[int(i) - 1] if isinstance(v, list) else v
        return bool(v)


def _index(e: Expr, st: dict, inp: dict, par: dict) -> Expr:
    if e.op in ("state", "input", "param"):
        table = {"state": st, "input": inp, "param": par}[e.op]
        return Expr(e.op, value=table[e.value])
    if not e.args:
        return e
    return Expr(e.op, tuple(_index(a, st, inp, par) for a in e.args), e.value)


def names_used(e: Expr, op: str, out=None) -> list:
    out = [] if out is None else out
    if e.op == op and e.value not in out:
        out.append(e.value)
    for a in e.args:
        names_used(a, op, out)
    return out


# ---- the claim -------------------------------------------------------------------------------

def _expand(r: Path) -> list[str]:
    """A search directory as rumoca source roots: a Modelica package directory (with
    package.mo) stays a directory; otherwise each .mo file in it."""
    r = Path(r).resolve()
    if r.is_file() or (r / "package.mo").is_file():
        return [str(r)]
    if r.is_dir():
        out = []
        for f in sorted(r.glob("*.mo")):
            out.append(str(f))
        for d in sorted(r.iterdir()):
            if d.is_dir() and (d / "package.mo").is_file() and d.name != "DynaCert":
                out.append(str(d))
        return out
    return []


def _roots(plant: Path | None, roots, spec_file: Path | None = None) -> list[str]:
    out = []
    dirs = [*roots, *(d for d in os.environ.get("MODELICAPATH", "").split(os.pathsep) if d)]
    for r in ([plant] if plant is not None else []) + [Path(d) for d in dirs]:
        for x in _expand(Path(r)):
            if x not in out and (spec_file is None or Path(x) != spec_file):
                out.append(x)
    return out


def _plant_source(c, plant: str) -> Path | None:
    """The file declaring the plant instance's variables (from the DAE's source map)."""
    files = {f[0]: f[1] for f in c.dae["source_map"]["files"]}
    for v in c.dae["storage"]["variables"]:
        if v["name"].startswith(plant + "."):
            span = (v.get("declaration") or {}).get("span")
            if span and span["source"] in files:
                return Path(files[span["source"]]).resolve()
    return None


def _plant_roots(plant: Path) -> list[str]:
    """Source roots for compiling the plant alone: the other .mo files beside it."""
    return [str(f) for f in sorted(Path(plant).parent.glob("*.mo")) if f.resolve() != plant]


def build(spec_file, plant_file=None, model: str | None = None, roots=()) -> Claim:
    """The claim of spec model `model` (default: the last model in `spec_file`) about the
    plant it instantiates. `plant_file`: the plant's .mo (default: resolved from the spec's
    directory and MODELICAPATH)."""
    spec_file = Path(spec_file).resolve()
    plant_file = Path(plant_file).resolve() if plant_file else None
    c = rd.compile_spec(spec_file, model, _roots(plant_file, roots, spec_file))
    spec, b = rd.read(c)
    spec.expressions = dict(getattr(b, "guarantee_exprs", {}))
    if not spec.plant:
        raise ClaimError(f"{c.model}: no plant instance found")
    if plant_file is not None:
        from .provenance import plant_file_classes
        top = spec.plant_class.split(".")[0]
        if top not in plant_file_classes(plant_file):
            raise ClaimError(f"{c.model} instantiates {spec.plant_class}, which is not defined "
                             f"in {plant_file.name}")
    x = _Ctx(c, b, spec)
    x.classify(x.scalar_equations())

    f_named = [x.expr(x.der_eq[s]) for s in x.states]
    guars, gnames = [], []
    for g in spec.guarantees:
        expr_ast = b.inputs[f"{g.name}.u"][0]
        ge = x.expr(expr_ast)
        guars.append(Guarantee(ge, GKIND[type(g)], Fraction(g.limit), g.id, g.name))
        gnames.append(g.name)

    # reference chains: which inputs are continuous (all but the top derivative)
    chains, continuous = [], set()
    for a in spec.assumptions:
        if isinstance(a, sets.Reference):
            chains.append(a)
            continuous.update(a.targets[:-1])
    for g in guars:
        bad = [w for w in names_used(g.e, "input") if w not in continuous]
        if bad:
            raise ClaimError(f"guarantee {g.name} ({g.id}) depends on the input {bad[0]}; "
                             "guarantees must be input-free (inputs are bounded only almost "
                             "everywhere), except for a Reference signal below its top "
                             "derivative")

    # the plant's model: rumoca's dynacert-sem export; this module's substitution is the
    # cross-check (they must agree exactly)
    from . import sem as semmod
    plant_src = plant_file or _plant_source(c, spec.plant)
    if plant_src is None:
        raise ClaimError(f"cannot find the source file of {spec.plant_class}")
    try:
        s = semmod.export(plant_src, spec.plant_class, _plant_roots(plant_src))
    except semmod.SemError as e:
        raise ClaimError(str(e)) from None
    pre = spec.plant + "."
    names_x = [pre + v for v in s.states]
    names_w = [pre + v for v in s.inputs]
    names_p = [pre + v for v in s.params]
    if names_x != x.states:
        raise ClaimError(f"rumoca's states {s.states} differ from the claim generator's "
                         f"{[v[len(pre):] for v in x.states]}")
    if set(names_w) != set(x.inputs):
        extra = sorted(set(x.inputs) - set(names_w))
        raise ClaimError(
            "the spec's signal assumptions must bind exactly the plant's inputs: " +
            (f"{', '.join(extra)} is not a plant input" if extra else
             f"plant input(s) {', '.join(sorted(set(names_w) - set(x.inputs)))} have no "
             "assumption"))
    used = []
    for e in (*f_named, *(g.e for g in guars)):
        for n in names_used(e, "param"):
            if n not in used:
                used.append(n)
    foreign = [n for n in used if n not in names_p]
    if foreign:
        raise ClaimError(f"{foreign[0]} is not a Real parameter of the plant {spec.plant_class}")
    # a parameter whose binding depends on an Interval-bound one is substituted (as in f_named)
    ranged = {names_p.index(n) for n in x.ranged if n in names_p}
    bind_ix = {s.params.index(v): e for v, e in s.bindings.items()}
    dep: dict[int, Expr] = {}
    changed = True
    while changed:
        changed = False
        for l, e in bind_ix.items():
            if l not in dep and any(q in ranged or q in dep for q in names_used(e, "param")):
                dep[l] = e
                changed = True
    f = [semmod.subst_params(e, dep) if dep else e for e in s.f]

    modified = {m["name"].split("(")[0] for m in
                (provenance.plant_record(c, spec.plant) or {}).get("modifiers", [])}
    prange = []
    for l, n in enumerate(names_p):
        if n in x.ranged:
            prange.append(x.ranged[n])
            continue
        v = Fraction(x.param_value(n))
        if v != s.values[l] and n[len(pre):] not in modified:
            raise ClaimError(f"parameter {n}: rumoca's value {s.values[l]} differs from the "
                             f"claim generator's {v}")
        prange.append((v, v))

    st = {v: i for i, v in enumerate(names_x)}
    inp = {w: j for j, w in enumerate(names_w)}
    par = {p: l for l, p in enumerate(names_p)}
    mine = [_index(e, st, inp, par) for e in f_named]
    cross_check(Problem(n=len(f), m=len(names_w), k=len(names_p), f=mine, params=prange,
                        init=[None] * len(f), guar=[], state_names=names_x), f)
    for g in guars:
        g.e = _index(g.e, st, inp, par)
    for i, v in enumerate(s.states):
        if pre + v in x.boxed or v in modified or i >= len(s.fixed):
            continue
        if s.fixed[i] != x.fixed(pre + v):
            raise ClaimError(f"{pre + v}: rumoca and the claim generator disagree on fixed")
        st0 = s.start[i] if i < len(s.start) else None
        if s.fixed[i] and st0 is not None and st0.op == "const" and \
                x.init(pre + v) != (st0.value, st0.value):
            raise ClaimError(f"{pre + v}: rumoca's start value {st0.value} differs from the "
                             f"claim generator's {x.init(pre + v)}")

    inputs, params = names_w, names_p
    P = Problem(n=len(x.states), m=len(inputs), k=len(params), f=f, params=prange,
                init=[x.init(v) for v in x.states], guar=guars,
                state_names=list(x.states), input_names=inputs, param_names=params,
                model_ref=None if dep else f"{s.ns}.model")
    for a in spec.assumptions:
        if isinstance(a, sets.PeakBounded):
            P.peak += [(inp[t], Fraction(bd)) for t, bd in zip(a.targets, a.bound)]
        elif isinstance(a, sets.VaryingInterval):
            P.range.append((inp[a.target], Fraction(a.min), Fraction(a.max)))
        elif isinstance(a, sets.BallBounded):
            P.ball.append(([inp[t] for t in a.targets], Fraction(a.radius)))
        elif isinstance(a, sets.Reference):
            P.ref.append(([inp[t] for t in a.targets], [Fraction(s) for s in a.start]))
        elif isinstance(a, sets.ReferenceEnvelope):
            ref = next(r for r in chains if r.name == a.reference)
            if len(a.bounds) > len(ref.targets):
                raise ClaimError(f"{a.name}: {len(a.bounds)} bounds for a Reference with "
                                 f"{len(ref.targets)} outputs")
            P.peak += [(inp[t], Fraction(bd)) for t, bd in zip(ref.targets, a.bounds)]
    if spec.horizon is not None:
        P.horizon = Fraction(spec.horizon)
    P.check()

    desc = {n: d.desc for n, d in c.flat.decls.items() if d.desc}
    for g in spec.guarantees:
        d = c.flat.decls.get(g.name)
        if d is not None and d.desc:
            desc[g.name] = d.desc
    cl = Claim(P, spec, spec_file, plant_file, c.model, spec.plant_class, desc,
               dict(x.input_kind), c)
    cl.sem = s
    cl.substituted = sorted(s.params[l] for l in dep)
    return cl


def cross_check(problem: Problem, rumoca_f: list[Expr], rumoca_params=None) -> None:
    """When rumoca's `dynacert-sem` target lands, `Problem.f` comes from its export and this
    module's substitution is the cross-check: the two must agree exactly (same trees, same
    state/input/parameter indices, same exact parameter values), else `ClaimError`."""
    if len(rumoca_f) != len(problem.f):
        raise ClaimError(f"rumoca's ODE has {len(rumoca_f)} states, the claim generator "
                         f"{len(problem.f)}")
    from .sem import same
    for i, (a, b) in enumerate(zip(problem.f, rumoca_f)):
        if not same(a, b):
            raise ClaimError(f"rumoca's right-hand side for {problem.state_names[i]} differs "
                             f"from the claim generator's:\n  rumoca: {b.to_lean()[:200]}\n"
                             f"  claim:  {a.to_lean()[:200]}")
    if rumoca_params is not None and list(rumoca_params) != list(problem.params):
        raise ClaimError("rumoca's parameter table differs from the claim generator's")
