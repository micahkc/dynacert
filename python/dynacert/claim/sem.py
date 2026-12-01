"""rumoca's `dynacert-sem` export of the plant (docs/rumoca-dynacert-v2.md), read back.

`export(plant_file, plant_class, roots)` compiles the plant alone with DynaCert 2's rumoca and
the `dynacert_sem` target: `<Plant>/Sem.lean` (the deep model `<Plant>.Sem.model : ODE n m k`
with the theorem `agrees` linking it to the shallow lean-dae `<Plant>.Equations`),
`<Plant>.lean` (the shallow model) and `Rumoca/Prelude.lean`.

`parse(sem_text)` reads the definitions back into Python: names, exact `paramValues`,
`bind_*`/`par_*`/`alg_*` and the right-hand sides as `problem.Expr` trees, with every reference
to a `alg_*`/`par_*` definition expanded (so they compare with the claim generator's
substitution). Nothing here is trusted: the Lean file is what the claim uses.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from .problem import OPS, Expr


class SemError(RuntimeError):
    pass


@dataclass(frozen=True)
class Lit(Expr):
    """A constant with rumoca's own literal text (`0.12`, `2`), so Spec.lean writes rumoca's
    terms exactly and `problem.model = <Plant>.Sem.model` holds by `rfl` (Lean does not
    unfold `(3/25 : ℚ) = 0.12` by `rfl`). Compares equal to `Expr.const` of the same value
    (`same`)."""
    text: str = ""

    def to_lean(self) -> str:
        return f"(.const {self.text})"


@dataclass(frozen=True)
class Named(Expr):
    """A reference to rumoca's `alg_<name>`/`par_<name>` (for rendering only): the expanded
    tree, carrying the name it was written with."""
    name: str = ""


def same(a: Expr, b: Expr) -> bool:
    """Structural equality, ignoring how a constant's literal is spelled."""
    if a.op != b.op or len(a.args) != len(b.args):
        return False
    if a.op == "const":
        return Fraction(a.value) == Fraction(b.value)
    return a.value == b.value and all(same(x, y) for x, y in zip(a.args, b.args))


@dataclass
class Sem:
    plant: str                        # Modelica class (Lean namespace `<plant>.Sem`)
    files: dict                       # path -> text, as rumoca wrote them
    states: list[str]
    inputs: list[str]
    params: list[str]
    values: list[Fraction]            # paramValues
    bindings: dict = field(default_factory=dict)   # param name -> Expr (bind_*)
    derived: dict = field(default_factory=dict)    # par_* name -> Expr
    alg: dict = field(default_factory=dict)        # algebraic name -> Expr (expanded)
    f: list = field(default_factory=list)          # model.f, expanded
    # the same, as rumoca wrote them: references to earlier alg_/par_ kept as `Named` nodes
    alg_named: dict = field(default_factory=dict)
    f_named: list = field(default_factory=list)
    start: list = field(default_factory=list)
    fixed: list = field(default_factory=list)
    agrees: bool = False

    @property
    def ns(self) -> str:
        return f"{self.plant}.Sem"

    @property
    def sem_path(self) -> str:
        return f"{self.plant.replace('.', '/')}/Sem.lean"


# ---- export ----------------------------------------------------------------------------------

def export(plant_file: Path, plant_class: str, roots=()) -> Sem:
    from . import rumoca_env
    p = rumoca_env.ensure()
    import rumoca
    target = Path(p["targets"]) / "dynacert_sem"
    try:
        m = rumoca.Session(roots=[str(r) for r in roots]).load(str(plant_file),
                                                               model=plant_class)
        files = {f.path: f.content for f in m.codegen(str(target)).files}
    except Exception as e:  # noqa: BLE001  (rumoca's errors carry the reason)
        raise SemError(f"rumoca's dynacert-sem export of {plant_class} failed: {e}") from e
    s = parse(files.get(f"{plant_class.replace('.', '/')}/Sem.lean", ""), plant_class)
    s.files = files
    return s


# ---- parsing ---------------------------------------------------------------------------------

_TOK = re.compile(r"\s+|(?P<num>\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)|(?P<id>[A-Za-z_][\w.']*)"
                  r"|(?P<ctor>\.[a-z]+)|(?P<op>[()\[\]!,:/*+\-ℚ])")


def _tokens(text: str) -> list[str]:
    out, i = [], 0
    while i < len(text):
        m = _TOK.match(text, i)
        if not m:
            raise SemError(f"cannot read Sem.lean at {text[i:i + 30]!r}")
        if m.lastgroup:
            out.append(m.group())
        i = m.end()
    return out


class _P:
    def __init__(self, text, refs):
        self.t, self.i, self.refs = _tokens(text), 0, refs

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else ""

    def take(self, s=None):
        tok = self.peek()
        if s is not None and tok != s:
            raise SemError(f"expected {s!r}, found {tok!r}")
        self.i += 1
        return tok

    # ℚ terms: numbers, + - * /, parentheses, `: ℚ` ascriptions
    def q(self) -> Fraction:
        v = self.q_term()
        while self.peek() in ("+", "-"):
            op = self.take()
            w = self.q_term()
            v = v + w if op == "+" else v - w
        return v

    def q_term(self):
        v = self.q_atom()
        while self.peek() in ("*", "/"):
            op = self.take()
            w = self.q_atom()
            v = v * w if op == "*" else v / w
        return v

    def q_atom(self):
        tok = self.peek()
        if tok == "-":
            self.take()
            return -self.q_atom()
        if tok == "(":
            self.take()
            v = self.q()
            if self.peek() == ":":
                self.take()
                self.take("ℚ")
            self.take(")")
            return v
        if re.fullmatch(r"\d.*", tok):
            self.take()
            return Fraction(tok)
        raise SemError(f"not a rational term at {tok!r}")

    # Expr terms
    def expr(self) -> Expr:
        tok = self.peek()
        if tok == "(":
            self.take()
            e = self.expr_body()
            self.take(")")
            return e
        if tok.startswith("."):
            return self.expr_body()
        if tok in self.refs:
            self.take()
            return self.refs[tok]
        raise SemError(f"unknown term {tok!r} in Sem.lean")

    def expr_body(self) -> Expr:
        ctor = self.take()[1:]
        if ctor not in OPS:
            raise SemError(f"unknown Expr constructor .{ctor}")
        if ctor == "const":
            i0 = self.i
            v = self.q_atom()
            toks = self.t[i0:self.i]
            text = toks[0] if len(toks) == 1 else "(" + " ".join(toks[1:-1]) + ")"
            return Lit("const", value=Fraction(v), text=text)
        if ctor in ("state", "input", "param"):
            return Expr(ctor, value=int(self.take()))
        if ctor == "pow":
            a = self.expr()
            return Expr("pow", (a,), value=int(self.take()))
        return Expr(ctor, tuple(self.expr() for _ in range(OPS[ctor])))

    def vector(self, item):
        self.take("!")
        self.take("[")
        out = []
        while self.peek() != "]":
            out.append(item())
            if self.peek() == ",":
                self.take()
        self.take("]")
        return out


def _strings(text: str, name: str) -> list[str]:
    m = re.search(rf"^def {name} : List String := \[(.*)\]$", text, re.M)
    return re.findall(r'"((?:[^"\\]|\\.)*)"', m.group(1)) if m else []


def _body(text: str, start: int) -> str:
    """The term after `:=` (or `f :=`) up to the next top-level command."""
    nxt = re.compile(r"^(?:/--|/-!|def |noncomputable |theorem |end |namespace |open |@\[)",
                     re.M).search(text, start)
    return text[start:nxt.start() if nxt else len(text)]


def parse(text: str, plant: str) -> Sem:
    if not text:
        raise SemError(f"rumoca wrote no {plant}/Sem.lean")
    s = Sem(plant, {}, _strings(text, "stateNames"), _strings(text, "inputNames"),
            _strings(text, "paramNames"), [])
    n, k = len(s.states), len(s.params)
    refs: dict[str, Expr] = {}
    named: dict[str, Expr] = {}
    for m in re.finditer(r"^def ((?:bind|par|alg)_[\w']+) : Expr :=", text, re.M):
        name = m.group(1)
        e = _P(_body(text, m.end()), refs).expr()
        kind, var = name.split("_", 1)
        if kind == "bind":
            s.bindings[var] = e          # not expanded into f: the parameter keeps its index
        else:
            refs[name] = e               # par_ and alg_ are substituted wherever they appear
            (s.derived if kind == "par" else s.alg)[var] = e
            s.alg_named[var] = _P(_body(text, m.end()), named).expr()
            named[name] = Named(e.op, e.args, e.value, name=var)
    m = re.search(r"^def paramValues : Fin \d+ → ℚ :=", text, re.M)
    if m and k:
        s.values = _vector_q(_body(text, m.end()))
    m = re.search(r"^def model : ODE \d+ \d+ \d+ where\s*f :=", text, re.M)
    if not m:
        raise SemError(f"{plant}/Sem.lean has no `def model`")
    p = _P(_body(text, m.end()), refs)
    s.f = p.vector(p.expr)
    p = _P(_body(text, m.end()), named)
    s.f_named = p.vector(p.expr)
    m = re.search(r"^def start : Fin \d+ → Expr :=", text, re.M)
    if m:
        p = _P(_body(text, m.end()), refs)
        s.start = p.vector(p.expr)
    m = re.search(r"^def fixed : Fin \d+ → Bool := !\[(.*)\]", text, re.M)
    if m:
        s.fixed = [x.strip() == "true" for x in m.group(1).split(",") if x.strip()]
    s.agrees = re.search(r"^theorem agrees\b", text, re.M) is not None
    if len(s.f) != n or len(s.values) != k:
        raise SemError(f"{plant}/Sem.lean: {len(s.f)} right-hand sides for {n} states, "
                       f"{len(s.values)} values for {k} parameters")
    return s


def _vector_q(body: str) -> list[Fraction]:
    p = _P(body, {})
    p.take("!")
    p.take("[")
    out = []
    while p.peek() != "]":
        out.append(p.q_atom())
        if p.peek() == ",":
            p.take()
    return out


def subst_params(e: Expr, by: dict[int, Expr]) -> Expr:
    """Replace `.param l` by `by[l]` (recursively: a binding may name another bound one)."""
    if e.op == "param" and e.value in by:
        return subst_params(by[e.value], by)
    if not e.args:
        return e
    return Expr(e.op, tuple(subst_params(a, by) for a in e.args), e.value)
