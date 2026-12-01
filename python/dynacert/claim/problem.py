"""Python mirror of `Dynacert.Sem.Problem` (lean/Dynacert/Sem/Spec.lean).

The claim generator builds a `Problem` from the plant and spec models and renders it as the
`def problem` in Spec.lean (`Problem.to_lean`). Methods and emitters read the same object. Only
the rendered Lean is trusted; this object is untrusted bookkeeping and must render to exactly
what the Lean definitions mean.

Shape (fixed by the lead; extend only additively):

* `Expr`: a tree mirroring Lean's `Expr` constructors (`op`, `args`, and `value` for
  const/state/input/param/pow).
* `Problem`: sizes, the ODE right-hand sides, parameter ranges, initial box, input assumptions,
  guarantees, horizon, plus names (Modelica names of states, inputs, params; guarantee ids),
  which are not part of the Lean claim but are rendered in its docstring.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
from typing import Optional

# Lean constructor name -> arity of Expr children.
OPS = {
    "const": 0, "state": 0, "input": 0, "param": 0,
    "add": 2, "sub": 2, "mul": 2, "div": 2,
    "neg": 1, "pow": 1, "sqrt": 1, "sin": 1, "cos": 1, "exp": 1,
}


@dataclass(frozen=True)
class Expr:
    op: str
    args: tuple["Expr", ...] = ()
    value: Fraction | int | None = None    # const: Fraction; state/input/param: index; pow: exponent

    def __post_init__(self):
        if self.op not in OPS or len(self.args) != OPS[self.op]:
            raise ValueError(f"bad Expr {self.op}/{len(self.args)}")

    # constructors
    @staticmethod
    def const(q) -> "Expr":
        return Expr("const", value=Fraction(q))

    @staticmethod
    def state(i: int) -> "Expr":
        return Expr("state", value=int(i))

    @staticmethod
    def input(j: int) -> "Expr":
        return Expr("input", value=int(j))

    @staticmethod
    def param(k: int) -> "Expr":
        return Expr("param", value=int(k))

    def to_lean(self) -> str:
        o = self.op
        if o == "const":
            q = Fraction(self.value)
            lit = f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
            return f"(.const ({lit} : ℚ))"
        if o in ("state", "input", "param"):
            return f"(.{o} {self.value})"
        if o == "pow":
            return f"(.pow {self.args[0].to_lean()} {self.value})"
        return f"(.{o} " + " ".join(a.to_lean() for a in self.args) + ")"

    def to_sympy(self, x, w, p):
        """Evaluate symbolically; `x`, `w`, `p` are sequences of sympy symbols (or numbers)."""
        import sympy as sp
        o, a = self.op, self.args
        if o == "const":
            return sp.Rational(self.value.numerator, self.value.denominator)
        if o == "state":
            return x[self.value]
        if o == "input":
            return w[self.value]
        if o == "param":
            return p[self.value]
        f = [c.to_sympy(x, w, p) for c in a]
        return {
            "add": lambda: f[0] + f[1], "sub": lambda: f[0] - f[1], "mul": lambda: f[0] * f[1],
            "div": lambda: f[0] / f[1], "neg": lambda: -f[0], "pow": lambda: f[0] ** self.value,
            "sqrt": lambda: sp.sqrt(f[0]), "sin": lambda: sp.sin(f[0]),
            "cos": lambda: sp.cos(f[0]), "exp": lambda: sp.exp(f[0]),
        }[o]()


def _q(q) -> str:
    q = Fraction(q)
    return f"({q.numerator} : ℚ)" if q.denominator == 1 else f"({q.numerator}/{q.denominator} : ℚ)"


KINDS = ("bound", "upper", "lower")


@dataclass
class Guarantee:
    e: Expr
    kind: str                 # "bound" | "upper" | "lower"
    limit: Fraction
    id: str = ""              # requirement id (docstring only)
    name: str = ""            # spec block name (docstring only)


@dataclass
class Problem:
    n: int
    m: int
    k: int
    f: list[Expr]                                    # length n
    params: list[tuple[Fraction, Fraction]]          # length k; lo == hi for fixed values
    init: list[Optional[tuple[Fraction, Fraction]]]  # length n
    guar: list[Guarantee]
    peak: list[tuple[int, Fraction]] = field(default_factory=list)
    range: list[tuple[int, Fraction, Fraction]] = field(default_factory=list)
    ball: list[tuple[list[int], Fraction]] = field(default_factory=list)
    ref: list[tuple[list[int], list[Optional[Fraction]]]] = field(default_factory=list)
    horizon: Optional[Fraction] = None
    state_names: list[str] = field(default_factory=list)
    input_names: list[str] = field(default_factory=list)
    param_names: list[str] = field(default_factory=list)
    # Added by D15 (additive): when set, `to_lean` states `model := <model_ref>` (rumoca's
    # `<Plant>.Sem.model`, linked to the shallow lean-dae model by `<Plant>.Sem.agrees`)
    # instead of the trees in `f`, which then mirror it exactly.
    model_ref: Optional[str] = None

    @property
    def g(self) -> int:
        return len(self.guar)

    def check(self) -> None:
        assert len(self.f) == self.n and len(self.params) == self.k and len(self.init) == self.n

    def to_lean(self, name: str = "problem", by_reference: bool = True) -> str:
        """The `def` exactly as Spec.lean states it. With `model_ref` and `by_reference`,
        `model := <model_ref>`; else the trees of `f` written out."""
        self.check()
        L = []
        L.append(f"def {name} : Dynacert.Sem.Problem {self.n} {self.m} {self.k} {self.g} where")
        if self.model_ref and by_reference:
            L.append(f"  model := {self.model_ref}")
        else:
            L.append("  model := ⟨![" + ",\n      ".join(e.to_lean() for e in self.f) + "]⟩")
        L.append("  params := ![" + ", ".join(f"({_q(a)}, {_q(b)})" for a, b in self.params) + "]")
        L.append("  init := ![" + ", ".join(
            "none" if b is None else f"some ({_q(b[0])}, {_q(b[1])})" for b in self.init) + "]")
        if self.peak:
            L.append("  peak := [" + ", ".join(f"({j}, {_q(b)})" for j, b in self.peak) + "]")
        if self.range:
            L.append("  range := [" + ", ".join(f"({j}, {_q(a)}, {_q(b)})" for j, a, b in self.range) + "]")
        if self.ball:
            L.append("  ball := [" + ", ".join(f"({list(J)}, {_q(r)})" for J, r in self.ball) + "]")
        if self.ref:
            def st(s):
                return "none" if s is None else f"some {_q(s)}"
            L.append("  ref := [" + ", ".join(
                f"({list(js)}, [{', '.join(st(s) for s in ss)}])" for js, ss in self.ref) + "]")
        L.append("  guar := ![" + ",\n      ".join(
            f"{{ e := {g.e.to_lean()}, kind := .{g.kind}, limit := {_q(g.limit)} }}" for g in self.guar) + "]")
        if self.horizon is not None:
            L.append(f"  horizon := some {_q(self.horizon)}")
        return "\n".join(L)
