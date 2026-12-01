"""Spec.lean's `def problem`, written readably (`render.READABLE`, env DYNACERT_READABLE_SPEC=1).

The term is the same as `Problem.to_lean`'s: `sem%` (lean/Dynacert/Sem/Notation.lean) turns
arithmetic into `Expr` constructors and unfolds the variable abbreviations, so the elaborated
`problem` is the identical constructor term and `problem_model … := rfl` still holds.

    namespace MassSpringDamperSpec.Vars
    abbrev x : Dynacert.Sem.Expr := .state 0  -- plant.x  Position [m]
    ...
    abbrev F : Dynacert.Sem.Expr := sem% -(kp * x) - kd * v  -- plant.F  Control force [N]
    end MassSpringDamperSpec.Vars

    open MassSpringDamperSpec.Vars in
    def problem : Dynacert.Sem.Problem 2 1 5 1 where
      model := ⟨![sem% v,
        sem% (F + d - c * v - k * x) / m]⟩
      params := ![((1 : ℚ), (1 : ℚ)),  -- m = 1  Mass [kg]
      ...
"""

from __future__ import annotations

import re
from fractions import Fraction

from .problem import Expr, _q
from .sem import Lit, Named

KEYWORDS = {
    "abbrev", "at", "axiom", "by", "calc", "class", "def", "deriving", "do", "else", "end",
    "example", "export", "extends", "for", "from", "fun", "have", "if", "import", "in",
    "inductive", "infix", "instance", "let", "local", "macro", "match", "mut", "namespace",
    "nomatch", "nofun", "notation", "open", "partial", "private", "protected", "renaming",
    "return", "section", "show", "structure", "suffices", "syntax", "then", "theorem", "try",
    "unless", "universe", "variable", "where", "with", "Prop", "Sort", "Type",
    # sem% function names and the notation's own names
    "sqrt", "sin", "cos", "exp", "sem", "Expr", "problem",
}

PREC = {"add": 65, "sub": 65, "mul": 70, "div": 70, "neg": 75, "pow": 80}
SYM = {"add": "+", "sub": "-", "mul": "*", "div": "/"}
ATOM = 1024


def ident(name: str) -> str:
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", name) and name not in KEYWORDS:
        return name
    return f"«{name}»"


def _const(e: Expr) -> str:
    if isinstance(e, Lit) and re.fullmatch(r"\d+(\.\d+)?([eE][+-]?\d+)?", e.text):
        return e.text                         # rumoca's literal, as written
    q = Fraction(e.value)
    if q.denominator == 1 and q >= 0 and not isinstance(e, Lit):
        return str(q.numerator)               # `.const n` elaborates as `(n : ℚ)` does
    return f"⟪{e.to_lean()}⟫"


def show(e: Expr, names) -> tuple[str, int]:
    """sem% text of `e` and its precedence. `names(op, index)` names a variable."""
    if isinstance(e, Named):
        return ident(e.name), ATOM
    o = e.op
    if o == "const":
        s = _const(e)
        return s, ATOM
    if o in ("state", "input", "param"):
        return ident(names(o, e.value)), ATOM
    if o in ("sqrt", "sin", "cos", "exp"):
        return f"{o}({show(e.args[0], names)[0]})", ATOM
    if o == "pow":
        s, p = show(e.args[0], names)
        return (f"({s})" if p < ATOM else s) + f" ^ {e.value}", PREC["pow"]
    if o == "neg":
        s, p = show(e.args[0], names)
        return "-" + (f"({s})" if p <= PREC["neg"] else s), PREC["neg"]
    op = PREC[o]
    a, pa = show(e.args[0], names)
    b, pb = show(e.args[1], names)
    a = f"({a})" if pa < op else a
    b = f"({b})" if pb <= op or e.args[1].op == "neg" else b
    return f"{a} {SYM[o]} {b}", op


def problem_lean(claim, name: str = "problem") -> str:
    """The Vars namespace and the readable `def problem` (without its docstring)."""
    P, s = claim.problem, getattr(claim, "sem", None)
    pre = claim.spec.plant + "."
    local = lambda n: n[len(pre):] if n.startswith(pre) else n   # noqa: E731
    S, W, K = ([local(n) for n in L] for L in (P.state_names, P.input_names, P.param_names))
    ns = f"{claim.model.rsplit('.', 1)[-1]}.Vars"
    d = claim.descriptions

    def names(op, i):
        return {"state": S, "input": W, "param": K}[op][i]

    def txt(e):
        return show(e, names)[0]

    def note(full):
        return f"{full}  {d[full]}" if d.get(full) else full

    L = [f"namespace {ns}", ""]
    for title, op, full, short in (("States", "state", P.state_names, S),
                                   ("Inputs", "input", P.input_names, W),
                                   ("Parameters", "param", P.param_names, K)):
        if not full:
            continue
        L.append(f"/-! {title} (`Expr.{op} i`). -/")
        for i, (f_, n) in enumerate(zip(full, short)):
            L.append(f"abbrev {ident(n)} : Dynacert.Sem.Expr := .{op} {i}  -- {note(f_)}")
        L.append("")
    use_alg = s is not None and P.model_ref is not None and s.alg_named
    if use_alg:
        L.append(f"/-! Algebraic variables, substituted, in dependency order (rumoca's\n"
                 f"`{s.ns}.alg_*`). -/")
        for v, e in s.alg_named.items():
            L.append(f"abbrev {ident(v)} : Dynacert.Sem.Expr := sem% {txt(e)}  -- "
                     f"{note(pre + v)}")
        L.append("")
    L += [f"end {ns}", ""]

    f = s.f_named if use_alg else P.f
    D = [f"def {name} : Dynacert.Sem.Problem {P.n} {P.m} {P.k} {P.g} where"]
    D.append("  model := ⟨![" + ",\n      ".join(f"sem% {txt(e)}" for e in f) + "]⟩")
    D.append(_listing("params", "![", [
        (f"({_q(lo)}, {_q(hi)})", f"{K[l]} " + (f"= {_n(lo)}" if lo == hi else
                                                f"∈ [{_n(lo)}, {_n(hi)}]"))
        for l, (lo, hi) in enumerate(P.params)]))
    D.append(_listing("init", "![", [
        ("none", f"{S[i]}(0) free") if b is None else
        (f"some ({_q(b[0])}, {_q(b[1])})",
         f"{S[i]}(0) = {_n(b[0])}" if b[0] == b[1] else
         f"{_n(b[0])} ≤ {S[i]}(0) ≤ {_n(b[1])}")
        for i, b in enumerate(P.init)]))
    if P.peak:
        D.append(_listing("peak", "[", [(f"({j}, {_q(b)})", f"|{W[j]}| ≤ {_n(b)} a.e.")
                                        for j, b in P.peak]))
    if P.range:
        D.append(_listing("range", "[", [(f"({j}, {_q(a)}, {_q(b)})",
                                          f"{_n(a)} ≤ {W[j]} ≤ {_n(b)} a.e.")
                                         for j, a, b in P.range]))
    if P.ball:
        D.append(_listing("ball", "[", [(f"({list(J)}, {_q(r)})",
                                         " + ".join(f"{W[j]}²" for j in J) + f" ≤ {_n(r)}²")
                                        for J, r in P.ball]))
    if P.ref:
        def st(x):
            return "none" if x is None else f"some {_q(x)}"
        D.append(_listing("ref", "[", [
            (f"({list(js)}, [{', '.join(st(x) for x in ss)}])",
             " → ".join(W[j] for j in js) + " (each the derivative of the one before)")
            for js, ss in P.ref]))
    D.append(_listing("guar", "![", [
        (f"{{ e := sem% {txt(g.e)}, kind := .{g.kind}, limit := {_q(g.limit)} }}",
         f"{g.id} ({g.name})") for g in P.guar]))
    if P.horizon is not None:
        D.append(f"  horizon := some {_q(P.horizon)}")
    return "\n".join(L), f"open {ns} in", "\n".join(D)


def _n(q) -> str:
    from .render import num
    return num(q)


def _listing(field: str, open_: str, items: list[tuple[str, str]]) -> str:
    """`field := ![a,  -- note` one entry per line, the closing bracket after the last."""
    close = "]"
    if not items:
        return f"  {field} := {open_}{close}"
    out = [f"  {field} := {open_}"]
    for k, (term, note) in enumerate(items):
        last = k == len(items) - 1
        out.append(f"    {term}{close if last else ','}  -- {note}")
    return "\n".join(out)
