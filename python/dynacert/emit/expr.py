"""`claim.problem.Expr` <-> sympy, and Expr rendering as real-valued Lean terms.

Untrusted bookkeeping. Symbols: states `x0 … x{n-1}`, inputs `w0 …`, parameters `p0 …`
(`symbols(n, m, k)`). `to_sympy` keeps parameters symbolic unless `pvals` substitutes them (a
parameter fixed by the problem, `lo = hi`, is substituted by `fixed_params`).

`from_sympy` turns a sympy expression over named symbols into an `Expr` tree, keeping the
structure readable: `a + (-1)·b` becomes `sub`, `(-1)·a` becomes `neg`, `a^(1/2)` becomes `sqrt`,
`a^(-k)` becomes `1 / a^k`.
"""

from __future__ import annotations

from fractions import Fraction

import sympy as sp

from ..claim.problem import Expr, Problem


def symbols(n: int, m: int, k: int):
    xs = sp.symbols(f"x0:{n}", real=True) if n else ()
    ws = sp.symbols(f"w0:{m}", real=True) if m else ()
    ps = sp.symbols(f"p0:{k}", real=True) if k else ()
    return list(xs), list(ws), list(ps)


def fixed_params(P: Problem) -> dict[int, Fraction]:
    """Parameters the problem fixes (`lo = hi`): index -> value."""
    return {l: Fraction(lo) for l, (lo, hi) in enumerate(P.params) if Fraction(lo) == Fraction(hi)}


def rat(q) -> sp.Rational:
    q = Fraction(q)
    return sp.Rational(q.numerator, q.denominator)


def to_sympy(e: Expr, xs, ws, ps):
    return e.to_sympy(xs, ws, ps)


def problem_sympy(P: Problem, subs_fixed: bool = True):
    """`(xs, ws, ps, f, guar)`: sympy right-hand sides and guarantee expressions, with fixed
    parameters substituted when `subs_fixed`."""
    xs, ws, ps = symbols(P.n, P.m, P.k)
    pv = list(ps)
    if subs_fixed:
        for l, v in fixed_params(P).items():
            pv[l] = rat(v)
    f = [e.to_sympy(xs, ws, pv) for e in P.f]
    g = [gg.e.to_sympy(xs, ws, pv) for gg in P.guar]
    return xs, ws, ps, f, g


def from_sympy(e, leaf) -> Expr:
    """`leaf(symbol) -> Expr` maps each free symbol (state/input/param/inlined algebraic)."""
    e = sp.sympify(e)
    if e.is_Symbol:
        return leaf(e)
    if e.is_Rational:
        return Expr.const(Fraction(int(e.p), int(e.q)))
    if e.is_Float:
        r = sp.nsimplify(e, rational=True)
        return Expr.const(Fraction(int(r.p), int(r.q)))
    if isinstance(e, sp.Add):
        args = list(e.args)
        # positive terms first so a trailing negative term renders as `sub`
        out = from_sympy(args[0], leaf)
        for a in args[1:]:
            c, rest = a.as_coeff_Mul()
            if c == -1:
                out = Expr("sub", (out, from_sympy(rest, leaf)))
            else:
                out = Expr("add", (out, from_sympy(a, leaf)))
        return out
    if isinstance(e, sp.Mul):
        args = list(e.args)
        if args[0] == -1:
            rest = sp.Mul(*args[1:], evaluate=False) if len(args) > 2 else args[1]
            return Expr("neg", (from_sympy(rest, leaf),))
        out = from_sympy(args[0], leaf)
        for a in args[1:]:
            if isinstance(a, sp.Pow) and a.exp.is_Integer and a.exp < 0:
                den = a.base if a.exp == -1 else sp.Pow(a.base, -a.exp, evaluate=False)
                out = Expr("div", (out, from_sympy(den, leaf)))
            else:
                out = Expr("mul", (out, from_sympy(a, leaf)))
        return out
    if isinstance(e, sp.Pow):
        b, x = e.base, e.exp
        if x == sp.Rational(1, 2):
            return Expr("sqrt", (from_sympy(b, leaf),))
        if x.is_Integer and x > 0:
            return Expr("pow", (from_sympy(b, leaf),), int(x))
        if x.is_Integer and x < 0:
            den = b if x == -1 else sp.Pow(b, -x, evaluate=False)
            return Expr("div", (Expr.const(1), from_sympy(den, leaf)))
        raise ValueError(f"unsupported power {e}")
    for fn, op in ((sp.sin, "sin"), (sp.cos, "cos"), (sp.exp, "exp")):
        if isinstance(e, fn):
            return Expr(op, (from_sympy(e.args[0], leaf),))
    raise ValueError(f"unsupported sympy node {type(e).__name__}: {e}")


# ------------------------------------------------------------------------------------------
# Lean rendering of sympy expressions over the problem symbols, as real terms
# ------------------------------------------------------------------------------------------

def lean_real(e, names: dict) -> str:
    """A Lean `ℝ` term for a sympy expression; `names` maps each symbol to its Lean term
    (e.g. `x0 -> "x 0"`). Rationals become `(a/b : ℝ)`."""
    e = sp.sympify(e)
    if e.is_Symbol:
        return f"({names[e]})"
    if e.is_Rational:
        q = Fraction(int(e.p), int(e.q))
        s = f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"
        return f"({s} : ℝ)"
    if isinstance(e, sp.Add):
        return "(" + " + ".join(lean_real(a, names) for a in e.args) + ")"
    if isinstance(e, sp.Mul):
        return "(" + " * ".join(lean_real(a, names) for a in e.args) + ")"
    if isinstance(e, sp.Pow):
        if e.exp == sp.Rational(1, 2):
            return f"(Real.sqrt {lean_real(e.base, names)})"
        if e.exp.is_Integer and e.exp > 0:
            return f"({lean_real(e.base, names)} ^ {int(e.exp)})"
        if e.exp.is_Integer and e.exp < 0:
            return f"(1 / {lean_real(e.base, names)} ^ {int(-e.exp)})"
    for fn, op in ((sp.sin, "Real.sin"), (sp.cos, "Real.cos"), (sp.exp, "Real.exp")):
        if isinstance(e, fn):
            return f"({op} {lean_real(e.args[0], names)})"
    raise ValueError(f"cannot render {e}")


def lin(e: Expr, n: int):
    """Mirror of Lean `Expr.lin n` (lean/Dynacert/Sem/Output.lean): `(v, d)` with
    `e = Σ vᵢ xᵢ + d`, or None. Same cases, same order, so `rfl`/`decide` agrees."""
    o, a = e.op, e.args
    if o == "const":
        return [Fraction(0)] * n, Fraction(e.value)
    if o == "state":
        v = [Fraction(0)] * n
        if e.value < n:
            v[e.value] = Fraction(1)
        return v, Fraction(0)
    if o in ("add", "sub"):
        l, r = lin(a[0], n), lin(a[1], n)
        if l is None or r is None:
            return None
        s = 1 if o == "add" else -1
        return [x + s * y for x, y in zip(l[0], r[0])], l[1] + s * r[1]
    if o == "neg":
        l = lin(a[0], n)
        return None if l is None else ([-x for x in l[0]], -l[1])
    if o == "mul":
        if a[0].op == "const":
            l = lin(a[1], n)
            c = Fraction(a[0].value)
            return None if l is None else ([c * x for x in l[0]], c * l[1])
        if a[1].op == "const":
            l = lin(a[0], n)
            c = Fraction(a[1].value)
            return None if l is None else ([c * x for x in l[0]], l[1] * c)
        return None
    if o == "div" and a[1].op == "const":
        l = lin(a[0], n)
        c = Fraction(a[1].value)
        if l is None:
            return None
        ci = 1 / c if c != 0 else Fraction(0)
        return [ci * x for x in l[0]], (l[1] / c if c != 0 else Fraction(0))
    return None


# ------------------------------------------------------------------------------------------
# Mirror of `Sem.Expr.range` (lean/Dynacert/Sem/Domain.lean): rational interval arithmetic.
# Same cases, same formulas, so `decide` reproduces the value computed here.
# ------------------------------------------------------------------------------------------

def _iv_add(I, J):
    return None if I is None or J is None else (I[0] + J[0], I[1] + J[1])


def _iv_neg(I):
    return None if I is None else (-I[1], -I[0])


def _iv_mul(I, J):
    if I is None or J is None:
        return None
    (a, b), (c, d) = I, J
    return (min(min(a * c, a * d), min(b * c, b * d)), max(max(a * c, a * d), max(b * c, b * d)))


def _iv_inv(I):
    if I is None:
        return None
    a, b = I
    return (1 / b, 1 / a) if (a > 0 or b < 0) else None


def _iv_pow(I, e):
    if e == 0:
        return (Fraction(1), Fraction(1))
    if I is None:
        return None
    a, b = I
    if e % 2 == 0:
        if a >= 0:
            return (a ** e, b ** e)
        if b <= 0:
            return (b ** e, a ** e)
        return (Fraction(0), max(a ** e, b ** e))
    return (a ** e, b ** e)


def _iv_sqrt(I):
    return None if I is None else (Fraction(0), max(Fraction(1), I[1]))


def _getd(bx, i):
    return bx[i] if 0 <= i < len(bx) else None


def range_(e: Expr, bx, bw=(), bp=()):
    o, a = e.op, e.args
    if o == "const":
        q = Fraction(e.value)
        return (q, q)
    if o == "state":
        return _getd(bx, e.value)
    if o == "input":
        return _getd(bw, e.value)
    if o == "param":
        return _getd(bp, e.value)
    r = [range_(c, bx, bw, bp) for c in a]
    if o == "add":
        return _iv_add(r[0], r[1])
    if o == "sub":
        return _iv_add(r[0], _iv_neg(r[1]))
    if o == "mul":
        return _iv_mul(r[0], r[1])
    if o == "div":
        return _iv_mul(r[0], _iv_inv(r[1]))
    if o == "neg":
        return _iv_neg(r[0])
    if o == "pow":
        return _iv_pow(r[0], e.value)
    if o == "sqrt":
        return _iv_sqrt(r[0])
    if o in ("sin", "cos"):
        return (Fraction(-1), Fraction(1))
    return None


def dom_ok(e: Expr, bx, bp=()) -> bool:
    """Mirror of `Expr.domOk bx bp` (inputs unbounded)."""
    o, a = e.op, e.args
    if o in ("const", "state", "input", "param"):
        return True
    if o in ("add", "sub", "mul"):
        return dom_ok(a[0], bx, bp) and dom_ok(a[1], bx, bp)
    if o == "div":
        r = range_(a[1], bx, (), bp)
        return dom_ok(a[0], bx, bp) and dom_ok(a[1], bx, bp) and r is not None and (
            r[0] > 0 or r[1] < 0)
    if o == "sqrt":
        r = range_(a[0], bx, (), bp)
        return dom_ok(a[0], bx, bp) and r is not None and r[0] > 0
    return dom_ok(a[0], bx, bp)
