"""Read a spec model: the DynaCert blocks it instantiates and what each is bound to.

`load(path, model=None) -> Spec` compiles the spec model with rumoca (Python binding) and
returns the `dynacert.spec.sets` objects: one per `DynaCert.Assume` / `DynaCert.Guarantee`
block instance, with its parameters and the plant-side names it is bound to. Untrusted, like
all of Python: the claim (Spec.lean) is generated from the spec model itself.

How it works (docs/spec-library.md, "Recognition"):

* rumoca compiles the spec model once and gives two views of the same flattened model: the
  DAE as data (`Model.to_dict()`: variables with declaration spans and the source text) and
  the flat Modelica (`render("flat-modelica")`: declarations with bindings and modifiers,
  equations, with flattened names such as `'plant.x'`).
* Recognition is by class provenance (decision 5): a component is a block when its class is
  exactly one of `DynaCert.Assume.*`, `DynaCert.Guarantee.*`, `DynaCert.Horizon`; a spec
  modifies their parameters only (R4). See `dynacert.claim.provenance`.
* Parameters (`c.min`, `x0.nominal`, ...) are evaluated exactly (Fractions) from the flat
  bindings.
* Targets: a block output is bound to the plant by a binding (`plant(c = c.value)` gives
  `plant.c = c.value`), a start value (`x(start = x0.value[1])`), or an equation
  (`plant.x_ref = ref.y[1]`; `connect(d.y, plant.d)` flattens to one). That plant-side name is
  the target. An output used any other way (`plant.u = 2*d.y`) is its own target (`d.y`).
* A guarantee's input is set by an equation (`e.u = plant.x - ref.y[1]`) or a binding. Its
  target is the plant variable when the input is an alias of one (`e.u = plant.e`), else the
  input's own name (`e.u`), with the expression in plant-side names in
  `Spec.expressions["e.u"]` (`plant.x - plant.x_ref`). The front end (`dynacert.frontend`)
  gives the Python model a variable of that name.
"""

from __future__ import annotations

import os
import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from . import sets

LIBRARY_VERSION = "0.1.0"
REPO = Path(__file__).resolve().parents[3]
LIBRARY = Path(os.environ.get("DYNACERT_LIBRARY", REPO / "modelica" / "DynaCert"))

# block kind -> (name of its interface variable, role)
KINDS = {
    "Assume.Interval": ("value", "assume"),
    "Assume.VaryingInterval": ("y", "assume"),
    "Assume.Box": ("value", "assume"),
    "Assume.PeakBounded": ("y", "assume"),
    "Assume.BallBounded": ("y", "assume"),
    "Assume.Reference": ("y", "assume"),
    "Assume.ReferenceEnvelope": ("u", "input"),
    "Guarantee.Bound": ("u", "input"),
    "Guarantee.Upper": ("u", "input"),
    "Guarantee.Lower": ("u", "input"),
    "Horizon": ("value", "assume"),
}


class SpecError(Exception):
    """The spec model is not a well-formed DynaCert spec."""


# ---- Modelica tokens and expressions (rumoca's flat Modelica) -------------------------------

_TOKEN = re.compile(r"""
    (?P<ws>\s+|//[^\n]*|/\*.*?\*/)
  | (?P<str>"(?:[^"\\]|\\.)*")
  | (?P<q>'(?:[^'\\]|\\.)*')
  | (?P<num>(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?)
  | (?P<bare>[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*(?:\[\d+(?:,\d+)*\]\.[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*)+)
  | (?P<id>[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*)
  | (?P<op>==|<>|<=|>=|:=|\.\+|\.-|\.\*|\./|\.\^|[-+*/^(){}\[\],;=<>:])
""", re.X | re.S)

KEYWORDS = {"if", "then", "elseif", "else", "for", "in", "loop", "end", "and", "or", "not",
            "true", "false", "equation", "initial", "algorithm", "protected", "public",
            "each", "final", "when", "annotation", "class", "model", "block", "connect"}


def tokenize(text: str) -> list[tuple[str, str]]:
    out, pos = [], 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise SpecError(f"cannot read rumoca's flat Modelica at: {text[pos:pos + 40]!r}")
        pos = m.end()
        kind = m.lastgroup
        if kind == "ws":
            continue
        tok = m.group()
        if kind == "id" and tok in KEYWORDS:
            kind = "kw"
        out.append((kind, tok))
    return out


class Parser:
    """Recursive descent over flat Modelica tokens. Expressions are tuples:

    ('num', Fraction) ('str', s) ('bool', b) ('name', flat name) ('id', dotted identifier)
    ('sub', base, [index exprs]) ('call', function, [args]) ('array', [elems])
    ('comp', expr, [(var, range)]) ('range', start, stop, step|None)
    ('if', [(cond, value), ...], else) ('bin', op, a, b) ('un', op, a)
    """

    def __init__(self, tokens):
        self.t, self.i = tokens, 0

    def peek(self, k=0):
        j = self.i + k
        return self.t[j] if j < len(self.t) else ("eof", "")

    def at(self, text, k=0):
        return self.peek(k)[1] == text and self.peek(k)[0] in ("op", "kw")

    def next(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, text):
        tok = self.next()
        if tok[1] != text:
            raise SpecError(f"expected {text!r}, found {tok[1]!r}")
        return tok

    # expressions
    def expr(self):
        if self.at("if"):
            self.next()
            arms = [(self.expr(), None)]
            self.expect("then")
            arms[-1] = (arms[-1][0], self.expr())
            while self.at("elseif"):
                self.next()
                c = self.expr()
                self.expect("then")
                arms.append((c, self.expr()))
            self.expect("else")
            return ("if", arms, self.expr())
        return self.logical_or()

    def range_expr(self):
        a = self.expr()
        if self.at(":"):
            self.next()
            b = self.expr()
            if self.at(":"):
                self.next()
                return ("range", a, self.expr(), b)
            return ("range", a, b, None)
        return a

    def logical_or(self):
        a = self.logical_and()
        while self.at("or"):
            self.next()
            a = ("bin", "or", a, self.logical_and())
        return a

    def logical_and(self):
        a = self.logical_not()
        while self.at("and"):
            self.next()
            a = ("bin", "and", a, self.logical_not())
        return a

    def logical_not(self):
        if self.at("not"):
            self.next()
            return ("un", "not", self.logical_not())
        return self.relation()

    def relation(self):
        a = self.arith()
        if self.peek()[0] == "op" and self.peek()[1] in ("==", "<>", "<", "<=", ">", ">="):
            op = self.next()[1]
            return ("bin", op, a, self.arith())
        return a

    def arith(self):
        if self.peek()[1] in ("-", "+") and self.peek()[0] == "op":
            op = self.next()[1]
            a = self.term()
            a = ("un", op, a)
        else:
            a = self.term()
        while self.peek()[0] == "op" and self.peek()[1] in ("+", "-", ".+", ".-"):
            op = self.next()[1]
            a = ("bin", op, a, self.term())
        return a

    def term(self):
        a = self.factor()
        while self.peek()[0] == "op" and self.peek()[1] in ("*", "/", ".*", "./"):
            op = self.next()[1]
            a = ("bin", op, a, self.factor())
        return a

    def factor(self):
        a = self.postfix()
        if self.peek()[0] == "op" and self.peek()[1] in ("^", ".^"):
            op = self.next()[1]
            if self.peek()[1] in ("-", "+") and self.peek()[0] == "op":
                u = self.next()[1]
                return ("bin", op, a, ("un", u, self.postfix()))
            return ("bin", op, a, self.postfix())
        return a

    def postfix(self):
        a = self.primary()
        while self.at("["):
            self.next()
            idx = [self.range_expr()]
            while self.at(","):
                self.next()
                idx.append(self.range_expr())
            self.expect("]")
            a = ("sub", a, idx)
        return a

    def args(self, close):
        out = []
        if self.at(close):
            self.next()
            return out, None
        first = self.expr()
        if self.at("for"):      # array comprehension / reduction
            self.next()
            iters = [self.iterator()]
            while self.at(","):
                self.next()
                iters.append(self.iterator())
            self.expect(close)
            return [first], iters
        out.append(first)
        while self.at(","):
            self.next()
            out.append(self.expr())
        self.expect(close)
        return out, None

    def iterator(self):
        var = self.next()[1]
        self.expect("in")
        return var, self.range_expr()

    def primary(self):
        kind, tok = self.next()
        if kind == "num":
            return ("num", Fraction(tok))
        if kind == "str":
            return ("str", tok[1:-1])
        if kind == "q":
            return ("name", tok[1:-1])
        if kind == "bare":                  # gust[1].bound (unquoted flattened name)
            return ("name", tok)
        if kind == "kw" and tok in ("true", "false"):
            return ("bool", tok == "true")
        if kind == "id" or (kind == "kw" and tok == "initial"):
            if self.at("("):
                self.next()
                args, iters = self.args(")")
                if iters is not None:
                    return ("call", tok, [("comp", args[0], iters)])
                return ("call", tok, args)
            return ("id", tok)
        if tok == "(":
            e = self.expr()
            if self.at(","):            # output-expression list: keep the first
                while not self.at(")"):
                    self.next()
            self.expect(")")
            return e
        if tok == "{":
            args, iters = self.args("}")
            return ("comp", args[0], iters) if iters is not None else ("array", args)
        if tok == "[":                  # matrix constructor [a, b; c, d]
            rows, row = [], [self.expr()]
            while not self.at("]"):
                sep = self.next()[1]
                if sep == ";":
                    rows.append(("array", row))
                    row = []
                row.append(self.expr())
            self.next()
            rows.append(("array", row))
            return ("array", rows) if len(rows) > 1 else rows[0]
        raise SpecError(f"unexpected token {tok!r} in rumoca's flat Modelica")


# ---- the flat model ------------------------------------------------------------------------

@dataclass
class Decl:
    name: str
    prefixes: list[str]
    type: str
    dims: list
    mods: list                  # [(each, attribute, expr)]
    binding: object
    desc: str | None
    protected: bool = False

    def mod(self, attr):
        for _, a, e in self.mods:
            if a == attr:
                return e
        return None

    @property
    def parameter(self) -> bool:
        return "parameter" in self.prefixes or "constant" in self.prefixes


@dataclass
class Flat:
    name: str
    decls: dict[str, Decl]
    equations: list             # ('eq', lhs, rhs) | ('for', iters, [eqs]) | ('if', ...) | ('stmt', call)
    initial: list


PREFIXES = {"final", "parameter", "constant", "discrete", "input", "output", "flow", "stream",
            "inner", "outer", "replaceable", "redeclare"}


def parse_flat(text: str) -> Flat:
    p = Parser(tokenize(text))
    while p.peek()[1] not in ("class", "model", "block"):
        p.next()
    p.next()
    name = p.next()[1]
    if p.peek()[0] == "str":
        p.next()
    decls, eqs, init = {}, [], []
    section, protected = "decl", False
    while p.peek()[0] != "eof":
        k, tok = p.peek()
        if k == "kw" and tok == "end" and p.peek(1)[1] == name:
            break
        if k == "kw" and tok in ("protected", "public"):
            protected = tok == "protected"
            p.next()
            continue
        if k == "kw" and tok == "equation":
            p.next()
            section = "eq"
            continue
        if k == "kw" and tok == "initial" and p.peek(1)[1] == "equation":
            p.next()
            p.next()
            section = "init"
            continue
        if k == "kw" and tok == "algorithm" or (tok == "initial" and p.peek(1)[1] == "algorithm"):
            raise SpecError("algorithm sections are not supported in a spec model")
        if k == "kw" and tok == "annotation":
            _skip_statement(p)
            continue
        if section == "decl":
            d = _decl(p)
            d.protected = protected
            decls[d.name] = d
        else:
            (eqs if section == "eq" else init).append(_equation(p))
    # rumoca 0.10.3 quotes flattened names ('plant.x'); the dynacert-v2 build writes them bare
    # (plant.x), which tokenizes as a dotted identifier: make declared ones names
    fix = lambda e: _declared_names(e, decls)   # noqa: E731
    eqs, init = [fix(e) for e in eqs], [fix(e) for e in init]
    for d in decls.values():
        d.binding = fix(d.binding)
        d.mods = [(each, a, fix(e)) for each, a, e in d.mods]
        d.dims = [fix(x) for x in d.dims]
    return Flat(name, decls, eqs, init)


def _declared_names(e, decls):
    if isinstance(e, list):
        return [_declared_names(x, decls) for x in e]
    if not isinstance(e, tuple) or not e:
        return e
    if e[0] == "id" and e[1] in decls:
        return ("name", e[1])
    if e[0] in ("num", "str", "bool", "name", "id"):
        return e
    if e[0] == "for":                      # ('for', [(var, range)], body)
        return ("for", [(v, _declared_names(r, decls)) for v, r in e[1]],
                _declared_names(e[2], decls))
    if e[0] == "comp":                     # ('comp', body, [(var, range)])
        return ("comp", _declared_names(e[1], decls),
                [(v, _declared_names(r, decls)) for v, r in e[2]])
    if e[0] == "ifeq":
        return ("ifeq", [(_declared_names(c, decls), _declared_names(b, decls))
                         for c, b in e[1]])
    if e[0] == "if":
        return ("if", [(_declared_names(c, decls), _declared_names(v, decls))
                       for c, v in e[1]], _declared_names(e[2], decls))
    return tuple(x if isinstance(x, str) else _declared_names(x, decls) for x in e)


def _skip_statement(p):
    depth = 0
    while True:
        k, tok = p.next()
        if k == "eof":
            return
        if tok in ("(", "{", "["):
            depth += 1
        elif tok in (")", "}", "]"):
            depth -= 1
        elif tok == ";" and depth == 0:
            return


def _decl(p) -> Decl:
    prefixes = []
    while p.peek()[1] in PREFIXES:
        prefixes.append(p.next()[1])
    typ = p.next()[1]
    dims = []
    if p.at("["):
        p.next()
        dims.append(p.range_expr() if not p.at(":") else ("id", ":"))
        while p.at(","):
            p.next()
            dims.append(p.range_expr())
        p.expect("]")
    kind, tok = p.next()
    if kind not in ("q", "id", "bare"):
        raise SpecError(f"expected a component name in rumoca's flat Modelica, found {tok!r}")
    name = tok[1:-1] if kind == "q" else tok
    mods = []
    if p.at("("):
        p.next()
        while not p.at(")"):
            each = False
            while p.peek()[1] in ("each", "final"):
                each = each or p.next()[1] == "each"
            attr = p.next()[1]
            if p.at("("):        # nested modification: not used by rumoca's flat output
                _skip_balanced(p)
                expr = None
            else:
                p.expect("=")
                expr = p.expr()
            mods.append((each, attr, expr))
            if p.at(","):
                p.next()
        p.expect(")")
    binding = None
    if p.at("="):
        p.next()
        binding = p.expr()
    desc = None
    if p.peek()[0] == "str":
        desc = p.next()[1][1:-1]
    if p.at("annotation"):
        p.next()
        _skip_balanced(p)
    p.expect(";")
    return Decl(name, prefixes, typ, dims, mods, binding, desc)


def _skip_balanced(p):
    p.expect("(")
    depth = 1
    while depth:
        tok = p.next()[1]
        depth += tok == "("
        depth -= tok == ")"


def _equation(p):
    if p.at("for"):
        p.next()
        iters = [p.iterator()]
        while p.at(","):
            p.next()
            iters.append(p.iterator())
        p.expect("loop")
        body = []
        while not (p.at("end") and p.at("for", 1)):
            body.append(_equation(p))
        p.next()
        p.next()
        p.expect(";")
        return ("for", iters, body)
    if p.at("if"):
        p.next()
        arms, cond = [], p.expr()
        p.expect("then")
        body = []
        while True:
            if p.at("elseif") or p.at("else") or (p.at("end") and p.at("if", 1)):
                arms.append((cond, body))
                if p.at("elseif"):
                    p.next()
                    cond = p.expr()
                    p.expect("then")
                    body = []
                    continue
                if p.at("else"):
                    p.next()
                    cond, body = None, []
                    while not (p.at("end") and p.at("if", 1)):
                        body.append(_equation(p))
                    arms.append((None, body))
                p.next()
                p.next()
                p.expect(";")
                return ("ifeq", arms)
            body.append(_equation(p))
    if p.at("when"):
        raise SpecError("when-equations are not supported (DynaCert 2.0 spec, Solution semantics)")
    lhs = p.expr()
    if p.at(";"):
        p.next()
        return ("stmt", lhs)
    p.expect("=")
    rhs = p.expr()
    if p.at("annotation"):
        p.next()
        _skip_balanced(p)
    p.expect(";")
    return ("eq", lhs, rhs)


def names_in(e, out=None) -> set:
    """Flat names referenced by an expression or equation."""
    out = set() if out is None else out
    if isinstance(e, tuple):
        if e and e[0] == "name":
            out.add(e[1])
            return out
        for x in e[1:]:
            names_in(x, out)
    elif isinstance(e, list):
        for x in e:
            names_in(x, out)
    return out


# ---- printing (flat Modelica, or plain names for reports) ----------------------------------

def show(e, quote=True, rename=None) -> str:
    """Modelica text of an expression; `rename(ast) -> str | None` overrides a node."""
    r = rename(e) if rename else None
    if r is not None:
        return r
    k = e[0]
    s = lambda x: show(x, quote, rename)   # noqa: E731
    if k == "num":
        v = e[1]
        if v.denominator == 1:
            return str(v.numerator)
        return f"({v.numerator}/{v.denominator})"
    if k == "str":
        return f'"{e[1]}"'
    if k == "bool":
        return "true" if e[1] else "false"
    if k == "name":
        return f"'{e[1]}'" if quote else e[1]
    if k == "id":
        return e[1]
    if k == "sub":
        return f"{s(e[1])}[{', '.join(map(s, e[2]))}]"
    if k == "call":
        return f"{e[1]}({', '.join(map(s, e[2]))})"
    if k == "array":
        return "{" + ", ".join(map(s, e[1])) + "}"
    if k == "comp":
        its = ", ".join(f"{v} in {s(r_)}" for v, r_ in e[2])
        return "{" + f"{s(e[1])} for {its}" + "}"
    if k == "range":
        return f"{s(e[1])}:{s(e[3])}:{s(e[2])}" if e[3] is not None else f"{s(e[1])}:{s(e[2])}"
    if k == "if":
        txt = "if " + " elseif ".join(f"{s(c)} then {s(v)}" for c, v in e[1])
        return f"({txt} else {s(e[2])})"
    if k == "bin":
        return f"({s(e[2])} {e[1]} {s(e[3])})"
    if k == "un":
        return f"({e[1]} {s(e[2])})" if e[1] == "not" else f"({e[1]}{s(e[2])})"
    raise SpecError(f"cannot print {e!r}")


def show_plain(e, rename=None) -> str:
    """Report form: unquoted names, no outer parentheses."""
    t = show(e, quote=False, rename=rename)
    while t.startswith("(") and t.endswith(")") and _balanced(t[1:-1]):
        t = t[1:-1]
    return t


def _balanced(t):
    d = 0
    for ch in t:
        d += ch == "("
        d -= ch == ")"
        if d < 0:
            return False
    return d == 0


def show_equation(eq, rename=None, indent="  ") -> str:
    k = eq[0]
    s = lambda x: show(x, True, rename)   # noqa: E731
    if k == "eq":
        return f"{indent}{s(eq[1])} = {s(eq[2])};"
    if k == "stmt":
        return f"{indent}{s(eq[1])};"
    if k == "for":
        its = ", ".join(f"{v} in {s(r)}" for v, r in eq[1])
        body = "\n".join(show_equation(b, rename, indent + "  ") for b in eq[2])
        return f"{indent}for {its} loop\n{body}\n{indent}end for;"
    if k == "ifeq":
        out = []
        for j, (c, body) in enumerate(eq[1]):
            head = "if" if j == 0 else ("elseif" if c is not None else "else")
            out.append(f"{indent}{head} {s(c)} then" if c is not None else f"{indent}else")
            out.extend(show_equation(b, rename, indent + "  ") for b in body)
        out.append(f"{indent}end if;")
        return "\n".join(out)
    raise SpecError(f"cannot print equation {eq!r}")


# ---- exact evaluation of parameter expressions ---------------------------------------------

class Evaluator:
    """Values of parameter expressions: Fractions (exact), ints, bools, strings, enumeration
    literals (their dotted name), nested lists for arrays."""

    def __init__(self, flat: Flat):
        self.flat, self.memo, self.busy = flat, {}, set()

    def name(self, n):
        if n in self.memo:
            return self.memo[n]
        d = self.flat.decls.get(n)
        if d is None:
            raise SpecError(f"{n}: not a declared variable")
        if not d.parameter or d.binding is None:
            raise SpecError(f"{n}: not a parameter with a value")
        if n in self.busy:
            raise SpecError(f"{n}: cyclic parameter binding")
        self.busy.add(n)
        try:
            v = self.ev(d.binding, {})
        finally:
            self.busy.discard(n)
        self.memo[n] = v
        return v

    def ev(self, e, env):
        k = e[0]
        if k == "num":
            return e[1]
        if k in ("str", "bool"):
            return e[1]
        if k == "name":
            return self.name(e[1])
        if k == "id":
            if e[1] in env:
                return env[e[1]]
            if e[1] == "time":
                raise SpecError("time-dependent expression where a parameter value is needed")
            return e[1]                   # enumeration literal
        if k == "sub":
            v = self.ev(e[1], env)
            for i in e[2]:
                idx = self.ev(i, env)
                if isinstance(idx, list):
                    v = [v[int(j) - 1] for j in idx]
                else:
                    v = v[int(idx) - 1]
            return v
        if k == "array":
            return [self.ev(x, env) for x in e[1]]
        if k == "comp":
            return self._comp(e[1], e[2], env)
        if k == "range":
            a, b = int(self.ev(e[1], env)), int(self.ev(e[2], env))
            step = 1 if e[3] is None else int(self.ev(e[3], env))
            return list(range(a, b + (1 if step > 0 else -1), step))
        if k == "if":
            for c, val in e[1]:
                if self.ev(c, env):
                    return self.ev(val, env)
            return self.ev(e[2], env)
        if k == "un":
            a = self.ev(e[2], env)
            if e[1] == "not":
                return not a
            return _map1(lambda x: -x, a) if e[1] == "-" else a
        if k == "bin":
            return self._bin(e[1], self.ev(e[2], env), self.ev(e[3], env))
        if k == "call":
            return self._call(e[1], [self.ev(a, env) if a[0] != "comp" else a for a in e[2]], env)
        raise SpecError(f"cannot evaluate {e!r}")

    def _comp(self, body, iters, env):
        var, rng = iters[0]
        vals = self.ev(rng, env)
        out = []
        for v in vals:
            env2 = dict(env, **{var: v})
            out.append(self._comp(body, iters[1:], env2) if len(iters) > 1
                       else self.ev(body, env2))
        return out

    @staticmethod
    def _bin(op, a, b):
        import operator as o
        rel = {"==": o.eq, "<>": o.ne, "<": o.lt, "<=": o.le, ">": o.gt, ">=": o.ge}
        if op in rel:
            return rel[op](a, b)
        if op == "and":
            return a and b
        if op == "or":
            return a or b
        f = {"+": o.add, "-": o.sub, ".+": o.add, ".-": o.sub, ".*": o.mul, "./": _div,
             ".^": _pow, "^": _pow, "/": _div, "*": o.mul}[op]
        if op == "*" and isinstance(a, list) and isinstance(b, list):
            if a and not isinstance(a[0], list) and b and not isinstance(b[0], list):
                return sum((x * y for x, y in zip(a, b)), Fraction(0))
            raise SpecError("matrix products in DynaCert block parameters are not supported")
        return _map2(f, a, b)

    def _call(self, f, args, env):
        import math
        if f in ("zeros", "ones"):
            return _filled(Fraction(0 if f == "zeros" else 1), [int(a) for a in args])
        if f == "fill":
            return _filled(args[0], [int(a) for a in args[1:]])
        if f == "size":
            v = args[0]
            for _ in range(int(args[1]) - 1 if len(args) > 1 else 0):
                v = v[0]
            return len(v) if len(args) > 1 else _shape(args[0])
        if f == "cat":
            out = []
            for a in args[1:]:
                out.extend(a if isinstance(a, list) else [a])
            return out
        if f == "sum":
            vals = self.ev(args[0], env) if isinstance(args[0], tuple) else args[0]
            return sum(_flatten(vals), Fraction(0))
        if f == "abs":
            return _map1(abs, args[0])
        if f in ("min", "max"):
            vals = _flatten(args[0]) if len(args) == 1 else args
            return (min if f == "min" else max)(vals)
        if f == "integer":
            return int(math.floor(args[0]))
        if f in ("sqrt", "sin", "cos", "tan", "exp", "log", "asin", "acos", "atan"):
            if f == "sqrt":
                q = Fraction(args[0])
                rn, rd = math.isqrt(q.numerator), math.isqrt(q.denominator)
                if rn * rn == q.numerator and rd * rd == q.denominator:
                    return Fraction(rn, rd)
            return getattr(math, f)(float(args[0]))
        if f == "String":
            return str(args[0])
        raise SpecError(f"function {f}() in a DynaCert block parameter is not supported")


def _div(a, b):
    if isinstance(a, (int, Fraction)) and isinstance(b, (int, Fraction)):
        return Fraction(a) / Fraction(b)
    return a / b


def _pow(a, b):
    if isinstance(b, int) or (isinstance(b, Fraction) and b.denominator == 1):
        return Fraction(a) ** int(b) if isinstance(a, (int, Fraction)) else a ** int(b)
    return float(a) ** float(b)


def _map1(f, a):
    return [_map1(f, x) for x in a] if isinstance(a, list) else f(a)


def _map2(f, a, b):
    if isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            raise SpecError("array sizes differ")
        return [_map2(f, x, y) for x, y in zip(a, b)]
    if isinstance(a, list):
        return [_map2(f, x, b) for x in a]
    if isinstance(b, list):
        return [_map2(f, a, y) for y in b]
    return f(a, b)


def _filled(v, dims):
    if not dims:
        return v
    return [_filled(v, dims[1:]) for _ in range(dims[0])]


def _shape(v):
    out = []
    while isinstance(v, list):
        out.append(len(v))
        v = v[0] if v else None
    return out


def _flatten(v):
    if isinstance(v, list):
        return [y for x in v for y in _flatten(x)]
    return [v]


# ---- compiling the spec model --------------------------------------------------------------

def infer_model(path: Path) -> str:
    """The last top-level class of a .mo file (the CLI's default)."""
    text = re.sub(r"//[^\n]*|/\*.*?\*/", "", Path(path).read_text(), flags=re.S)
    names = re.findall(r"^(?:\s*(?:partial|encapsulated|final)\s+)*\s*"
                       r"(?:model|class|block)\s+(\w+)", text, flags=re.M)
    tops = [n for n in names if re.search(rf"\bend\s+{n}\s*;", text)]
    if not tops:
        raise SpecError(f"{path}: no model found")
    within = re.search(r"^\s*within\s+([\w.]*)\s*;", text, flags=re.M)
    pkg = re.search(r"^\s*package\s+(\w+)", text, flags=re.M)
    if pkg:
        raise SpecError(f"{path} is a package: pass model=")
    name = tops[-1]
    return f"{within.group(1)}.{name}" if within and within.group(1) else name


def source_roots(path: Path, extra=()) -> list[str]:
    """The DynaCert library, the extra roots, and every other .mo file next to the spec (the
    plant, an envelope it extends). The spec file itself is not a root: rumoca resolves a
    file given both as the main file and as a root wrongly (reported as a rumoca issue)."""
    path = Path(path).resolve()
    roots = [str(LIBRARY)]
    roots += [str(Path(r).resolve()) for r in extra]
    for f in sorted(path.parent.glob("*.mo")):
        if f.resolve() != path and str(f.resolve()) not in roots:
            roots.append(str(f.resolve()))
    if (path.parent / "package.mo").exists():
        roots = [r for r in roots if Path(r) != path.parent / "package.mo"]
        if path.name != "package.mo":
            roots.append(str(path.parent))
    return roots


@dataclass
class Compiled:
    """rumoca's views of one compilation of the spec model."""
    model: str
    source: Path
    flat_text: str
    flat: Flat
    dae: dict
    shapes: dict = field(default_factory=dict)   # variable -> dims (tuple of ints)
    provenance: list | None = None   # rumoca's class provenance per component (dynacert-v2)


def compile_spec(path, model: str | None = None, roots=()) -> Compiled:
    from ..claim import rumoca_env
    rumoca_env.ensure()                 # DynaCert 2's rumoca (provenance, dynacert-sem)
    import rumoca
    path = Path(path).resolve()
    model = model or infer_model(path)
    session = rumoca.Session(roots=source_roots(path, roots))
    try:
        m = session.load(str(path), model=model)
    except rumoca.RumocaError as e:
        raise SpecError(f"rumoca could not compile {model} ({path}):\n{e}") from e
    text = m.render("flat-modelica")
    dae = m.to_dict()
    st = dae["storage"]
    shapes = {v["name"]: tuple(st["value_types"][v["value_type"]]["dimensions"])
              for v in st["variables"]}
    prov = m.provenance() if hasattr(m, "provenance") else None
    return Compiled(model, path, text, parse_flat(text), dae, shapes, prov)


# ---- recognition ---------------------------------------------------------------------------



@dataclass
class Instance:
    name: str                   # flat instance name: `c`, `d[2]`
    kind: str                   # "Assume.Interval", ...
    version: str
    marker: str                 # flat name of the interface variable

    @property
    def base(self) -> str:
        """`d[2]` -> `d` (an array of block instances is one assumption)."""
        return re.sub(r"\[[^\]]*\]$", "", self.name)

    @property
    def index(self) -> int | None:
        m = re.search(r"\[(\d+)\]$", self.name)
        return int(m.group(1)) if m else None


def _declaration_text(text: str, start: int) -> str:
    """The declaration starting at `start`, up to its `;` (outside strings and brackets)."""
    depth, j, n = 0, start, len(text)
    while j < n:
        ch = text[j]
        if ch == '"':
            j = text.index('"', j + 1) if '"' in text[j + 1:] else n
        elif ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ";" and depth <= 0:
            return text[start:j]
        j += 1
    return text[start:]


def recognize(c: Compiled) -> list[Instance]:
    """DynaCert block instances, recognized by class provenance (decision 5, no annotations):
    `dynacert.claim.provenance.recognize`, which also enforces R4 (parameters only)."""
    from ..claim import provenance
    return provenance.recognize(c)


# ---- binding blocks to the plant -----------------------------------------------------------

def _ref(e):
    """(name, index tuple | None) when `e` is a variable or a constant-subscripted element."""
    if e[0] == "name":
        return e[1], None
    if e[0] == "sub" and e[1][0] == "name" and all(i[0] == "num" for i in e[2]):
        return e[1][1], tuple(int(i[1]) for i in e[2])
    return None


def _elem(name, idx):
    return name if not idx else f"{name}[{','.join(map(str, idx))}]"


def _elem_ast(el):
    m = re.fullmatch(r"(.*)\[([\d,]+)\]", el)
    if not m:
        return ("name", el)
    return ("sub", ("name", m.group(1)), [("num", Fraction(int(i))) for i in m.group(2).split(",")])


def _elements(name, shape):
    if not shape:
        return [name]
    import itertools
    return [_elem(name, ix) for ix in itertools.product(*(range(1, n + 1) for n in shape))]


class Binder:
    """Who each block output is bound to, and what sets each block input."""

    def __init__(self, c: Compiled, instances: list[Instance]):
        self.c, self.flat = c, c.flat
        self.inst = instances
        self.prefixes = tuple(i.name + "." for i in instances)
        self.outputs = {}           # output element -> instance
        for i in instances:
            if KINDS[i.kind][1] == "assume":
                for el in self.elements(i.marker):
                    self.outputs[el] = i
        self.alias, self.alias_kind, self.alias_eqs = {}, {}, set()
        self.inputs = {}            # block input element -> (expr, equation index | None)
        self._scan()

    def block_var(self, name) -> bool:
        return name.startswith(self.prefixes)

    def elements(self, name):
        return _elements(name, self.c.shapes.get(name, ()))

    def els(self, e):
        """Element names of a reference, or of an array literal of references, else None."""
        r = _ref(e)
        if r:
            n, ix = r
            return [_elem(n, ix)] if ix else self.elements(n)
        if e[0] == "array":
            out = [self.els(x) for x in e[1]]
            if all(o is not None and len(o) == 1 for o in out):
                return [o[0] for o in out]
        return None

    def _pairs(self, a, b):
        """Element pairs of `a = b` when both sides are references (whole arrays expanded)."""
        ea, eb = self.els(a), self.els(b)
        if not ea or not eb:
            return []
        return list(zip(ea, eb)) if len(ea) == len(eb) else []

    def _bind(self, plant_el, out_el, how, eq=None):
        if out_el in self.alias:
            return False                      # bound twice: the first binding is the target
        self.alias[out_el] = plant_el
        self.alias_kind[out_el] = how
        if eq is not None:
            self.alias_eqs.add(eq)
        return True

    def _scan(self):
        flat = self.flat
        for d in flat.decls.values():
            if self.block_var(d.name):
                continue
            if d.binding is not None:
                for pe, oe in self._pairs(("name", d.name), d.binding):
                    if oe in self.outputs:
                        self._bind(pe, oe, "binding")
            st = d.mod("start")
            if st is not None:
                for pe, oe in self._pairs(("name", d.name), st):
                    if oe in self.outputs:
                        self._bind(pe, oe, "start")
        for k, eq in enumerate(flat.equations):
            if eq[0] != "eq":
                continue
            _, lhs, rhs = eq
            for a, b in ((lhs, rhs), (rhs, lhs)):
                pairs = self._pairs(a, b)
                if pairs and all(oe in self.outputs and not self.block_var(pe)
                                 for pe, oe in pairs):
                    for pe, oe in pairs:
                        self._bind(pe, oe, "equation", k)
                    break
        # block inputs (guarantees, envelopes): set by an equation or a binding
        for i in self.inst:
            if KINDS[i.kind][1] != "input":
                continue
            d = flat.decls.get(i.marker)
            if d is not None and d.binding is not None:
                self.inputs[i.marker] = (d.binding, None)
            for k, eq in enumerate(flat.equations):
                if eq[0] != "eq":
                    continue
                for a, b in ((eq[1], eq[2]), (eq[2], eq[1])):
                    r = _ref(a)
                    if not r:
                        continue
                    n, ix = r
                    if n == i.marker and ix is None:
                        self.inputs[i.marker] = (b, k)
                        for ue, oe in self._pairs(a, b):    # whole arrays: per element
                            if ue != i.marker:
                                self.inputs[ue] = (_elem_ast(oe), k)
                    elif n == i.marker:
                        self.inputs[_elem(n, ix)] = (b, k)

    def target(self, out_el) -> str:
        return self.alias.get(out_el, out_el)

    def rename(self, e):
        """Plant-side name for block-output references (report printing)."""
        r = _ref(e)
        if r and _elem(*r) in self.alias:
            return self.alias[_elem(*r)]
        return None


# ---- the reader ----------------------------------------------------------------------------

def _num(v):
    if isinstance(v, bool) or not isinstance(v, (int, float, Fraction)):
        raise SpecError(f"expected a number, got {v!r}")
    return v if isinstance(v, (int, float)) else (v if v.denominator != 1 else int(v))


def _enum_name(v) -> str:
    return str(v).rsplit(".", 1)[-1]


def read(c: Compiled) -> tuple[sets.Spec, Binder]:
    instances = recognize(c)
    b = Binder(c, instances)
    ev = Evaluator(c.flat)
    P = lambda i, p: ev.name(f"{i.name}.{p}")   # noqa: E731

    versions = {i.version for i in instances if i.version}
    if len(versions) > 1:
        raise SpecError(f"blocks from several DynaCert library versions: {sorted(versions)}")

    # the plant: the top-level component that is not a block (most variables if several)
    counts = {}
    for d in c.flat.decls:
        if b.block_var(d) or "." not in d:
            continue
        top = d.split(".", 1)[0]
        counts[top] = counts.get(top, 0) + 1
    plant = max(counts, key=counts.get) if counts else ""
    spec = sets.Spec(c.model, str(c.source), plant, _plant_class(c, plant),
                     library_version=versions.pop() if versions else "")
    spec.sampling, spec.expressions = {}, {}

    groups: dict[str, list[Instance]] = {}
    for i in instances:
        groups.setdefault((i.kind, i.base), []).append(i)
    for (kind, base), insts in groups.items():
        insts.sort(key=lambda i: i.index or 0)
        many = len(insts) > 1 or insts[0].index is not None
        if many and kind not in ("Assume.PeakBounded", "Guarantee.Bound", "Guarantee.Upper",
                                 "Guarantee.Lower", "Assume.Interval"):
            raise SpecError(f"{base}: arrays of {kind} blocks are not supported")
        if kind == "Assume.PeakBounded":
            spec.assumptions.append(sets.PeakBounded(
                base, tuple(b.target(i.marker) for i in insts),
                tuple(_num(P(i, "bound")) for i in insts)))
            spec.sampling[base] = _enum_name(P(insts[0], "distribution"))
            continue
        for i in insts:
            spec_add(spec, b, ev, i, P)
    return spec, b


def spec_add(spec, b: Binder, ev, i: Instance, P):
    k = i.kind
    if k == "Assume.Interval":
        spec.assumptions.append(sets.Interval(i.name, b.target(i.marker), _num(P(i, "min")),
                                              _num(P(i, "max")), _num(P(i, "nominal"))))
        spec.sampling[i.name] = _enum_name(P(i, "distribution"))
    elif k == "Assume.VaryingInterval":
        spec.assumptions.append(sets.VaryingInterval(i.name, b.target(i.marker),
                                                     _num(P(i, "min")), _num(P(i, "max"))))
        spec.sampling[i.name] = _enum_name(P(i, "distribution"))
    elif k == "Assume.Box":
        els = b.elements(i.marker)
        unbound = [e for e in els if e not in b.alias]
        if unbound:
            raise SpecError(f"{i.name}: {', '.join(unbound)} not bound to a start value")
        bad = [e for e in els if b.alias_kind[e] != "start"]
        if bad:
            raise SpecError(f"{i.name}: {', '.join(bad)} must be bound to a start value "
                            "(x(start = x0.value[i]))")
        spec.assumptions.append(sets.Box(
            i.name, tuple(b.target(e) for e in els), tuple(map(_num, P(i, "min"))),
            tuple(map(_num, P(i, "max"))), tuple(map(_num, P(i, "nominal")))))
        spec.sampling[i.name] = _enum_name(P(i, "distribution"))
    elif k == "Assume.BallBounded":
        spec.assumptions.append(sets.BallBounded(
            i.name, tuple(b.target(e) for e in b.elements(i.marker)), _num(P(i, "radius"))))
        spec.sampling[i.name] = _enum_name(P(i, "distribution"))
    elif k == "Assume.Reference":
        order = int(P(i, "order"))
        starts = (P(i, "start"), *P(i, "derStart"))
        spec.assumptions.append(sets.Reference(
            i.name, tuple(b.target(e) for e in b.elements(i.marker)), order,
            tuple(map(_num, starts))))
    elif k == "Assume.ReferenceEnvelope":
        refs = set()
        for e in b.elements(i.marker):
            expr = b.inputs.get(e, (None,))[0]
            r = _ref(expr) if expr is not None else None
            if r is None:
                continue
            owner = b.outputs.get(_elem(*r))
            if owner is not None and owner.kind == "Assume.Reference":
                refs.add(owner.name)
        if len(refs) != 1:
            raise SpecError(f"{i.name}: connect its input to one Reference "
                            f"(connect(ref.y, {i.name}.u)); found {sorted(refs) or 'none'}")
        spec.assumptions.append(sets.ReferenceEnvelope(i.name, refs.pop(),
                                                       tuple(map(_num, P(i, "bounds")))))
    elif k.startswith("Guarantee."):
        if i.marker not in b.inputs:
            raise SpecError(f"{i.name}: its input is not set (write {i.name}.u = <expression>)")
        expr, _ = b.inputs[i.marker]
        target = _guarantee_target(b, i, expr)
        cls = {"Guarantee.Bound": sets.Bound, "Guarantee.Upper": sets.Upper,
               "Guarantee.Lower": sets.Lower}[k]
        spec.guarantees.append(cls(i.name, target, _num(P(i, "limit")), str(P(i, "id"))))
    elif k == "Horizon":
        if spec.horizon is not None:
            raise SpecError("more than one DynaCert.Horizon block")
        spec.horizon = _num(P(i, "T"))


def _guarantee_target(b: Binder, i: Instance, expr) -> str:
    """A plant variable when the input is an alias of one, else the input's own name (the
    expression goes to `Spec.expressions`)."""
    r = _ref(expr)
    if r is not None:
        el = _elem(*r)
        el = b.alias.get(el, el)
        if not b.block_var(el):
            return el
    b_names = {n for n in names_in(expr) if b.block_var(n)}
    for n in b_names:
        if not any(e in b.outputs for e in b.elements(n)) and n not in b.outputs:
            raise SpecError(f"{i.name}.u uses {n}, an internal variable of a DynaCert block")
    spec_expr = show_plain(expr, rename=b.rename)
    b.guarantee_exprs = getattr(b, "guarantee_exprs", {})
    b.guarantee_exprs[i.marker] = spec_expr
    return i.marker


def _plant_class(c: Compiled, plant: str) -> str:
    """The class of the plant instance: the class around the declaration of one of its
    variables, read from the source."""
    if not plant:
        return ""
    files = {f[0]: f[2] for f in c.dae["source_map"]["files"]}
    for v in c.dae["storage"]["variables"]:
        if not v["name"].startswith(plant + "."):
            continue
        span = (v.get("declaration") or {}).get("span")
        if not span or span["source"] not in files:
            continue
        return enclosing_class(files[span["source"]], span["start"]) or ""
    return ""


def enclosing_class(text: str, offset: int) -> str | None:
    """The innermost class whose body contains `offset` (dotted within its packages)."""
    clean = re.sub(r'"(?:[^"\\]|\\.)*"', lambda m: " " * len(m.group()), text)
    clean = re.sub(r"//[^\n]*|/\*.*?\*/", lambda m: " " * len(m.group()), clean, flags=re.S)
    stack, best = [], None
    pat = re.compile(r"\b(?:end\s+(\w+)\s*;|(?:model|class|block|package|record|connector|"
                     r"function|type)\s+(\w+)\b(?!\s*=))")
    for m in pat.finditer(clean):
        if m.start() > offset:
            break
        if m.group(1):
            if stack and stack[-1] == m.group(1):
                stack.pop()
        else:
            stack.append(m.group(2))
    if stack:
        best = ".".join(stack)
    return best


def load(path, model: str | None = None, roots=()) -> sets.Spec:
    """The spec of `model` (default: the last model in the file) in `path`."""
    c = compile_spec(path, model, roots)
    spec, b = read(c)
    spec.expressions = dict(getattr(b, "guarantee_exprs", {}))
    return spec
