"""Plain-language statements of a record's assumptions and guarantees.

Phrases use a two-symbol markup so one source renders as LaTeX or plain text:
`$...$` is math, and `` `name` `` is a Modelica name (allowed inside math too).
"""

from __future__ import annotations

import re
from fractions import Fraction

# ---- numbers ---------------------------------------------------------------------------------


def num(s, digits: int = 4) -> str:
    """A rational string as a short decimal: exact when it terminates, else rounded."""
    if s is None:
        return "?"
    f = Fraction(s)
    d = f.denominator
    for p in (2, 5):
        while d % p == 0:
            d //= p
    if d == 1:
        txt = f"{float(f):.12g}" if f.denominator != 1 else str(f.numerator)
        return txt
    return f"{float(f):.{digits}g}"


def fnum(x, digits: int = 3) -> str:
    return "n/a" if x is None else f"{x:+.{digits}g}"


def _join(items: list[str]) -> str:
    if len(items) <= 1:
        return "".join(items)
    if len(items) == 2:
        return f"{items[0]} and {items[1]}"
    return ", ".join(items[:-1]) + ", and " + items[-1]


def _who(name: str, desc: str | None) -> str:
    return f"`{name}` ({desc[0].lower() + desc[1:]})" if desc else f"`{name}`"


def _descs(a: dict, n: int) -> list:
    d = a.get("descriptions") or []
    return list(d) + [None] * (n - len(d))


def _interval(lo, hi) -> str:
    return f"[{num(lo)}, {num(hi)}]"


# ---- assumptions -----------------------------------------------------------------------------

def assumption(a: dict) -> str:
    """One clause, to follow "For" ("every constant ...")."""
    k = a["kind"]
    if k == "Interval":
        (d,) = _descs(a, 1)
        return (f"every constant value of {_who(a['target'], d)} in "
                f"${_interval(a['min'], a['max'])}$ (nominal {num(a['nominal'])})")
    if k == "VaryingInterval":
        (d,) = _descs(a, 1)
        return (f"every time-varying {_who(a['target'], d)} with "
                f"$`{a['target']}`(t) \\in {_interval(a['min'], a['max'])}$ for all $t$")
    if k == "Box":
        ds = _descs(a, len(a["targets"]))
        parts = [f"$`{t}`(0) \\in {_interval(lo, hi)}$"
                 for t, lo, hi in zip(a["targets"], a["min"], a["max"])]
        named = [d for d in ds if d]
        extra = f" (initial {', '.join(x[0].lower() + x[1:] for x in named)})" if named else ""
        return f"every initial state with {_join(parts)}{extra}"
    if k == "PeakBounded":
        ds = _descs(a, len(a["targets"]))
        parts = [f"$\\lvert `{t}`(t)\\rvert \\le {num(b)}$"
                 for t, b in zip(a["targets"], a["bound"])]
        who = _join([_who(t, d) for t, d in zip(a["targets"], ds)]) or f"`{a['name']}`"
        return (f"every disturbance {who} with {_join(parts)} for all $t$ "
                f"(any measurable signal)")
    if k == "BallBounded":
        ts = ", ".join(f"`{t}`" for t in a["targets"])
        return (f"every disturbance $({ts})$ with $\\lVert ({ts})(t)\\rVert_2 \\le "
                f"{num(a['radius'])}$ for all $t$ (any measurable signal)")
    if k == "Reference":
        ts, order, start = a["targets"], int(a["order"]), a.get("start") or []
        r = ts[0] if ts else a["name"]
        primes = lambda j: "r" + ("'" * j if j <= 3 else f"^{{({j})}}")
        derivs = [f"$`{ts[j]}` = {primes(j)}$" for j in range(1, len(ts))]
        starts = [f"${primes(j)}(0) = {num(s)}$" for j, s in enumerate(start[:order])]
        top = f"`{ts[-1]}`" if len(ts) > 1 else f"`{r}`"
        txt = f"every continuous reference $r = `{r}`$"
        if derivs:
            txt += f" with derivatives {_join(derivs)}"
        if starts:
            txt += f", starting at {_join(starts)}"
        return txt + f" ({top} any measurable signal)"
    if k == "ReferenceEnvelope":
        parts = [f"$\\lvert r^{{({j})}}(t)\\rvert \\le {num(b)}$"
                 for j, b in enumerate(a["bounds"])]
        return f"a reference `{a['reference']}` that keeps {_join(parts)} for all $t$"
    return f"the {k} assumption `{a['name']}`"


def assumptions_sentence(rec: dict) -> str:
    clauses = [assumption(a) for a in rec["assumptions"]]
    model = rec["spec"]["model"]
    lead = f"For {_join(clauses)}, every" if clauses else "Every"
    return f"{lead} solution of `{model}` satisfies the guarantees below."


# ---- guarantees ------------------------------------------------------------------------------

def when(rec: dict) -> str:
    h = rec["spec"].get("horizon")
    return "for all $t \\ge 0$" if h is None else f"for all $t \\in [0, {num(h)})$"


def guarantee(g: dict, rec: dict) -> str:
    y = g["name"]
    rel = {"Bound": f"$\\lvert `{y}`(t)\\rvert \\le {num(g['limit'])}$",
           "Upper": f"$`{y}`(t) \\le {num(g['limit'])}$",
           "Lower": f"$`{y}`(t) \\ge {num(g['limit'])}$"}[g["kind"]]
    tgt = g["target"]
    defn = f", where $`{y}` = `{tgt}`$" if tgt and tgt != y else ""
    desc = f" ({g['description']})" if g.get("description") else ""
    return f"{rel} {when(rec)}{defn}{desc}."


# ---- renderers -------------------------------------------------------------------------------

_TT = re.compile(r"`([^`]*)`")


# Unicode that plant descriptions use (pdflatex has no glyphs for these): math-mode forms.
_UNICODE = {"≈": r"$\approx$", "≤": r"$\le$", "≥": r"$\ge$", "±": r"$\pm$", "×": r"$\times$",
            "·": r"$\cdot$", "√": r"$\surd$", "²": r"$^2$", "³": r"$^3$", "°": r"$^\circ$",
            "−": "-", "–": "--", "—": "---", "ω": r"$\omega$", "ψ": r"$\psi$",
            "θ": r"$\theta$", "φ": r"$\phi$", "ξ": r"$\xi$", "ρ": r"$\rho$", "ζ": r"$\zeta$",
            "ẑ": r"$\hat z$", "ᵀ": r"$^T$", "₀": r"$_0$", "½": r"$\frac12$"}


def latex_escape(s: str) -> str:
    rep = {"\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$", "&": r"\&",
           "#": r"\#", "^": r"\^{}", "_": r"\_", "%": r"\%", "~": r"\~{}", **_UNICODE}
    out = []
    for c in s:
        if c in rep:
            out.append(rep[c])
        elif ord(c) < 128 or c.isalpha() and ord(c) < 0x250:
            out.append(c)
        else:
            out.append("?")                         # no glyph in pdflatex's T1 fonts
    return "".join(out)


def to_latex(s: str) -> str:
    out = []
    for i, part in enumerate(re.split(r"(\$[^$]*\$)", s)):
        if part.startswith("$") and part.endswith("$") and len(part) > 1:
            out.append(_TT.sub(lambda m: r"\texttt{" + latex_escape(m.group(1)) + "}", part))
        else:
            segs = re.split(r"(`[^`]*`)", part)
            out.append("".join(r"\texttt{" + latex_escape(x[1:-1]) + "}"
                               if x.startswith("`") and x.endswith("`") and len(x) > 1
                               else latex_escape(x) for x in segs))
    return "".join(out)


_TEXT_MATH = [(r"\lvert", "|"), (r"\rvert", "|"), (r"\lVert", "||"), (r"\rVert", "||"),
              (r"\le", "<="), (r"\ge", ">="), (r"\infty", "inf"), (r"\in", "in")]


def to_text(s: str) -> str:
    def math(m):
        x = m.group(1)
        for a, b in _TEXT_MATH:
            x = re.sub(re.escape(a) + (r"\s*" if a in (r"\lvert", r"\lVert") else ""),
                       lambda _m, b=b: b, x)
        return re.sub(r"[{}]", "", x.replace("^{(", "^(").replace(")}", ")"))
    s = re.sub(r"\$([^$]*)\$", math, s)
    return _TT.sub(lambda m: m.group(1), s)
