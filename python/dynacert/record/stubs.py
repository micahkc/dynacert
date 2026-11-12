"""Stand-ins that let `dynacert check|validate|report` run end to end before the real parts
exist. Used only with `--stubs`; everything they produce is marked `stub` in the record and
the report, and none of it can make a verdict "proved" (stubs never build a Lean theorem).

  StubMethod     a method whose candidate bound is a fixed fraction of each limit
  StubRefuses    a method that always refuses, to exercise refusal reporting
  validate()     a "validator" that reports a fixed fraction of each limit as the worst run
  read_spec()    a lexical reader for spec models written with DynaCert.Assume/Guarantee
                 blocks (the real reader is dynacert.spec.read, package D2, via rumoca)
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from ..methods.contract import YES, Applies, Candidate
from ..spec import sets
from . import hashing


# ---- methods ---------------------------------------------------------------------------------

class StubMethod:
    """Claims bound = factor * limit (Bound/Upper) or limit + (1 - factor)|limit| (Lower)."""
    stub = True

    def __init__(self, name: str = "stub", cost: int = 0, factor=Fraction(9, 10)):
        self.name, self.cost, self.factor = name, cost, Fraction(factor)

    def applies(self, model, spec) -> Applies:
        return YES if spec.guarantees else Applies.no("the spec has no guarantees")

    def search(self, model, spec) -> Candidate:
        bounds = {}
        for g in spec.guarantees:
            L = Fraction(g.limit)
            bounds[g.id] = L + (1 - self.factor) * abs(L) if isinstance(g, sets.Lower) \
                else self.factor * L
        return Candidate(self.name, bounds, {"stub": True}, 0.0,
                         ["stub method: bounds are not the result of a search"])

    def emit(self, candidate, model, spec) -> str:
        raise NotImplementedError("stub methods never emit Lean")


class StubRefuses:
    stub = True

    def __init__(self, name: str = "stub-refuses", cost: int = 1,
                 reason: str = "stub: always refuses (exercises refusal reporting)"):
        self.name, self.cost, self.reason = name, cost, reason

    def applies(self, model, spec) -> Applies:
        return Applies.no(self.reason)

    def search(self, model, spec):
        raise AssertionError("not called after a refusal")

    def emit(self, candidate, model, spec):
        raise AssertionError("not called after a refusal")


def methods() -> list:
    """The stub portfolio: two claiming methods of different tightness and one refusal."""
    return [StubMethod("stub-loose", 0, Fraction(19, 20)), StubMethod("stub-tight", 1,
                                                                     Fraction(4, 5)),
            StubRefuses("stub-refuses", 2)]


# ---- validator -------------------------------------------------------------------------------

@dataclass
class StubEvidence:
    worst: float
    runs: int
    method: str = "stub-validator"
    counterexample: str | None = None
    stub: bool = True


def validate(spec, *, kept=None, n: int = 0, seed: int = 0, factor=0.5) -> dict:
    out = {}
    for g in spec.guarantees:
        L = float(g.limit)
        w = L - (1 - factor) * abs(L) if isinstance(g, sets.Lower) else factor * L
        out[g.id] = StubEvidence(w, n)
    return out


# ---- spec reader -----------------------------------------------------------------------------

def _split(s: str, sep=",") -> list[str]:
    out, depth, cur, q = [], 0, "", False
    for ch in s:
        if ch == '"':
            q = not q
        if not q and ch in "({[":
            depth += 1
        elif not q and ch in ")}]":
            depth -= 1
        if ch == sep and depth == 0 and not q:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def _value(s: str):
    s = s.strip()
    if s.startswith("{") and s.endswith("}"):
        return tuple(_value(e) for e in _split(s[1:-1]))
    if s.startswith('"') and s.endswith('"'):
        return s[1:-1]
    if s in ("true", "false"):
        return s == "true"
    try:
        return Fraction(s)
    except ValueError:
        return s                                       # an expression; kept as text


def _mods(s: str) -> dict:
    out = {}
    for item in _split(s):
        m = re.match(r"(?:each\s+|final\s+)*([A-Za-z_]\w*)\s*(\((.*)\))?\s*(?:=\s*(.*))?$",
                     item, re.S)
        if not m:
            continue
        key, sub, val = m.group(1), m.group(3), m.group(4)
        if sub is not None:
            out[key] = _mods(sub)
            if val is not None:
                out[key]["="] = _value(val)
        elif val is not None:
            out[key] = _value(val)
    return out


def _tuple(v, n=None):
    t = v if isinstance(v, tuple) else (v,)
    return t * n if n and len(t) == 1 and n > 1 else t


def read_spec(path, model: str | None = None) -> sets.Spec:
    path = Path(path)
    model = model or hashing.last_model(path)
    if model is None:
        raise ValueError(f"{path}: no model found")
    idx = hashing.index(hashing.search_path(path), first=path)
    if model not in idx:
        raise ValueError(f"{path}: model {model} not found")
    chain, todo = [], [model]
    while todo:                                        # the spec model and what it extends
        c = idx[todo.pop()]
        chain.insert(0, c)
        todo += [n for n in re.findall(r"\bextends\s+([A-Za-z_]\w*)", c.code) if n in idx]
    comps, eqs = [], []
    for c in chain:
        body = c.text[len(re.match(r"[^\n]*", c.text).group(0)):]
        body = re.sub(r"//[^\n]*", "", body)
        body = re.sub(rf"\bend\s+{c.name}\s*;\s*$", "", body.strip())
        parts = re.split(r"\bequation\b", body, maxsplit=1)
        decl, eq = parts[0], (parts[1] if len(parts) > 1 else "")
        for stmt in _split(decl, ";"):
            m = re.match(r"(?:(?:parameter|final|inner|outer)\s+)*([A-Za-z_][\w.]*)\s+"
                         r"([A-Za-z_]\w*)\s*(?:\((.*)\))?\s*(?:\"[^\"]*\")?\s*$", stmt, re.S)
            if m and m.group(1) not in ("extends", "import"):
                comps.append((m.group(1), m.group(2), _mods(m.group(3) or "")))
        eqs += [e.strip() for e in _split(eq, ";") if e.strip()]

    plant = next(((t, n, mo) for t, n, mo in comps if not t.startswith("DynaCert.")), None)
    if plant is None:
        raise ValueError(f"{model}: no plant instance (a component of a non-DynaCert class)")
    ptype, pname, pmods = plant

    binds: dict[str, list[str]] = {}                   # "c.value" / "x0.value[1]" -> targets
    for k, v in pmods.items():
        if isinstance(v, dict) and isinstance(v.get("start"), str):
            binds.setdefault(v["start"].replace(" ", ""), []).append(f"{pname}.{k}")
        elif isinstance(v, str):
            binds.setdefault(v.replace(" ", ""), []).append(f"{pname}.{k}")
    for e in eqs:
        m = re.match(r"connect\(\s*([\w.\[\]]+)\s*,\s*([\w.\[\]]+)\s*\)", e)
        if m:
            binds.setdefault(m.group(1), []).append(m.group(2))
            continue
        m = re.match(r"([\w.\[\]]+)\s*=\s*(.+)$", e, re.S)
        if m:
            lhs, rhs = m.group(1), " ".join(m.group(2).split())
            if lhs.startswith(pname + "."):
                binds.setdefault(rhs.replace(" ", ""), []).append(lhs)
            else:
                binds.setdefault(lhs, []).append(rhs)

    def bound(key):
        return (binds.get(key) or [""])[0]

    assumptions, guarantees = [], []
    for t, n, mo in comps:
        if not t.startswith("DynaCert."):
            continue
        kind = t.split(".")[-1]
        if t.startswith("DynaCert.Assume."):
            if kind == "Interval":
                assumptions.append(sets.Interval(n, bound(f"{n}.value") or bound(f"{n}.y"),
                                                 mo["min"], mo["max"], mo.get("nominal",
                                                                             mo["min"])))
            elif kind == "VaryingInterval":
                assumptions.append(sets.VaryingInterval(n, bound(f"{n}.y"), mo["min"],
                                                        mo["max"]))
            elif kind == "Box":
                lo = _tuple(mo["min"])
                tg = tuple(bound(f"{n}.value[{i + 1}]") for i in range(len(lo)))
                assumptions.append(sets.Box(n, tg, lo, _tuple(mo["max"]),
                                            _tuple(mo.get("nominal", lo), len(lo))))
            elif kind in ("PeakBounded", "BallBounded"):
                tg = tuple(binds.get(f"{n}.y", []))
                if kind == "PeakBounded":
                    assumptions.append(sets.PeakBounded(n, tg, _tuple(mo["bound"], len(tg))))
                else:
                    assumptions.append(sets.BallBounded(n, tg, mo["radius"]))
            elif kind == "Reference":
                order = int(mo.get("order", 0))
                tg = tuple(bound(f"{n}.y[{k + 1}]") for k in range(order + 1))
                assumptions.append(sets.Reference(n, tg, order,
                                                  _tuple(mo.get("start", 0), order)))
            elif kind == "ReferenceEnvelope":
                assumptions.append(sets.ReferenceEnvelope(n, str(mo.get("reference", "")),
                                                          _tuple(mo["bounds"])))
            else:
                raise ValueError(f"{model}: unknown assumption block {t}")
        elif t.startswith("DynaCert.Guarantee."):
            cls = {"Bound": sets.Bound, "Upper": sets.Upper, "Lower": sets.Lower}.get(kind)
            if cls is None:
                raise ValueError(f"{model}: unknown guarantee block {t}")
            guarantees.append(cls(n, bound(f"{n}.u"), mo["limit"], str(mo.get("id", n)),
                                  mo.get("tolerance")))
    horizon = next((mo.get("T") for t, n, mo in comps if t.endswith("Horizon")), None)
    return sets.Spec(model, str(path), pname, ptype, assumptions, guarantees, horizon, "")
