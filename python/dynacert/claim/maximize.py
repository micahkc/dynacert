"""`dynacert maximize`: the largest common factor s on the bounds of named Assume blocks that
still proves.

A level s is stated as a real spec model, written next to the output:

    model Rdd2HoverSpecScaled "Rdd2HoverSpec with gust, torque scaled by 0.75"
      extends Rdd2HoverSpec(gust(bound = {0.0225, 0.0225, 0.0225}), torque(bound = {...}));
    end Rdd2HoverSpecScaled;

so the claim at the best level is generated from plant + that spec file like any other
(parameters only, R4). What scales, per block (others are rejected):

| Block | scaled |
|---|---|
| PeakBounded | `bound` · s |
| BallBounded | `radius` · s |
| ReferenceEnvelope | `bounds` · s |
| VaryingInterval | `min`, `max` about their midpoint |
| Interval, Box | `min`, `max` about `nominal` |

Screening a level runs only the methods' search (which includes exact rounding), never Lean:
it passes when one method's candidate meets every guarantee's limit. The bracket is found by
doubling or halving from s = 1 within [lo, hi], then bisected `steps` times. The best level is
then proved in full (`dynacert prove`).
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from ..spec import sets


class BadBlocks(ValueError):
    """--scale names something that is not a scalable Assume block of the spec."""


SCALABLE = (sets.PeakBounded, sets.BallBounded, sets.ReferenceEnvelope, sets.VaryingInterval,
            sets.Interval, sets.Box)


def lit(q) -> str:
    """A Modelica literal of an exact rational (decimal when exact, else (p/q))."""
    from .render import num
    s = num(Fraction(q))
    if "/" in s:
        return f"({s})"
    return f"({s})" if s.startswith("-") else s


def _arr(vals) -> str:
    return "{" + ", ".join(lit(v) for v in vals) + "}"


def _about(lo, hi, mid, s):
    lo, hi, mid = Fraction(lo), Fraction(hi), Fraction(mid)
    return mid - s * (mid - lo), mid + s * (hi - mid)


def modifications(spec: sets.Spec, names: list[str], s: Fraction) -> list[str]:
    """The extends-modifications that scale the named blocks by `s`."""
    by = {a.name: a for a in spec.assumptions}
    bad = [n for n in names if n not in by]
    if bad:
        known = ", ".join(a.name for a in spec.assumptions if isinstance(a, SCALABLE))
        raise BadBlocks(f"--scale {', '.join(bad)}: not an Assume block of {spec.model} "
                        f"(scalable: {known or 'none'})")
    out = []
    for n in names:
        a = by[n]
        if isinstance(a, sets.PeakBounded):
            b = [Fraction(x) * s for x in a.bound]
            if len(set(b)) == 1:
                out.append(f"{n}({'each ' if len(b) > 1 else ''}bound = {lit(b[0])})")
            else:
                # rumoca 0.10.3 rejects `d(bound = {...})` on an array of blocks in an
                # extends-modification ("expression shape mismatch")
                raise BadBlocks(f"--scale {n}: an array of PeakBounded blocks with unequal "
                                "bounds cannot be scaled yet (rumoca: array modification of "
                                "a component array in extends)")
        elif isinstance(a, sets.BallBounded):
            out.append(f"{n}(radius = {lit(Fraction(a.radius) * s)})")
        elif isinstance(a, sets.ReferenceEnvelope):
            out.append(f"{n}(bounds = {_arr([Fraction(x) * s for x in a.bounds])})")
        elif isinstance(a, sets.VaryingInterval):
            mid = (Fraction(a.min) + Fraction(a.max)) / 2
            lo, hi = _about(a.min, a.max, mid, s)
            out.append(f"{n}(min = {lit(lo)}, max = {lit(hi)})")
        elif isinstance(a, sets.Interval):
            lo, hi = _about(a.min, a.max, a.nominal, s)
            out.append(f"{n}(min = {lit(lo)}, max = {lit(hi)}, nominal = {lit(a.nominal)})")
        elif isinstance(a, sets.Box):
            pairs = [_about(l, h, m, s) for l, h, m in zip(a.min, a.max, a.nominal)]
            out.append(f"{n}(min = {_arr([p[0] for p in pairs])}, max = "
                       f"{_arr([p[1] for p in pairs])}, nominal = {_arr(a.nominal)})")
        else:
            raise BadBlocks(f"--scale {n}: {type(a).__name__} blocks have no bounds to scale")
    return out


def spec_classes(spec_file: Path, model: str, plant_class: str, extra=()) -> str:
    """Source text of the spec model and the classes it uses, minus the plant's and the
    library's (the scaled spec carries them: rumoca 0.10.3's binding does not follow a
    reference from one source-root file into another)."""
    from ..record import hashing
    idx = hashing.index(hashing.search_path(spec_file, extra), first=spec_file)
    plant = hashing.closure(plant_class, idx)
    cl = hashing.closure(model, idx, exclude={c.name for c in plant.classes})
    order = sorted(cl.classes, key=lambda c: (str(c.file), c.start))
    return "\n\n".join(c.text for c in order)


def scaled_spec(spec: sets.Spec, model: str, names: list[str], s: Fraction,
                carry: str = "") -> tuple[str, str]:
    """(model name, Modelica text) of the spec at level `s`; `carry` is the original spec's
    class text (`spec_classes`)."""
    from .render import num
    name = f"{model.rsplit('.', 1)[-1]}Scaled"
    mods = modifications(spec, names, s)
    text = (f"// Generated by `dynacert maximize`: {model} with {', '.join(names)} scaled by "
            f"{num(s)}.\n" + (f"// {model} and the classes it uses, copied from its file:\n\n"
                              f"{carry}\n\n" if carry else "") +
            f"model {name} \"{model} with {', '.join(names)} scaled by {num(s)}\"\n"
            f"  extends {model}({', '.join(mods)});\n"
            f"end {name};\n")
    return name, text


@dataclass
class Result:
    best: Fraction | None
    spec_file: Path | None
    model: str | None
    log: list = field(default_factory=list)          # (s, passed, why)

    def json(self):
        return [{"scale": str(s), "passed": ok, "why": why} for s, ok, why in self.log]


def _passes(spec: sets.Spec, cands) -> tuple[bool, str]:
    best_why = "no candidate"
    for c in cands:
        if c is None:
            continue
        miss = []
        for g in spec.guarantees:
            b = c.bounds.get(g.id)
            if b is None:
                miss.append(f"{g.id} unbounded")
            elif (Fraction(b) < Fraction(g.limit)) if isinstance(g, sets.Lower) else (
                    Fraction(b) > Fraction(g.limit)):
                miss.append(f"{g.id} {float(b):.4g} > {float(g.limit):.4g}")
        if not miss:
            return True, f"{c.method} meets every limit"
        best_why = f"{c.method}: " + ", ".join(miss)
    return False, best_why


def screen(inp, spec_file: Path, model: str, *, stubs: bool, methods, say) -> tuple[bool, str]:
    """Search only (no Lean) at one level."""
    from .. import cli
    from ..spec.read import SpecError
    sub = scaled_inputs(inp, spec_file, model)
    try:
        prob = cli.load_frontend(sub, keep=None)
    except SpecError as e:
        return False, f"front end: {str(e).splitlines()[0]}"
    # Only methods that can emit a Lean certificate count: a level that only an emitter-less
    # method reaches would screen as passing and then fail to prove.
    try:
        from ..emit import EMITTERS
    except ImportError:
        EMITTERS = ()
    cands = []
    for m in cli.portfolio(stubs, methods, say):
        if not stubs and m.name not in EMITTERS:
            continue
        try:
            if not m.applies(prob.model, prob.spec):
                continue
            cands.append(m.search(prob.model, prob.spec))
        except Exception as e:  # noqa: BLE001  (a method's bug only fails this level)
            say(f"  {m.name}: {type(e).__name__}: {e}")
    return _passes(prob.spec, cands)


def scaled_inputs(inp, spec_file: Path, model: str):
    """Inputs for a scaled spec: the plant file explicit, the original spec's directory not
    searched (the scaled file carries the spec's classes; a second copy would clash)."""
    from .. import cli
    plant = inp.plant or getattr(inp, "resolved_plant", None)
    search = [d for d in inp.search if Path(d) != inp.spec.parent]
    if plant is not None and str(plant.parent) != str(inp.spec.parent):
        search.append(str(plant.parent))
    return cli.Inputs(spec_file, plant, model, inp.out, inp.root, search)


def search(inp, names: list[str], *, lo=Fraction(1, 64), hi=Fraction(16), steps=6,
           stubs=False, methods=None, say=lambda *a: None, screen_fn=None) -> Result:
    from .. import cli
    if not names:
        raise BadBlocks("--scale names no block")
    cl = cli.load_claim(inp)            # also checks the spec is well formed
    if inp.plant is None:
        inp.resolved_plant = cli._plant_source(cl)
    spec = cl.spec
    modifications(spec, names, Fraction(1))     # BadBlocks early
    carry = spec_classes(inp.spec, cl.model, cl.plant_class, inp.search)
    work = inp.out / "backend" / "maximize"
    work.mkdir(parents=True, exist_ok=True)
    screen_fn = screen_fn or (lambda f, m: screen(inp, f, m, stubs=stubs, methods=methods,
                                                  say=say))
    res = Result(None, None, None)

    def level(s: Fraction) -> bool:
        name, text = scaled_spec(spec, cl.model, names, s, carry)
        d = work / f"s_{float(s):.6g}"
        d.mkdir(parents=True, exist_ok=True)
        f = d / f"{name}.mo"
        f.write_text(text)
        ok, why = screen_fn(f, name)
        res.log.append((s, ok, why))
        say(f"maximize: {'pass' if ok else 'fail'} at {float(s):.6g} ({why})")
        if ok and (res.best is None or s > res.best):
            res.best, res.model = s, name
        return ok

    s = Fraction(1)
    if level(s):
        good, bad = s, None
        while bad is None and good * 2 <= hi:
            if level(good * 2):
                good *= 2
            else:
                bad = good * 2
    else:
        good, bad = None, s
        while good is None and bad / 2 >= lo:
            if level(bad / 2):
                good = bad / 2
            else:
                bad /= 2
    if good is not None and bad is not None:
        for _ in range(steps):
            mid = (good + bad) / 2
            if level(mid):
                good = mid
            else:
                bad = mid
    (work / "levels.json").write_text(json.dumps(res.json(), indent=1) + "\n")
    if res.best is not None:
        name, text = scaled_spec(spec, cl.model, names, res.best, carry)
        res.spec_file = inp.out / f"{name}.mo"
        inp.out.mkdir(parents=True, exist_ok=True)
        res.spec_file.write_text(text)
    return res
