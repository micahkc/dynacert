"""Turn a DynaCert 1 annotated model into a plant + envelope + guarantees triple.

Mapping (DynaCert 1 annotation -> DynaCert 2 block; see docs/conversion.md):

    input d  disturbance(bound = b)            -> Assume.PeakBounded d(bound = b); plant.d = d.y
    input d[n] disturbance(bound = b | {..})   -> Assume.PeakBounded d[n](each bound = b | bound = {..})
    input d[n] disturbance(bound=r, norm="2")  -> Assume.BallBounded d(n = n, radius = r)
    parameter c uncertain(min, max)            -> Assume.Interval c(nominal, min, max); plant(c = c.value)
    state x initialSet(min, max)               -> one Assume.Box x0 over every such state; plant(x(start = x0.value[i]))
    input chain reference(derivative=.., start) -> Assume.Reference ref(order, start, derStart); plant.r = ref.y[k]
    var e certify                              -> Guarantee.Bound e(limit, id = "REQ-<Model>-e"); e.u = plant.e
    model horizon = T                          -> DynaCert.Horizon horizon(T = T)  (in the guarantees model)

The limit of each Bound is DynaCert 1's certified bound when a certificate exists
(`certs.old_bounds`), else the placeholder 1e9, marked `/* PLACEHOLDER */` and in the description.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path

from . import vocab as V
from .certs import OldBound
from .dc1 import DC1Model, num

PLACEHOLDER = Fraction(10) ** 9
GUARANTEE_NAMES = {"ClosedLoop": "ClosedLoopTracking"}  # the spec's running example


@dataclass
class Note:
    kind: str     # "lossy", "placeholder", "hint", "stale", "info"
    text: str


@dataclass
class Conversion:
    model: str                 # DynaCert 1 class name (possibly dotted)
    short: str
    plant_file: str            # file name of the plant source in the output directory
    plant_src: str
    envelope_name: str
    envelope_src: str
    guarantees_name: str
    guarantees_src: str
    notes: list[Note] = field(default_factory=list)
    limits: dict = field(default_factory=dict)   # output -> (limit, OldBound | None)
    blocks: list = field(default_factory=list)   # (block class, instance, targets) for docs


# ---- formatting --------------------------------------------------------------------------

def mo_num(x) -> str:
    """An exact Modelica literal for a rational (`1`, `-0.25`, `5649/6695`)."""
    x = Fraction(x)
    if x.denominator == 1:
        return str(x.numerator)
    d = x.denominator
    while d % 2 == 0:
        d //= 2
    while d % 5 == 0:
        d //= 5
    if d == 1:  # finite decimal: write it exactly
        k = 0
        while (x * 10 ** k).denominator != 1:
            k += 1
        n = abs((x * 10 ** k).numerator)
        digits = str(n).rjust(k + 1, "0")
        s = digits[:-k] + "." + digits[-k:]
        return ("-" if x < 0 else "") + s
    return f"{x.numerator}/{x.denominator}" if x > 0 else f"-({-x.numerator}/{x.denominator})"


def mo_vec(xs) -> str:
    return "{" + ", ".join(mo_num(x) for x in xs) + "}"


def ident(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name).strip("_")
    s = re.sub(r"_+", "_", s)
    if not s or s[0].isdigit():
        s = "v_" + s
    return s


def _per(x, n: int) -> list:
    """A number or per-component list, as n components (scalars broadcast)."""
    if isinstance(x, list):
        if len(x) == 1:
            return x * n
        if len(x) != n:
            raise ValueError(f"expected {n} components, got {len(x)}")
        return list(x)
    return [x] * n


def _components(name: str, dims: list) -> list[str]:
    """`th`, [3] -> th[1], th[2], th[3]; 2-D in row-major order."""
    if not dims:
        return [name]
    idx = [[]]
    for d in dims:
        idx = [i + [k] for i in idx for k in range(1, int(d) + 1)]
    return [f"{name}[{','.join(map(str, i))}]" for i in idx]


class Names:
    def __init__(self, reserved=()):
        self.used = set(reserved)

    def take(self, want: str) -> str:
        base = ident(want)
        s, k = base, 2
        while s in self.used:
            s, k = f"{base}_{k}", k + 1
        self.used.add(s)
        return s


# ---- modifier tree for `ClosedLoop plant(...)` --------------------------------------------

class Mods:
    def __init__(self):
        self.children: dict[str, Mods] = {}
        self.attrs: list[str] = []
        self.binding: str | None = None

    def at(self, path: list[str]) -> "Mods":
        node = self
        for p in path:
            node = node.children.setdefault(p, Mods())
        return node

    def render(self) -> str:
        parts = [f"{k}{c.render_node()}" for k, c in self.children.items()] + self.attrs
        return ", ".join(parts)

    def render_node(self) -> str:
        inner = self.render()
        s = f"({inner})" if inner else ""
        if self.binding is not None:
            s += f" = {self.binding}"
        return s


def _path(flat: str) -> list[str]:
    if "[" in flat.split(".")[-1] or any("[" in p for p in flat.split(".")[:-1]):
        raise ValueError(f"{flat}: a modifier cannot reach an element of a component array")
    return flat.split(".")


# ---- the conversion ----------------------------------------------------------------------

def convert(m: DC1Model, source_text: str, plant_src: str, bounds: dict[str, OldBound],
            source_label: str) -> Conversion:
    sp = m.spec
    short = m.name.split(".")[-1]
    env_name = f"{short}Envelope"
    gua_name = GUARANTEE_NAMES.get(m.name, f"{short}Guarantees")
    notes: list[Note] = []
    names = Names({V.PLANT, "time", "der", "PLACEHOLDER_LIMIT", env_name, gua_name})
    mods = Mods()
    decl: list[str] = []
    eqs: list[str] = []
    blocks: list = []
    var = {v.name: v for v in m.variables}

    # uncertain parameters -> Interval
    for u in sp.uncertain:
        v = var[u.name]
        comps = _components(u.name, v.dims)
        lo, hi = _per(u.lo, len(comps)), _per(u.hi, len(comps))
        nom = [num(b) for b in (v.binding or [])] if v.binding else []
        if len(nom) != len(comps):
            nom = []
        if nom and any(not (a <= x <= b) for a, x, b in zip(lo, nom, hi)):
            notes.append(Note("info", f"`{u.name}`: the plant's value {[str(x) for x in nom]} lies "
                                      "outside the uncertainty interval; nominal set to the midpoint"))
            nom = []
        blk = names.take(u.name)
        if v.dims:
            n = len(comps)
            mod = f"{V.P_MIN} = {mo_vec(lo)}, {V.P_MAX} = {mo_vec(hi)}"
            if nom:
                mod = f"{V.P_NOMINAL} = {mo_vec(nom)}, " + mod
            if len(v.dims) > 1:
                raise ValueError(f"{u.name}: uncertain matrix parameters are not converted")
            decl.append(f"{V.INTERVAL} {blk}[{n}]({mod})")
            mods.at(_path(u.name)).binding = "{" + ", ".join(
                f"{blk}[{i + 1}].{V.O_VALUE}" for i in range(n)) + "}"
        else:
            mod = f"{V.P_MIN} = {mo_num(lo[0])}, {V.P_MAX} = {mo_num(hi[0])}"
            if nom:
                mod = f"{V.P_NOMINAL} = {mo_num(nom[0])}, " + mod
            decl.append(f"{V.INTERVAL} {blk}({mod})")
            mods.at(_path(u.name)).binding = f"{blk}.{V.O_VALUE}"
        blocks.append((V.INTERVAL, blk, comps))

    # initial sets -> one Box
    if sp.initial:
        lo_all, hi_all, nom_all, targets = [], [], [], []
        box = names.take(V.INITIAL_BOX)
        for ib in sp.initial:
            v = var[ib.name]
            comps = _components(ib.name, v.dims)
            lo, hi = _per(ib.lo, len(comps)), _per(ib.hi, len(comps))
            st = [num(s) for s in (v.start or [])]
            if len(st) != len(comps):
                st = [None] * len(comps)
            k0 = len(targets) + 1
            for c, a, b, s in zip(comps, lo, hi, st):
                lo_all.append(a)
                hi_all.append(b)
                nom_all.append(s if s is not None and a <= s <= b else (a + b) / 2)
                targets.append(c)
                if s is not None and not (a <= s <= b):
                    notes.append(Note("info", f"`{c}`: plant start {s} is outside its initial set; "
                                              "Box nominal set to the midpoint"))
            if v.dims:
                rng = f"{box}.{V.O_VALUE}[{k0}:{len(targets)}]"
                mods.at(_path(ib.name)).attrs.append(f"start = {rng}")
            else:
                mods.at(_path(ib.name)).attrs.append(f"start = {box}.{V.O_VALUE}[{k0}]")
            if v.fixed is not True:
                notes.append(Note("lossy", f"`{ib.name}` has initialSet but is not `fixed = true` in "
                                           "the plant; its start value may not be an initial condition"))
        decl.append(f"{V.BOX} {box}({V.P_NOMINAL} = {mo_vec(nom_all)}, {V.P_MIN} = "
                    f"{mo_vec(lo_all)}, {V.P_MAX} = {mo_vec(hi_all)})")
        blocks.append((V.BOX, box, targets))

    # disturbances -> PeakBounded / BallBounded
    for d in sp.disturbances:
        v = var[d.name]
        comps = _components(d.name, v.dims)
        blk = names.take(d.name)
        if d.norm == "2":
            decl.append(f"{V.BALL} {blk}({V.P_N} = {len(comps)}, {V.P_RADIUS} = {mo_num(d.bound)})")
            for i, c in enumerate(comps):
                eqs.append(f"{V.PLANT}.{c} = {blk}.{V.O_Y}[{i + 1}];")
            blocks.append((V.BALL, blk, comps))
            continue
        b = _per(d.bound, len(comps))
        if v.dims:
            mod = (f"each {V.P_BOUND} = {mo_num(b[0])}" if len(set(b)) == 1
                   else f"{V.P_BOUND} = {mo_vec(b)}")
            decl.append(f"{V.PEAK} {blk}[{len(comps)}]({mod})")
            for i, c in enumerate(comps):
                eqs.append(f"{V.PLANT}.{c} = {blk}[{i + 1}].{V.O_Y};")
        else:
            decl.append(f"{V.PEAK} {blk}({V.P_BOUND} = {mo_num(b[0])})")
            eqs.append(f"{V.PLANT}.{d.name} = {blk}.{V.O_Y};")
        blocks.append((V.PEAK, blk, comps))

    # references -> Reference chains
    refs = {r.name: r for r in sp.references}
    derived = {r.derivative for r in sp.references if r.derivative}
    heads = [r for r in sp.references if r.name not in derived]
    seen = set()
    chains = []
    for h in heads:
        chain, cur = [], h.name
        while cur is not None and cur not in seen:
            seen.add(cur)
            chain.append(cur)
            nxt = refs[cur].derivative if cur in refs else None
            cur = nxt
        chains.append(chain)
    for r in sp.references:
        if r.name not in seen:
            raise ValueError(f"reference cycle through {r.name}")
    for chain in chains:
        if len(chain) < 2:
            r = refs[chain[0]]
            raise ValueError(f"reference `{chain[0]}` has no derivative chain"
                             + (f" (ignored keys {r.extra})" if r.extra else "")
                             + "; DynaCert 2's Reference needs order >= 1")
        for nm in chain:
            if nm not in var or var[nm].role != "input":
                raise ValueError(f"reference chain member `{nm}` is not a free input")
            if nm in refs and refs[nm].extra:
                notes.append(Note("lossy", f"`{nm}`: reference keys {refs[nm].extra} are not read "
                                           "by DynaCert 1 and are not converted"))
        order = len(chain) - 1
        dims = var[chain[0]].dims
        comps0 = _components(chain[0], dims)
        n = len(comps0)
        starts = []
        for nm in chain[:-1]:
            st = refs[nm].start if nm in refs else None
            if st is None:
                raise ValueError(f"reference `{nm}` has no start; DynaCert 2's Reference fixes "
                                 "every start but the last derivative's")
            starts.append(_per(st, n))
        last = chain[-1]
        if last in refs and refs[last].start is not None:
            notes.append(Note("lossy", f"`{last}`: start of the free last derivative is dropped "
                                       "(Reference leaves it free)"))
        if last not in refs:
            notes.append(Note("info", f"`{last}` is named as a derivative but not annotated; it is "
                                      "the free last output of the Reference"))
        want = V.REFERENCE_INSTANCE if len(chains) == 1 else chain[0]
        for nm in chain:
            if var[nm].dims != dims:
                raise ValueError(f"reference chain {chain} mixes shapes")
        # one scalar Reference per component (the spec reader takes no arrays of References)
        for i in range(n):
            blk = names.take(want if n == 1 and not dims else f"{want}_{i + 1}")
            mod = f"{V.P_ORDER} = {order}, {V.P_START} = {mo_num(starts[0][i])}"
            if order > 1:
                mod += f", {V.P_DER_START} = {mo_vec([s[i] for s in starts[1:]])}"
            decl.append(f"{V.REFERENCE} {blk}({mod})")
            comps = [_components(nm, dims)[i] for nm in chain]
            for k, c in enumerate(comps):
                eqs.append(f"{V.PLANT}.{c} = {blk}.{V.O_Y}[{k + 1}];")
            blocks.append((V.REFERENCE, blk, comps))

    # free inputs with no assumption
    bound_inputs = set(refs) | {r.derivative for r in sp.references if r.derivative} \
        | {d.name for d in sp.disturbances}
    free = [v.name for v in m.variables if v.role == "input" and v.name not in bound_inputs]
    for f in free:
        # DynaCert 1 quantifies over every value of an unannotated input. No DynaCert 2 block
        # means "any signal", so the input is lifted to a free input of the envelope; the claim
        # generator then quantifies over it as DynaCert 1 did. Outside the semantics table.
        v = var[f]
        blk = names.take(f)
        dims = f"[{','.join(str(int(x)) for x in v.dims)}]" if v.dims else ""
        decl.append(f'input Real {blk}{dims} "UNCONSTRAINED: unannotated in DynaCert 1 (any '
                    'signal); no DynaCert 2 block"')
        eqs.append(f"{V.PLANT}.{f} = {blk};")
        blocks.append(("(free input)", blk, [f]))
        notes.append(Note("unconstrained", f"`{f}`: unannotated input (any signal in DynaCert 1); "
                                           "lifted to a free `input` of the envelope, outside the "
                                           "semantics table"))
    if not sp.certify:
        notes.append(Note("info", "no `certify` annotation: DynaCert 1 states no claim for this "
                                  "model; the guarantees model is empty"))

    for (nm, key, val) in sp.hints:
        notes.append(Note("hint", f"`{nm}`: `{key} = {val!r}` is a DynaCert 1 method hint "
                                  "(not part of the claim); not converted"))
    for (nm, key) in sp.inactive:
        notes.append(Note("info", f"`{nm}`: `{key}` annotation is inactive in DynaCert 1 (the "
                                  "enclosing model binds this input); not converted"))
    if sp.method:
        notes.append(Note("hint", f"model `method = {sp.method!r}` is a method choice, not part "
                                  "of the claim; not converted"))

    plant_mod = mods.render()
    plant_decl = f"{m.name} {V.PLANT}" + (f"({plant_mod})" if plant_mod else "")

    env = [f'model {env_name} "Assumptions for {m.name} (converted from DynaCert 1 annotations)"']
    for d in decl:
        env.append(f"  {d};")
    env.append(f"  {plant_decl};")
    if eqs:
        env.append("equation")
        env += [f"  {e}" for e in eqs]
    env.append(f"end {env_name};")
    envelope_src = _header(source_label, m.name) + "\n".join(env) + "\n"

    # guarantees
    gnames = Names(names.used)
    gdecl, geqs, limits = [], [], {}
    uses_placeholder = False
    for c in sp.certify:
        v = var[c]
        comps = _components(c, v.dims)
        lims, ids, descs = [], [], []
        for comp in comps:
            ob = bounds.get(comp)
            if ob is None:
                lims.append(None)
                uses_placeholder = True
                notes.append(Note("placeholder", f"`{comp}`: no DynaCert 1 certificate; limit is "
                                                 "a 1e9 placeholder"))
            else:
                lims.append(ob.bound)
                if ob.current is False:
                    notes.append(Note("stale", f"`{comp}`: bound {ob.bound} is from a certificate "
                                               f"of an older version of the model ({ob.source})"))
            limits[comp] = (lims[-1], ob)
            ids.append(f"REQ-{short}-{comp}")
            descs.append(ob)
        blk = gnames.take(c)

        def lim(x):
            return f"{mo_num(PLACEHOLDER)} /* PLACEHOLDER */" if x is None else mo_num(x)

        if v.dims:
            gdecl.append(f"{V.BOUND} {blk}[{len(comps)}]({V.P_LIMIT} = {{{', '.join(lim(x) for x in lims)}}}, "
                         f"{V.P_ID} = {{{', '.join(chr(34) + i + chr(34) for i in ids)}}})"
                         + _desc(descs))
            for i, comp in enumerate(comps):
                geqs.append(f"{blk}[{i + 1}].{V.I_U} = {V.PLANT}.{comp};")
        else:
            gdecl.append(f'{V.BOUND} {blk}({V.P_LIMIT} = {lim(lims[0])}, {V.P_ID} = "{ids[0]}")'
                         + _desc(descs))
            geqs.append(f"{blk}.{V.I_U} = {V.PLANT}.{c};")
        blocks.append((V.BOUND, blk, comps))
    if sp.horizon is not None:
        gdecl.append(f"{V.HORIZON} {gnames.take(V.HORIZON_INSTANCE)}({V.P_T} = {mo_num(sp.horizon)})")
        blocks.append((V.HORIZON, V.HORIZON_INSTANCE, [str(sp.horizon)]))
    gua = [f'model {gua_name} "Guarantees for {m.name} (converted from DynaCert 1 certify annotations)"',
           f"  extends {env_name};"]
    if uses_placeholder:
        gua.append("  // PLACEHOLDER limits (1e9): DynaCert 1 has no certified bound for these outputs;")
        gua.append("  // replace each with the requirement's limit.")
    gua += [f"  {d};" for d in gdecl]
    if geqs:
        gua.append("equation")
        gua += [f"  {e}" for e in geqs]
    gua.append(f"end {gua_name};")
    guarantees_src = _header(source_label, m.name) + "\n".join(gua) + "\n"

    return Conversion(m.name, short, Path(m.file).name, plant_src, env_name, envelope_src,
                      gua_name, guarantees_src, notes, limits, blocks)


def _desc(obs) -> str:
    obs = [o for o in obs if o is not None]
    if not obs:
        return ' "PLACEHOLDER limit: no DynaCert 1 certificate"'
    methods = sorted({o.method for o in obs})
    srcs = sorted({o.source for o in obs})
    stale = " (certificate of an older model version)" if any(o.current is False for o in obs) else ""
    return f' "DynaCert 1 certified bound, {"/".join(methods)}: {", ".join(srcs)}{stale}"'


def _header(source_label: str, model: str) -> str:
    return (f"// GENERATED by dynacert.convert from DynaCert 1 model {model} ({source_label}).\n"
            "// See PROVENANCE.md in this directory.\n")
