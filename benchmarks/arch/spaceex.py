"""SpaceEx XML (+ .cfg) for linear and affine-uncertain models, as used in ARCH-COMP AFF.

A model here is a :class:`LinearModel`

    x' = (A0 + sum_i theta_i A_i) x + B u + c,    y = C x,
    u(t) in [u_lo, u_hi] (time-varying),  theta_i in [lo_i, hi_i] (constant),
    x(0) in [x0_lo, x0_hi],  t in [0, T].

``to_xml`` writes the ARCH-COMP style single-location automaton (component ``core_component``
plus the ``system`` network that binds it); constant parameters are ``dynamics="const"``
variables constrained in the .cfg ``initially``, inputs are ``dynamics="any"`` variables
constrained by the invariant, outputs are equalities in the invariant (as in the published
ISS and Building files). ``parse_xml`` reads that subset back, including the published ARCH
files (flows and output equalities that are linear in the states and inputs, with constant
parameters multiplying states).
"""

from __future__ import annotations

import itertools
import re
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path

import numpy as np

NS = "http://www-verimag.imag.fr/xml-namespaces/sspaceex"


@dataclass
class LinearModel:
    name: str
    A: np.ndarray                         # nominal / constant part A0 (n x n)
    B: np.ndarray                         # n x m (m may be 0)
    C: np.ndarray                         # p x n
    x0_lo: np.ndarray
    x0_hi: np.ndarray
    u_lo: np.ndarray = field(default_factory=lambda: np.zeros(0))
    u_hi: np.ndarray = field(default_factory=lambda: np.zeros(0))
    c: np.ndarray | None = None           # affine term (n)
    params: list = field(default_factory=list)   # [(name, lo, hi, A_i)] constant uncertain
    T: float = 10.0
    states: list | None = None
    inputs: list | None = None
    outputs: list | None = None
    time_varying_params: bool = False     # theta(t) (CORA linParamSys 'varParam')

    def __post_init__(self):
        self.A = np.asarray(self.A, float)
        n = self.A.shape[0]
        self.B = np.asarray(self.B, float).reshape(n, -1)
        self.C = np.asarray(self.C, float).reshape(-1, n)
        self.x0_lo = np.asarray(self.x0_lo, float).reshape(n)
        self.x0_hi = np.asarray(self.x0_hi, float).reshape(n)
        m = self.B.shape[1]
        self.u_lo = np.asarray(self.u_lo, float).reshape(m) if m else np.zeros(0)
        self.u_hi = np.asarray(self.u_hi, float).reshape(m) if m else np.zeros(0)
        if self.c is not None:
            self.c = np.asarray(self.c, float).reshape(n)
        self.states = self.states or [f"x{i + 1}" for i in range(n)]
        self.inputs = self.inputs or [f"u{j + 1}" for j in range(m)]
        self.outputs = self.outputs or [f"y{k + 1}" for k in range(self.C.shape[0])]

    @property
    def n(self):
        return self.A.shape[0]

    def vertices(self) -> list[np.ndarray]:
        """A at the corners of the parameter box."""
        if not self.params:
            return [self.A]
        out = []
        for cor in itertools.product(*[(lo, hi) for _, lo, hi, _ in self.params]):
            out.append(self.A + sum(t * Ai for t, (_, _, _, Ai) in zip(cor, self.params)))
        return out


# --- writing ----------------------------------------------------------------------------------

def _num(v: float) -> str:
    return repr(float(v)) if v != int(v) or abs(v) >= 1e15 else str(int(v))


def _lin(coeffs, names, const=0.0) -> str:
    terms = []
    for a, nm in zip(coeffs, names):
        if a == 0:
            continue
        if a == 1:
            terms.append(f"+ {nm}")
        elif a == -1:
            terms.append(f"- {nm}")
        else:
            terms.append(f"{'+' if a > 0 else '-'} {_num(abs(a))}*{nm}")
    if const:
        terms.append(f"{'+' if const > 0 else '-'} {_num(abs(const))}")
    if not terms:
        return "0"
    s = " ".join(terms)
    return s[2:] if s.startswith("+ ") else "-" + s[2:]


def _param(parent, name, dyn, controlled=True):
    ET.SubElement(parent, "param", name=name, type="real", local="false", d1="1", d2="1",
                  dynamics=dyn, controlled="true" if controlled else "false")


def flow_exprs(mdl: LinearModel) -> list[str]:
    out = []
    for i, x in enumerate(mdl.states):
        rhs = _lin(mdl.A[i], mdl.states, 0.0 if mdl.c is None else mdl.c[i])
        extra = _lin(mdl.B[i], mdl.inputs) if mdl.B.shape[1] else "0"
        for nm, _, _, Ai in mdl.params:
            for j, a in enumerate(Ai[i]):
                if a:
                    extra += f" {'+' if a > 0 else '-'} {_num(abs(a))}*{nm}*{mdl.states[j]}"
        parts = [p for p in (rhs, extra) if p != "0"]
        e = " + ".join(parts) if parts else "0"
        out.append(f"{x}' == {e}".replace("+ -", "- "))
    return out


def to_xml(mdl: LinearModel) -> str:
    root = ET.Element("sspaceex", xmlns=NS, version="0.2", math="SpaceEx")
    core = ET.SubElement(root, "component", id="core_component")
    for x in mdl.states:
        _param(core, x, "any")
    for u in mdl.inputs:
        _param(core, u, "any")
    for y in mdl.outputs:
        _param(core, y, "any")
    for nm, *_ in mdl.params:
        _param(core, nm, "any" if mdl.time_varying_params else "const")
    _param(core, "t", "any")
    _param(core, "stoptime", "const")
    loc = ET.SubElement(core, "location", id="1", name="Model", x="300.0", y="300.0",
                        width="400.0", height="400.0")
    inv = ["t <= stoptime"]
    for j, u in enumerate(mdl.inputs):
        inv.append(f"{u} >= {_num(mdl.u_lo[j])} & {u} <= {_num(mdl.u_hi[j])}")
    if mdl.time_varying_params:
        for nm, lo, hi, _ in mdl.params:
            inv.append(f"{nm} >= {_num(lo)} & {nm} <= {_num(hi)}")
    for k, y in enumerate(mdl.outputs):
        inv.append(f"{y} == {_lin(mdl.C[k], mdl.states)}")
    ET.SubElement(loc, "invariant").text = "\n & ".join(inv)
    ET.SubElement(loc, "flow").text = "\n & ".join(flow_exprs(mdl) + ["t' == 1"])
    net = ET.SubElement(root, "component", id="system")
    names = mdl.states + mdl.inputs + mdl.outputs + [p[0] for p in mdl.params] + ["t", "stoptime"]
    for nm in names:
        dyn = "const" if nm == "stoptime" or (
            nm in [p[0] for p in mdl.params] and not mdl.time_varying_params) else "any"
        _param(net, nm, dyn)
    bind = ET.SubElement(net, "bind", component="core_component", **{"as": "model"})
    for nm in names:
        ET.SubElement(bind, "map", key=nm).text = nm
    ET.indent(root, "  ")
    return '<?xml version="1.0" encoding="iso-8859-1"?>\n' + ET.tostring(root, "unicode") + "\n"


def to_cfg(mdl: LinearModel, sampling_time: float | None = None, forbidden: str | None = None) -> str:
    init = [f"{_num(lo)} <= {x} <= {_num(hi)}" if lo != hi else f"{x} == {_num(lo)}"
            for x, lo, hi in zip(mdl.states, mdl.x0_lo, mdl.x0_hi)]
    if not mdl.time_varying_params:
        init += [f"{_num(lo)} <= {nm} <= {_num(hi)}" for nm, lo, hi, _ in mdl.params]
    init += ["t == 0", f"stoptime == {_num(mdl.T)}"]
    lines = ['system = "system"',
             f'initially = "{" & ".join(init)}"',
             'scenario = "supp"', 'directions = "box"',
             f"sampling-time = {_num(sampling_time or mdl.T / 1000)}",
             f"time-horizon = {_num(mdl.T)}", "iter-max = 1",
             f'output-variables = "t,{",".join(mdl.outputs)}"', 'output-format = "INTV"',
             "rel-err = 1.0e-12", "abs-err = 1.0e-13"]
    if forbidden:
        lines.append(f'forbidden = "{forbidden}"')
    return "\n".join(lines) + "\n"


def write(mdl: LinearModel, out_dir: Path, **cfg) -> tuple[Path, Path]:
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    xp, cp = out_dir / f"{mdl.name}.xml", out_dir / f"{mdl.name}.cfg"
    xp.write_text(to_xml(mdl), encoding="iso-8859-1")
    cp.write_text(to_cfg(mdl, **cfg))
    return xp, cp


# --- reading ----------------------------------------------------------------------------------

_NUM = r"(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?"
_TERM = re.compile(r"\s*([+-])?\s*((?:" + _NUM + r"|[A-Za-z_][\w.]*)(?:\s*\*\s*(?:" + _NUM +
                   r"|[A-Za-z_][\w.]*))*)\s*")


def parse_linear(expr: str) -> dict:
    """Sum of products of numbers and names -> {tuple(sorted names): coefficient}."""
    expr = expr.strip()
    out: dict = {}
    pos = 0
    first = True
    while pos < len(expr):
        m = _TERM.match(expr, pos)
        if not m or m.end() == pos or (not first and not m.group(1)):
            raise ValueError(f"cannot parse linear expression at {expr[pos:pos + 40]!r}")
        first = False
        sign = -1.0 if m.group(1) == "-" else 1.0
        coef, names = sign, []
        for f in m.group(2).split("*"):
            f = f.strip()
            if re.fullmatch(_NUM, f):
                coef *= float(f)
            else:
                names.append(f)
        key = tuple(sorted(names))
        out[key] = out.get(key, 0.0) + coef
        pos = m.end()
    return out


def _conjuncts(text: str) -> list[str]:
    return [c.strip() for c in text.replace("\n", " ").split("&") if c.strip()]


def parse_xml(text: str, name: str = "model", x0_lo=None, x0_hi=None, T=10.0,
              param_ranges: dict | None = None) -> LinearModel:
    """Read a single-location linear SpaceEx automaton (the first component with a location).

    States are the variables with a flow (``t`` with ``t' == 1`` is dropped); inputs are the
    remaining names in the flows that are not parameters in ``param_ranges``; outputs are the
    invariant equalities ``y == expr``; input bounds come from invariant ``u >= a``/``u <= b``.
    Initial sets and horizon are not part of the XML (they are in the .cfg or the benchmark
    description), so they are passed in."""
    root = ET.fromstring(text)
    comps = [c for c in root if c.tag.endswith("component") and c.find(f"{{{NS}}}location") is not None]
    if len(comps) != 1:
        raise ValueError("expected exactly one base component with a location")
    locs = comps[0].findall(f"{{{NS}}}location")
    if len(locs) != 1:
        raise ValueError("only single-location (affine) automata are supported")
    loc = locs[0]
    flows = {}
    for cj in _conjuncts(loc.find(f"{{{NS}}}flow").text):
        lhs, rhs = cj.split("==")
        flows[lhs.strip().rstrip("'").strip()] = parse_linear(rhs)
    if "t" in flows and flows["t"] == {(): 1.0}:
        del flows["t"]
    states = list(flows)
    param_ranges = param_ranges or {}
    pnames = list(param_ranges)
    inputs = []
    for f in flows.values():
        for key in f:
            for nm in key:
                if nm not in states and nm not in pnames and nm not in inputs:
                    inputs.append(nm)
    inputs.sort(key=lambda s: (re.sub(r"\d+$", "", s), int(re.search(r"(\d*)$", s).group(1) or 0)))
    n, m = len(states), len(inputs)
    si = {x: i for i, x in enumerate(states)}
    ui = {u: j for j, u in enumerate(inputs)}
    A, B, c = np.zeros((n, n)), np.zeros((n, m)), np.zeros(n)
    Ap = {p: np.zeros((n, n)) for p in pnames}
    for i, x in enumerate(states):
        for key, v in flows[x].items():
            ps = [k for k in key if k in pnames]
            vs = [k for k in key if k not in pnames]
            if len(vs) > 1 or len(ps) > 1:
                raise ValueError(f"nonlinear term {key} in {x}'")
            if not vs:
                if ps:
                    raise ValueError(f"parameter-only term {key} in {x}' (not supported)")
                c[i] += v
            elif vs[0] in si:
                (Ap[ps[0]] if ps else A)[i, si[vs[0]]] += v
            elif vs[0] in ui and not ps:
                B[i, ui[vs[0]]] += v
            else:
                raise ValueError(f"term {key} in {x}'")
    outputs, Crows = [], []
    u_lo, u_hi = np.full(m, -np.inf), np.full(m, np.inf)
    inv = loc.find(f"{{{NS}}}invariant")
    for cj in _conjuncts(inv.text if inv is not None else ""):
        cj = cj.replace("&lt;", "<").replace("&gt;", ">")
        if "==" in cj:
            lhs, rhs = (s.strip() for s in cj.split("=="))
            row = np.zeros(n)
            for key, v in parse_linear(rhs).items():
                if len(key) != 1 or key[0] not in si:
                    raise ValueError(f"output {lhs} is not linear in the states")
                row[si[key[0]]] += v
            outputs.append(lhs)
            Crows.append(row)
            continue
        mm = re.fullmatch(r"([A-Za-z_]\w*)\s*(<=|>=)\s*(" + _NUM + r"|-" + _NUM + r")", cj)
        if mm and mm.group(1) in ui:
            j = ui[mm.group(1)]
            if mm.group(2) == ">=":
                u_lo[j] = float(mm.group(3))
            else:
                u_hi[j] = float(mm.group(3))
    C = np.array(Crows) if Crows else np.zeros((0, n))
    x0_lo = np.zeros(n) if x0_lo is None else x0_lo
    x0_hi = np.zeros(n) if x0_hi is None else x0_hi
    params = [(p, lo, hi, Ap[p]) for p, (lo, hi) in param_ranges.items()]
    return LinearModel(name, A, B, C, x0_lo, x0_hi, u_lo, u_hi,
                       c if c.any() else None, params, T, states, inputs, outputs or None)


def affine_from_vertices(vertices, ranges) -> tuple[np.ndarray, list]:
    """Multi-affine A(theta) from its 2^k corner values (corners in itertools.product order of
    (lo, hi) per parameter). Returns (A at theta = lo, [(subset, coefficient matrix)]) with
    A(theta) = A_lo + sum_S prod_{i in S} (theta_i - lo_i) * M_S. Affine models have only
    singleton subsets."""
    k = len(ranges)
    V = [np.asarray(v, float) for v in vertices]
    if len(V) != 2 ** k:
        raise ValueError("need 2^k vertices")
    # Moebius transform on the corner lattice, scaled by the box widths
    coef = {}
    for bits in itertools.product((0, 1), repeat=k):
        S = tuple(i for i in range(k) if bits[i])
        acc = np.zeros_like(V[0])
        for sub in itertools.product((0, 1), repeat=k):
            if any(sub[i] and not bits[i] for i in range(k)):
                continue
            sgn = (-1) ** (sum(bits) - sum(sub))
            idx = int("".join(map(str, sub)), 2) if k else 0
            acc = acc + sgn * V[idx]
        w = np.prod([ranges[i][1] - ranges[i][0] for i in S]) if S else 1.0
        coef[S] = acc / w
    tol = 1e-12 * max(1.0, max(np.abs(v).max() for v in V))
    return coef[()], [(S, M) for S, M in coef.items() if S and np.abs(M).max() > tol]
