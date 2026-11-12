"""Linear problems: error coordinates, LTI matrices and proof multipliers (DynaCert 1 port).

Copied from DynaCert 1 (`pipeline.linear_problem`, `pipeline.lti_search` and the data classes
of `emit_lti`), so the numerics are identical: DynaCert 1 is the oracle. Untrusted. Reads the
model and a DynaCert 1 style spec view (`spec1.from_spec`); the Lean text is optional (only the
emitter's decimal-literal rewriting needs it).
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass, field
from fractions import Fraction

import sympy as sp

from ... import lean as lean_mod
from ...model import Model
from . import analysis as an
from . import lti, scalarize
from . import spec1 as spec_mod


class CertError(Exception):
    """The method does not apply (the message says why) or its search failed."""


DEC_LIT = re.compile(r"(?<![\w.])(\d+\.\d+(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)(?![\w.])")


def decimal_literals(lean_src: str | None) -> list[str]:
    """Every decimal literal in rumoca's Model.lean (they need exact rewriting for `ring`).
    Empty without the Lean text (the search does not need it; the emitter does)."""
    if lean_src is None:
        return []
    body = lean_src.split("namespace", 1)[-1]
    seen = []
    for m in DEC_LIT.finditer(body):
        if m.group(1) not in seen:
            seen.append(m.group(1))
    return seen


@dataclass
class Term:
    coeff: Fraction
    kind: str   # "x" (state) or "u" (reference input)
    fld: str    # Lean field name


@dataclass
class Coord:
    name: str
    terms: list[Term]


@dataclass
class Reference:
    fld: str                 # Lean field of the reference input
    deriv: str | None        # Lean field of its derivative input
    start: Fraction | None   # value at t = 0


@dataclass
class Output:
    name: str                # Modelica name
    lean_term: str           # e.g. "(x t).e" or "(y t).e"
    kind: str                # "state" (claim on Icc) | "algebraic" (claim on Ico)
    row: list                # coefficients over the coordinates
    mult: list               # (eq index, λ) proving lean_term = row · z


@dataclass
class InitialBox:
    """Initial set from `initialSet` annotations: `z₀ = c + G e`, `|eᵢ| ≤ ρᵢ`, with `c` the
    frame at the box centre (`LinearProblem.x0`) and `e` the annotated states minus their
    midpoints."""
    states: list    # (Lean field, lo, hi) of the annotated states, in annotation order
    others: list    # Lean fields of the remaining states (they keep `Initial`)
    G: list         # n × k: coefficient of each annotated state in each coordinate
    rho: list       # half-widths


@dataclass
class LinearProblem:
    model_name: str
    ns: str
    module: str
    states: list[str]                 # all state fields, declaration order
    coords: list[Coord]
    dists: list[str]
    dist_bounds: list[Fraction]
    refs: list[Reference]
    A: list
    B: list
    n_bound: int
    n_eqs: int
    n_init: int
    multipliers: list                 # per coordinate
    x0: list
    literals: list[str] = field(default_factory=list)
    outputs: list[Output] = field(default_factory=list)
    # polytopic variant (uncertain parameters): None for a single LTI model
    params_ok: list | None = None     # ("eq", fld, value) | ("range", fld, lo, hi), Bound order
    vertices: list | None = None      # vertex matrices A_σ
    weights: list | None = None       # list of factor lists [(fld, lo, hi, "up"|"down")]
    # initial set (`initialSet` annotations): None keeps `Initial p (x 0)`
    init_box: InitialBox | None = None
    # array variables (scalarize.py); None for a model with scalar variables only.
    # `states` then lists the array fields (the conjuncts of `IsSolutionOn`), `state_hyps` maps
    # each scalar state term (`x 0`) to (conjunct, Lean index arguments), and `eq_handles[k]`
    # proves scalar equation `k` from the conjuncts `eq0`, `eq1`, … of `Equations`.
    state_hyps: dict | None = None
    eq_handles: list | None = None
    n_conj: int = 0



_E = sys.modules[__name__]


def linear_problem(m: Model, sp_: spec_mod.Spec, lean_src: str | None = None):
    """Coordinates, LTI matrices, and proof multipliers for a linear model."""
    E = _E
    base = m
    try:  # array variables: one scalar coordinate per element (scalarize.py)
        m, sp_ = scalarize.view(m, sp_, lean_src)
    except scalarize.ScalarizeError as err:
        raise CertError(str(err)) from err
    arrays = isinstance(m, scalarize.ScalarModel)
    if not sp_.certify:
        raise CertError("nothing to certify: annotate outputs with __Dynacert(certify)")
    eqs = []
    for e in m.equations:
        if not isinstance(e, sp.Equality):
            raise CertError("structured (array/for) equations are not supported by this method")
        eqs.append(e)
    states = m.states
    xs = [v.symbol for v in states]
    ders = [m.der[v.name] for v in states]
    for d in sp_.disturbance_names:
        if m.var(d).role != "input":
            raise CertError(f"disturbance {d} is not an input")
    ws = [m.var(d).symbol for d in sp_.disturbance_names]
    refs = {r.name: r for r in sp_.references}
    for r in sp_.references:
        if m.var(r.name).role != "input" or (r.derivative and m.var(r.derivative).role != "input"):
            raise CertError(f"reference {r.name}: references and their derivatives must be inputs")
    unc = {u.name: u for u in sp_.uncertain}
    for u in sp_.uncertain:
        if m.var(u.name).role not in ("parameter", "constant"):
            raise CertError(f"uncertain {u.name} is not a parameter")
    thetas = [m.var(u.name).symbol for u in sp_.uncertain]
    pvals = {k_: v_ for k_, v_ in m.param_values().items() if k_ not in thetas}
    res = an.substitute_params(eqs, pvals)
    try:
        ex = an.eliminate(res, ders, [v.symbol for v in m.algebraics])
    except ValueError as err:
        raise CertError(str(err)) from err
    subs_x = dict(ex.alg)

    def expr_of(name):  # output as an expression in states and inputs
        v = m.var(name)
        if v.role == "state":
            return v.symbol
        if v.role in ("algebraic", "output"):
            return sp.expand(subs_x[v.symbol])
        raise CertError(f"cannot certify {name} (role {v.role})")

    ref_syms = [m.var(r).symbol for r in refs]
    in_syms = {v.symbol for v in m.inputs}
    out_exprs = {n: expr_of(n) for n in sp_.certify}
    uses_refs = any(sp.expand(e).free_symbols & in_syms for e in out_exprs.values())

    # coordinates: linear forms in states and reference inputs
    if not uses_refs:
        forms = [(v.name, {v.symbol: sp.Integer(1)}) for v in states]
    else:
        forms = []
        for n_, e in out_exprs.items():
            bad = e.free_symbols - set(xs) - set(ref_syms)
            if bad:
                raise CertError(f"output {n_} depends on {bad}, which are neither states nor "
                                "declared references")
            co = {s: sp.diff(e, s) for s in list(xs) + ref_syms}
            if any(c.free_symbols for c in co.values()) or sp.expand(
                    e - sum(c * s for s, c in co.items())) != 0:
                raise CertError(f"output {n_} is not linear in states and references")
            forms.append((n_, {s: c for s, c in co.items() if c != 0}))
    # derivative of each coordinate
    sym_der = {x: ex.der[d] for x, d in zip(xs, ders)}
    sym_der_lean = {x: d for x, d in zip(xs, ders)}
    for r in refs.values():
        if r.derivative:
            sym_der[m.var(r.name).symbol] = m.var(r.derivative).symbol
            sym_der_lean[m.var(r.name).symbol] = m.var(r.derivative).symbol
    if uses_refs:   # DynaCert 2: add derivative coordinates until the span is closed
        forms = close_coordinates(forms, sym_der, xs, ref_syms, ws, thetas,
                                  {v.symbol: v.name for v in m.variables if v.scalar})
    zexpr = [sum(c * s for s, c in f.items()) for _, f in forms]
    zdot, zdot_lean = [], []
    for _, f in forms:
        for s in f:
            if s not in sym_der:
                raise CertError(f"reference {s} has no declared derivative")
        zdot.append(sp.expand(sum(c * sym_der[s] for s, c in f.items())))
        zdot_lean.append(sum(c * sym_der_lean[s] for s, c in f.items()))
    # solve ż = A z + B w as an identity in states and inputs
    k, mm = len(forms), len(ws)
    Asym = sp.Matrix(k, k, lambda i, j: sp.Symbol(f"_A{i}_{j}"))
    Bsym = sp.Matrix(k, mm, lambda i, j: sp.Symbol(f"_B{i}_{j}"))
    A, B = [], []
    for i in range(k):
        ident_ = sp.expand(zdot[i] - sum(Asym[i, j] * zexpr[j] for j in range(k))
                           - sum(Bsym[i, j] * ws[j] for j in range(mm)))
        unknowns = list(Asym.row(i)) + list(Bsym.row(i))
        syms = sorted(ident_.free_symbols - set(unknowns) - set(thetas), key=str)
        coeffs = sp.Poly(ident_, *syms).coeffs() if syms else [ident_]
        sol = sp.linsolve(coeffs, unknowns)
        if not sol:
            raise CertError(f"coordinates {[n for n, _ in forms]} are not closed under the "
                            "dynamics (certify more outputs, or the model is not LTI in them)")
        (vals,) = sol
        free = {s: 0 for v in vals for s in sp.sympify(v).free_symbols if s not in thetas}
        vals = [sp.simplify(sp.sympify(v).subs(free)) for v in vals]
        A.append(vals[:k])
        B.append(vals[k:])
    # B must not depend on uncertain parameters; A must be multi-affine in them
    for row in B:
        for b in row:
            if b.free_symbols:
                raise CertError(f"input matrix depends on uncertain parameters ({b})")
    B = [[an.to_fraction(b) for b in row] for row in B]
    vertices = weights = None
    if thetas:
        for row in A:
            for a in row:
                num, den = sp.fraction(sp.together(a))
                if den.free_symbols:
                    raise CertError(f"A depends non-polynomially on uncertain parameters ({a})")
                pa = sp.Poly(sp.expand(a), *thetas)
                if any(d > 1 for mono in pa.monoms() for d in mono):
                    raise CertError(f"A is not multi-affine in the uncertain parameters ({a})")
        import itertools
        corners = list(itertools.product(*[(unc[str_name].lo, unc[str_name].hi)
                                           for str_name in [u.name for u in sp_.uncertain]]))
        vertices = [[[an.to_fraction(sp.sympify(a).subs(dict(zip(thetas, map(an.rat, cor)))))
                      for a in row] for row in A] for cor in corners]
        weights = []
        for cor in corners:
            f = []
            for u, val in zip(sp_.uncertain, cor):
                f.append((m.var(u.name).lean, u.lo, u.hi, "up" if val == u.hi else "down"))
            weights.append(f)
        Aexpr = A  # symbolic in θ
        nominal = {th: v_ for th, v_ in m.param_values().items() if th in thetas}
        A = [[an.to_fraction(sp.nsimplify(sp.sympify(a).subs(nominal), rational=True))
              for a in row] for row in Aexpr]
    else:
        A = [[an.to_fraction(a) for a in row] for row in A]
        Aexpr = [[an.rat(a) for a in row] for row in A]
    theta_names = {th: f"p.{m.var(u.name).lean}" for th, u in zip(thetas, sp_.uncertain)}
    mult = []
    for i in range(k):
        tgt = zdot_lean[i] - (sum(sp.sympify(a) * z for a, z in zip(Aexpr[i], zexpr))
                              + sum(an.rat(b) * w for b, w in zip(B[i], ws)))
        mu = an.multipliers(res, sp.expand(tgt), params=thetas)
        mult.append([(e, cf if isinstance(cf, Fraction) else lean_mod.sympy_to_lean(cf, theta_names))
                     for e, cf in mu])
    # initial coordinates
    vals = m.param_values()
    init = {}
    for v in states:
        if v.start is not None:
            init[v.symbol] = sp.nsimplify(sp.sympify(v.start).subs(vals).subs(vals), rational=True)
    for r in refs.values():
        if r.start is not None:
            init[m.var(r.name).symbol] = an.rat(r.start)
    # initial boxes (`initialSet`): the box centre replaces the start value; z₀ = c + G e
    boxes = getattr(sp_, "initial", None) or []
    for b in boxes:
        init[m.var(b.name).symbol] = an.rat((b.lo + b.hi) / 2)
    x0 = []
    for (n_, f), z in zip(forms, zexpr):
        missing = [s for s in f if s not in init]
        if missing:
            raise CertError(f"coordinate {n_} needs initial values for {missing} (fixed start "
                            "values, or reference(start = ...))")
        x0.append(an.to_fraction(sp.expand(z.subs(init))))
    init_box = None
    if boxes:
        bsyms = [m.var(b.name).symbol for b in boxes]
        G = [[an.to_fraction(f.get(bs, 0)) for bs in bsyms] for _, f in forms]
        init_box = E.InitialBox(
            states=[(m.var(b.name).lean, b.lo, b.hi) for b in boxes],
            others=[v.lean for v in states if v.name not in {b.name for b in boxes}],
            G=G, rho=[(b.hi - b.lo) / 2 for b in boxes])
    # outputs: express each in the coordinates
    zs = sp.symbols(f"_z0:{k}")
    outputs = []
    for name in sp_.certify:
        v = m.var(name)
        e = out_exprs[name]
        rsym = sp.symbols(f"_r0:{k}")
        ident_ = sp.expand(e - sum(rr * z for rr, z in zip(rsym, zexpr)))
        syms = sorted(ident_.free_symbols - set(rsym), key=str)
        coeffs = sp.Poly(ident_, *syms).coeffs() if syms else [ident_]
        sol = sp.linsolve(coeffs, rsym)
        if not sol:
            raise CertError(f"output {name} is not a linear function of the coordinates")
        (row,) = sol
        free = {s: 0 for rr in row for s in sp.sympify(rr).free_symbols}
        row = [an.to_fraction(sp.sympify(rr).subs(free)) for rr in row]
        tgt = v.symbol - sum(an.rat(rr) * z for rr, z in zip(row, zexpr))
        mo = an.multipliers(res, tgt, params=thetas) if v.role != "state" else []
        mo = [(e, cf if isinstance(cf, Fraction) else lean_mod.sympy_to_lean(cf, theta_names))
              for e, cf in mo]
        if v.role == "state" and sp.expand(tgt) != 0:
            raise CertError(f"state output {name} must be a combination of coordinates")
        kind = "state" if v.role == "state" else "algebraic"
        term = f"(x t).{v.lean}" if kind == "state" else f"(y t).{v.lean}"
        outputs.append(E.Output(name, term, kind, row, mo))

    def terms(f):
        out = []
        for s, c in f.items():
            var = next(vv for vv in m.variables if vv.symbol == s)
            out.append(E.Term(an.to_fraction(c), "x" if var.role == "state" else "u", var.lean))
        return out

    coords = [E.Coord(n_, terms(f)) for n_, f in forms]
    erefs = [E.Reference(m.var(r.name).lean,
                         m.var(r.derivative).lean if r.derivative else None, r.start)
             for r in sp_.references]
    params_ok = None
    if thetas:
        params_ok = []
        allv = m.param_values()
        for v in m.params:
            if v.binding is None:
                continue
            if v.name in unc:
                params_ok.append(("range", v.lean, unc[v.name].lo, unc[v.name].hi))
            else:
                val = sp.nsimplify(sp.sympify(v.binding).subs(pvals).subs(pvals), rational=True)
                params_ok.append(("eq", v.lean, an.to_fraction(val)))
    return E.LinearProblem(
        params_ok=params_ok, vertices=vertices, weights=weights,
        model_name=m.name, ns=m.ns, module=f"Certs.{m.ns}",
        states=[v.lean for v in base.states], coords=coords,
        dists=[m.var(d).lean for d in sp_.disturbance_names],
        dist_bounds=[d.bound for d in sp_.disturbances], refs=erefs, A=A, B=B,
        n_bound=m.n_bound, n_eqs=len(eqs), n_init=m.n_init, multipliers=mult, x0=x0,
        literals=E.decimal_literals(lean_src), outputs=outputs, init_box=init_box,
        state_hyps=({m.var(n_).lean: h for n_, h in m.state_hyps.items()} if arrays else None),
        eq_handles=m.eq_handles if arrays else None, n_conj=m.n_conj if arrays else 0)




def close_coordinates(forms, sym_der, xs, ref_syms, ws, thetas, names, cap=None):
    """Automatic coordinate closure (DynaCert 2).

    DynaCert 1 used one coordinate per certified output and failed unless their span was
    closed under the dynamics (the user certified `e` and `ev`). Here the guaranteed outputs
    seed the frame and their time derivatives are added until it is: for each coordinate
    `c·s` (s = states and references with a declared derivative), `d/dt (c·s)` is computed
    from the eliminated model equations and the reference chain; its part on `s` is split by
    monomials in the uncertain parameters, and every rational vector outside the span of the
    frame becomes a new coordinate. Disturbances go to `B`; the free top reference input must
    cancel. At most `len(xs)` coordinates are added. The seed forms come first, unchanged, so a
    frame DynaCert 1 accepted is returned as is (same coordinates, same numerics)."""
    frame = list(xs) + [r for r in ref_syms if r in sym_der]
    cap = len(xs) if cap is None else cap
    nm = lambda s: names.get(s, str(s))   # noqa: E731
    wset, tset = set(ws), set(thetas)
    rows = []                              # exact basis rows over `frame` (reduced echelon)

    def vec(f):
        return [sp.Rational(f.get(s, 0)) for s in frame]

    def reduce(v):
        v = list(v)
        for piv, r in rows:
            if v[piv] != 0:
                c = v[piv] / r[piv]
                v = [a - c * b for a, b in zip(v, r)]
        return v

    def add(v):
        v = reduce(v)
        piv = next((i for i, a in enumerate(v) if a != 0), None)
        if piv is None:
            return False
        rows.append((piv, v))
        return True

    out = []
    for n_, f in forms:
        add(vec(f))
        out.append((n_, f, n_, 0))
    seeds = len(out)
    k = 0
    while k < len(out):
        n_, f, root, order = out[k]
        k += 1
        top = [s for s in f if s not in sym_der]
        if top:
            raise CertError(f"reference {', '.join(nm(s) for s in top)} has no declared "
                            "derivative")
        d = sp.expand(sum(c * sym_der[s] for s, c in f.items()))
        coeff = {s: sp.expand(sp.diff(d, s)) for s in frame}
        rest = sp.expand(d - sum(c * s for s, c in coeff.items())
                         - sum(sp.diff(d, w) * w for w in ws))
        extra = (rest.free_symbols | {y for c in coeff.values() for y in c.free_symbols}) \
            - tset - wset
        if extra:
            free = sorted(nm(s) for s in extra if s in set(ref_syms))
            other = sorted(nm(s) for s in extra if s not in set(ref_syms))
            why = []
            if free:
                why.append(f"the free reference input {', '.join(free)} (the top of its "
                           "chain; nothing bounds it, so it must cancel)")
            if other:
                why.append(", ".join(other) + " (neither states, disturbances nor declared "
                           "references)")
            raise CertError(f"{root}'s derivatives depend on " + " and ".join(why))
        if rest.free_symbols:
            raise CertError(f"{root}'s derivatives have a constant (drift) term {rest}; the "
                            "frame must be an equilibrium-centred error")
        # split by monomials in the uncertain parameters: each part must lie in the span
        parts: dict = {}
        for j, s in enumerate(frame):
            for mono, c in (sp.Poly(coeff[s], *thetas).terms() if thetas
                            else [((), coeff[s])]):
                if c != 0:
                    parts.setdefault(mono, [sp.Integer(0)] * len(frame))[j] = sp.Rational(c)
        new = [v for v in parts.values() if add(v)]
        for i, v in enumerate(new):
            if len(out) - seeds >= cap:
                left = sorted({nm(frame[j]) for _, r in rows for j, a in enumerate(r)
                               if a != 0 and frame[j] in set(xs)})
                raise CertError(f"{root}'s derivatives do not close within {cap} added "
                                f"coordinates: they depend on {', '.join(left)} not closed "
                                "by the reference")
            name = f"der({root})" if order == 0 and len(new) == 1 else \
                f"der{order + 1}({root})" + (f"#{i + 1}" if len(new) > 1 else "")
            fv = {s: a for s, a in zip(frame, v) if a != 0}
            out.append((name, fv, root, order + 1))
    return [(n_, f) for n_, f, _, _ in out]


def lti_search(pb, symmetry: bool = True):
    """Numeric search (untrusted) for the LTI certificate of a linear problem, or None.
    `symmetry`: reduce a polytopic search by the family's symmetries (`dynacert.symmetry`)."""
    rows = [o.row for o in pb.outputs]
    box = getattr(pb, "init_box", None)
    kw = {} if box is None else {"init_box": (box.G, box.rho)}
    if pb.vertices is not None:
        return lti.certify_polytopic(pb.vertices, pb.B, pb.dist_bounds, x0=pb.x0, output_rows=rows,
                                     symmetry=symmetry, **kw)
    return lti.certify_channels(pb.A, pb.B, pb.dist_bounds, x0=pb.x0, output_rows=rows, **kw)



def _symmetry_record(red, names) -> dict:
    """What the symmetry reduction did (docs/symmetry.md), for the sidecar."""
    return {"generators": [g.describe(names) for g in red.generators],
            "order": None if red.group is None else len(red.group),
            "unknowns": red.unknowns, "vertices": len(red.maps),
            "representatives": red.reps, "free": [list(f) for f in red.free]}




# --- applicability (DynaCert 1 approaches/lmi.py) ------------------------------------------

def nonlinear_terms(model, spec1) -> list[str]:
    """`der(x)` right-hand sides that are not affine in states and inputs (uncertain
    parameters are left symbolic, so products with them are allowed)."""
    try:  # array variables: one scalar per element (scalarize.py)
        m, spec = scalarize.view(model, spec1)
    except scalarize.ScalarizeError as e:
        raise CertError(str(e)) from e
    thetas = {m_.symbol for m_ in m.params if m_.name in {u.name for u in spec.uncertain}}
    vals = {k: v for k, v in m.param_values().items() if k not in thetas}
    if isinstance(m, scalarize.ScalarModel):
        # array models can be large (a full vehicle stack): report nonlinear equations before
        # eliminating anything, which can take sympy very long on transcendental terms
        bad = nonlinear_equations(m, vals)
        if bad:
            return bad
    res = an.substitute_params(m.equations_flat(), vals)
    ex = an.eliminate(res, [m.der[v.name] for v in m.states], [v.symbol for v in m.algebraics])
    xs = {v.symbol for v in m.states} | {v.symbol for v in m.inputs}
    bad = []
    for v in m.states:
        rhs = ex.der[m.der[v.name]]
        dep = sorted({str(s) for x in xs for s in sp.diff(rhs, x).free_symbols & xs})
        if dep:
            bad.append(f"der({v.name}) is nonlinear in {', '.join(dep)}")
    return bad


def nonlinear_equations(m, vals, limit: int = 8) -> list[str]:
    """Equations that are not affine in the model's variables (states, derivatives,
    algebraics, inputs), with the variables in their nonlinear terms; at most `limit`."""
    vs = ({v.symbol for v in m.states} | set(m.der.values())
          | {v.symbol for v in m.algebraics} | {v.symbol for v in m.inputs})
    dname = {d: f"der({n})" for n, d in m.der.items()}
    bad = []
    for k, eq in enumerate(m.equations):
        r = sp.sympify(eq.lhs - eq.rhs).xreplace({s: sp.sympify(v) for s, v in vals.items()})
        nl = set()
        for term in sp.Add.make_args(sp.expand(r) if sp.count_ops(r) < 2000 else r):
            fs = term.free_symbols & vs
            if not fs:
                continue
            deg = sp.Poly(term, *fs).total_degree() if term.is_polynomial(*fs) else None
            if deg is None or deg > 1:
                nl |= fs
        if nl:
            ds = sorted((dname[s_] for s_ in sp.sympify(eq.lhs).free_symbols if s_ in dname))
            lhs = ds[0] if ds else (eq.lhs.name if isinstance(eq.lhs, sp.Symbol)
                                     else f"equation {k + 1}")
            bad.append(f"{lhs} is nonlinear in "
                       + ", ".join(sorted(str(s_) for s_ in nl)[:6])
                       + (" ..." if len(nl) > 6 else ""))
            if len(bad) >= limit:
                bad.append("...")
                break
    return bad
