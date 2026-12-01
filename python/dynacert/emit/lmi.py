"""Cert.lean for the `lmi` method (single LTI model, peak-bounded disturbances).

One QC storage: coordinates `z = C x` (the candidate's frame, states only), no residuals, the
disturbance inputs as `ω`, one vertex, no quadratic constraints. Data from the candidate
(`P`, `α`, `γ`, `level`); `A`, `B` are recomputed exactly from the Problem (`normal.link`), all
witnesses are recomputed here, and the output bounds are read at the outer level.

The link proofs:

* `normal`: `normal_of_vertex` at vertex 0 with `ω = (w_j)_j`; the equation by evaluating the
  `Expr` trees (`simp only` with `Expr.eval`) and `ring`; the peak bounds from `InputsAt`.
* `dom`: `ODE.dom_of_domOk` on the unbounded state box (division by fixed parameters only).
* `guar`: `LinBound.holds` for each guarantee affine in the states.
* `init`: the fixed initial state, `V(x₀) ≤ level` by `decide`.
"""

from __future__ import annotations

from fractions import Fraction

from ..claim.problem import Problem
from ..methods.contract import Candidate
from . import qc as Q
from . import render as R
from .expr import lin
from .normal import Signal, link


def _coords(cand: Candidate, P: Problem, model=None):
    """Coordinate rows over the Problem's states and the disturbance input indices."""
    pb = cand.data["problem"]
    from ..lean import ident
    if model is not None:
        from .mapping import ModelMap
        M = ModelMap(P, model)
        fld = {v.lean: M.state_index[v.name] for v in model.states}
        win = {ident(v.name): M.input_index[v.name] for v in model.inputs
               if v.name in M.input_index}
        win.update({v.name: M.input_index[v.name] for v in model.inputs
                    if v.name in M.input_index})
    else:
        fld = {ident(s): i for i, s in enumerate(P.state_names)}
        win = {ident(s): j for j, s in enumerate(P.input_names)}
        win.update({s: j for j, s in enumerate(P.input_names)})
    C = []
    for co in pb.coords:
        row = [Fraction(0)] * P.n
        for t in co.terms:
            if t.kind != "x":
                raise Q.EmitError("lmi emit: reference coordinates are not supported yet")
            row[fld[t.fld]] += Fraction(t.coeff)
        C.append(row)
    sig = [win[d] if d in win else win[ident(d)] for d in pb.dists]
    return C, sig


def build(cand: Candidate, P: Problem, model=None):
    """`(StorageData, link, per-guarantee (v, d, q, LinBoundData, bound))`."""
    if cand.data.get("vertices"):
        raise Q.EmitError("lmi emit: polytopic candidates are not supported yet")
    if any(b is None or Fraction(b[0]) != Fraction(b[1]) for b in P.init):
        raise Q.EmitError("lmi emit: only fixed initial states are supported yet")
    C, sig = _coords(cand, P, model)
    peak = {j: Fraction(b) for j, b in P.peak}
    L = link(P, C, [Signal("input", index=j) for j in sig], A=cand.data["A"], B=cand.data["B"])
    Pm = [[Fraction(x) for x in r] for r in cand.data["P"]]
    alpha = Fraction(cand.data["alpha"])
    gam = [Fraction(g) for g in cand.data["gammas"]]
    delta = [peak[j] for j in sig]
    x0 = [Fraction(b[0]) for b in P.init]
    sd = Q.StorageData(L.nz, len(sig), C, [Fraction(0)] * L.nz, [L.A], L.B, [], gam, Pm, alpha,
                       [], delta, Fraction(0), Fraction(0),
                       note="`zᵀ P z`, `ż = A z + B w` (LTI, per-channel rates)")
    need = max(sd.budget() / alpha, sd.V(x0))
    level = max(Fraction(cand.data["level"]), need)
    sd.level = level
    sd.outer = level + level / 10**6 if level > 0 else Fraction(1, 10**9)
    sd.check()
    outs = []
    for g in P.guar:
        lv = lin(g.e, P.n)
        if lv is None:
            raise Q.EmitError(f"guarantee {g.id}: not affine in the states")
        v, d = lv
        qv = Q.solve_q(C, v)
        if qv is None:
            raise Q.EmitError(f"guarantee {g.id}: not in the span of the coordinates")
        B = Q.lin_bound(Pm, sd.level, qv)
        o = sum((a * b for a, b in zip(qv, sd.z0)), Fraction(0)) + d
        outs.append((v, d, qv, B, Q.lin_ok(g.kind, B.b, o)))
    return sd, L, outs


def emit(cand: Candidate, P: Problem, model=None, spec_module: str = "Spec", ns: str = "Cert",
         problem: str = "problem") -> tuple[str, dict]:
    """Cert.lean text and the certified bounds per guarantee id."""
    sd, L, outs = build(cand, P, model)
    n = P.n
    o = R.header("lmi certificate", "lmi", [spec_module, "Dynacert.QC.Methods"])
    o += [f"namespace {ns}", "", R.OPEN, ""]
    o += R.fixed_param_lemma(P, problem)
    o += sd.lean(0, n)
    o += [f"def level : ℚ := {R.q(sd.level)}", f"def outer : ℚ := {R.q(sd.outer)}", ""]
    bvals = []
    for j, (v, d, qv, B, val) in enumerate(outs):
        o += Q.lin_bound_lean(f"out{j}", "B0.sto", n, sd.level, v, B)
        bvals.append(val)
    o.append("/-- Certified bounds, per guarantee. -/")
    o.append(f"def b : Fin {P.g} → ℚ := {R.vec(bvals)}")
    o.append("")
    obt, hps = R.obtain_params(P)
    om = "![" + ", ".join(f"wv {j}" for j in [s_.index for s_ in L.signals]) + "]"
    o += Q.vertex_eq_lean("vertex_eq", P, sd.L, sd.A[0], sd.B, sd.z0, om, problem)
    o += Q.init_fixed_lean(P, "B0", "level")
    o += [f"theorem link : LmiLink {problem} B0 level outer b where",
          "  no_qc := rfl",
          "  init := fun _ x₀ _ hx => init_le x₀ hx",
          "  normal := by",
          "    intro p x wv hp hin _",
          f"    refine ⟨(0 : Fin 1), {om}, vertex_eq p hp x wv, ?_⟩"]
    o += Q.peak_lines(P, [s_.index for s_ in L.signals], indent="    ")
    o += Q.dom_lean(P, None, indent="  ")
    o += Q.guar_lean(P, [(f"out{j}", outs[j][1]) for j in range(len(outs))], "hS",
                     indent="  ", reg="hS")
    o.append("")
    o.append(f"theorem main : {problem}.Claim :=")
    o.append(f"  {problem}.claim_of_claimWith (by decide +kernel)")
    o.append("    (lmi_sound rfl (by decide +kernel) (by decide +kernel) link)")
    o.append("")
    o.append(f"end {ns}")
    o.append("")
    o.append(f"theorem certified : {problem}.Claim := {ns}.main")
    bounds = {g.id: val for g, (_, _, _, _, val) in zip(P.guar, outs)}
    return "\n".join(o) + "\n", bounds
