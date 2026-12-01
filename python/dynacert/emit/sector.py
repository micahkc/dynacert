"""Cert.lean for `sector` and `compose` (QC blocks with sector constraints and supply terms).

The candidate is DynaCert 1's exact certificate (`search.sector.ExactCert`): members (one per
objective, Lemma 1 of "Where to Tear"), each a sum of blocks over a cut of the states (one block
for `sector`), with block LMIs, sector multipliers, interface supply terms, levels and outer
levels, plus the region boxes and output boxes. It maps onto lean/Dynacert/QC as:

| DynaCert 1 | Lean |
|---|---|
| block `(A, B, q, lo, hi, γ, σ, r, P, α, τ)` | `QC.Block` (`QCData`, `QCCert`, `Ppsd`, `δ`, `src`) |
| member (blocks, α, level, outer) | `QC.Storage` (`σ_ok`, `budget`, `level < outer`) |
| region box on coordinate c | `reg{c}`: a `LinBound` on one block at the member's outer level |
| residual channel `pⱼ` | `E{j} : Expr` over the extended vector `y = (x, linear coordinates, √a - 1)` |
| sector channel `δ·q` | `qcSector_of_range` (δ an `Expr`, its range on the region box) |
| `sin θ - θ` | `qcSector_of_sin` |
| bounded channel | `abs_eval_le` |
| output box | `Storage.guar_of_block` at the member's level |

The link: `init` by `init_point` (fixed start), `normal` per member and block by
`Block.normal_of_vertex` (equation by `simp only` + `ring`, constraints by the atom lemmas, supply
values by `ring`), `dom` by `ODE.dom_of_domOk` on the region box of the states, `guar` from the
output boxes. All numbers are recomputed or re-checked exactly here before rendering.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction

import sympy as sp

from ..claim.problem import Expr, Problem
from ..methods.search import sector as S
from . import qc as Q
from . import render as R
from .expr import from_sympy, lin, range_, dom_ok
from .mapping import ModelMap


def _rq(x) -> sp.Rational:
    x = Fraction(x)
    return sp.Rational(x.numerator, x.denominator)


def _F(x) -> Fraction:
    x = sp.nsimplify(sp.sympify(x), rational=True)
    return Fraction(int(x.p), int(x.q))


@dataclass
class YVar:
    kind: str        # "state" | "coord" | "rho"
    row: list        # over Problem states (state, coord)
    name: str
    bound: tuple | None = None    # (lo, hi) Fractions
    src: tuple | None = None      # (member, block, LinBoundData) proving it


class Builder:
    def __init__(self, cand, P: Problem, model):
        self.cand, self.P, self.model = cand, P, model
        d = cand.data
        self.sp = d["problem"]
        self.cert = d["certificate"]
        self.parts = [[self.sp.states.index(s) for s in part] for part in d["parts"]]
        self.M = ModelMap(P, model)
        n = P.n
        # model state order -> Problem state index
        self.perm = [self.M.state_index[s] for s in self.sp.states]
        self.n = n

    # ---- coordinates -------------------------------------------------------------------------

    def row_P(self, row_model):
        """A row over the model's states as a row over the Problem's states."""
        out = [Fraction(0)] * self.n
        for i, c in enumerate(row_model):
            out[self.perm[i]] += Fraction(c)
        return out

    def build_y(self):
        n, sp_ = self.n, self.sp
        ys = [YVar("state", [Fraction(int(j == i)) for j in range(n)], self.P.state_names[i])
              for i in range(n)]
        self.coord_y = {}       # region coord index -> y index
        for ci, co in enumerate(sp_.coords):
            r = self.row_P(co.row)
            unit = [i for i, c in enumerate(r) if c != 0]
            if len(unit) == 1 and r[unit[0]] == 1:
                self.coord_y[ci] = unit[0]
            else:
                ys.append(YVar("coord", r, co.name))
                self.coord_y[ci] = len(ys) - 1
        self.unit = [a for a in sp_.atoms if a.kind == "unit"]
        if len(self.unit) > 1:
            raise Q.EmitError("more than one unit-quaternion atom")
        bad = [a.kind for a in sp_.atoms if a.kind not in ("unit", "sin")]
        if bad:
            raise Q.EmitError(f"atoms {bad} have no emitter yet")
        self.rho = None
        if self.unit:
            ys.append(YVar("rho", [], "√a - 1"))
            self.rho = len(ys) - 1
        self.ys = ys
        # region bounds: coordinate c <- cert.region_boxes[c] (member, block, row, level, b, L, d)
        for ci, bx in enumerate(self.cert.region_boxes):
            yi = self.coord_y[ci]
            ys[yi].bound = (-bx.bound, bx.bound)
            ys[yi].src = (bx.member, bx.block, bx)
        # sympy map from model symbols to y symbols
        self.ysym = sp.symbols(f"y0:{len(ys)}", real=True)
        sub = {}
        for v in self.model.states:
            sub[v.symbol] = self.ysym[self.M.state_index[v.name]]
        syms = {v.name: v.symbol for v in self.model.variables}
        for ci, co in enumerate(sp_.coords):
            if ys[self.coord_y[ci]].kind == "coord":
                sub[syms[co.name]] = self.ysym[self.coord_y[ci]]
        for name, row in sp_.lin_alg.items():      # other linear algebraics: their rows
            s = syms[name]
            if s not in sub:
                r = self.row_P(row)
                sub[s] = sum((_rq(c) * self.ysym[i] for i, c in enumerate(r)), sp.Integer(0))
        if self.unit:
            a = self.unit[0]
            sub[syms[a.alg]] = self.ysym[self.rho] + 1
        pv = {v.symbol: v2 for v, v2 in ((v, self.M.sub.get(v.symbol)) for v in self.model.params)
              if v2 is not None}
        self.ysub = {**pv, **sub}
        # the √ argument, as the Problem's own tree
        self.sqrt_arg = None
        if self.unit:
            self.sqrt_arg = self._find_sqrt()

    def _find_sqrt(self) -> Expr:
        found = []

        def walk(e):
            if e.op == "sqrt":
                found.append(e.args[0])
            for c in e.args:
                walk(c)
        for f in self.P.f:
            walk(f)
        uniq = list({repr(e): e for e in found}.values())
        if len(uniq) != 1:
            raise Q.EmitError(f"expected one √ argument in the Problem, found {len(uniq)}")
        return uniq[0]

    def y_expr(self, e) -> Expr:
        """A model-symbol expression as an `Expr` over y (expanded polynomial in y)."""
        e = sp.expand(sp.sympify(e).xreplace(self.ysub))
        e = e.replace(lambda a: a.is_Float, lambda a: sp.nsimplify(a, rational=True))
        idx = {s: i for i, s in enumerate(self.ysym)}

        def leaf(s):
            if s in idx:
                return Expr.state(idx[s])
            raise Q.EmitError(f"symbol {s} is not a y variable")
        return from_sympy(e, leaf)

    def y_sympy_x(self, i):
        """y_i as a sympy expression in the Problem's x symbols (checking only)."""
        xs = self.M.xs
        y = self.ys[i]
        if y.kind in ("state", "coord"):
            return sum((_rq(c) * x for c, x in zip(y.row, xs)), sp.Integer(0))
        a = self.sqrt_arg.to_sympy(xs, self.M.ws, self.M.ps)
        return sp.sqrt(a) - 1

    # ---- boxes ---------------------------------------------------------------------------------

    def boxes(self):
        ys = self.ys
        self.by0 = [y.bound for y in ys]
        if self.rho is not None:
            self.by0[self.rho] = None
            ra = range_(self.sqrt_arg, self.by0)
            if ra is None or ra[0] < 0:
                raise Q.EmitError("√ argument not enclosed in [0, ·) on the region")
            la, ha = ra
            A = S.down((la - 1) / (1 + la), 10**8)
            B = S.up((ha - 1) / 2, 10**8) if ha != 1 else Fraction(0)
            self.rho_range = (la, ha, A, B)
            ys[self.rho].bound = (A, B)
        self.bY = [y.bound for y in ys]
        # state box (for dom): states only
        self.bX = [ys[i].bound for i in range(self.n)]

    # ---- channels ------------------------------------------------------------------------------

    def channels(self):
        sp_ = self.sp
        self.E = []         # Expr over y per channel
        self.fact = []      # per channel: ("range", δExpr, lo, hi) | ("sin", yidx/θ...) | ("bounded",)
        syms = {v.name: v.symbol for v in self.model.variables}
        for j, ch in enumerate(sp_.channels):
            Ej = self.y_expr(ch.expr)
            self.E.append(Ej)
            if ch.kind == "bounded":
                self.fact.append(("bounded", range_(Ej, self.bY)))
                continue
            rule = ch.rule[0]
            qexpr = sp_.qexprs[ch.q] * ch.qscale
            if rule == "sinrem":
                a = ch.rule[1]
                th = a.expr.args[0]
                self.fact.append(("sin", self.y_expr(th)))
                continue
            dl = sp.cancel(sp.sympify(ch.expr) / sp.sympify(qexpr))
            num, den = sp.fraction(sp.together(dl))
            if den.free_symbols:
                raise Q.EmitError(f"sector channel {ch.expr}: not δ·q with polynomial δ")
            if isinstance(dl, sp.sin):          # δ = sin θ: |δ| ≤ |θ| on the region
                th = self.y_expr(dl.args[0])
                r = range_(th, self.bY)
                self.fact.append(("singain", th, r))
                continue
            dE = self.y_expr(dl)
            self.fact.append(("range", dE, range_(dE, self.bY)))

    # ---- blocks and members -------------------------------------------------------------------

    def members(self):
        sp_, cert = self.sp, self.cert
        blocks, ifaces = S.build_blocks(sp_, self.parts)
        self.ifaces = ifaces
        self.blocks = blocks
        self.mem = []
        for k, em in enumerate(cert.members):
            bl = []
            for bi, (blk, eb) in enumerate(zip(blocks, em.blocks)):
                nb, m_ = len(blk.idx), len(blk.signals)
                L = [[Fraction(int(self.perm[blk.idx[a]] == j)) for j in range(self.n)]
                     for a in range(nb)]
                qrows = [list(q) for q in eb.q]
                sectors = list(zip(qrows, eb.ch, eb.lo, eb.hi))
                qcs = []
                for qz, pos, lo, hi in sectors:
                    N = nb + m_
                    e = [Fraction(0)] * N
                    e[nb + pos] = Fraction(1)
                    u = [e[a] - lo * qz[a] for a in range(N)]
                    v = [hi * qz[a] - e[a] for a in range(N)]
                    qcs.append([[(u[a] * v[b] + v[a] * u[b]) / 2 for b in range(N)]
                                for a in range(N)])
                src = [e for _, e in blk.supply_in] + [e for _, e in blk.supply_out]
                delta = [eb.deltas.get(pos, Fraction(0)) for pos in range(m_)]
                sd = Q.StorageData(nb, m_, L, [Fraction(0)] * nb, [eb.A], eb.B, qcs,
                                   list(eb.gamma), eb.P, eb.alpha, list(eb.tau), delta,
                                   Fraction(0), Fraction(1), W=[(eb.L, eb.d)],
                                   note=f"member {em.name}, states "
                                        + ", ".join(sp_.states[i] for i in blk.idx),
                                   sigma=list(eb.sigma), rows=[list(r) for r in eb.r], src=src)
                sd.sectors = sectors
                sd.blk = blk
                sd.PW = (eb.PL, eb.Pd)
                for M_, (Lw, dw) in zip(sd.lmis(), sd.W):
                    if not Q.dom_check(M_, Lw, dw):
                        raise Q.EmitError(f"member {k} block {bi}: LMI witness fails")
                bl.append(sd)
            budget = sum((s.budget() for s in bl), Fraction(0))
            if not budget <= em.alpha * em.level or not em.level < em.outer:
                raise Q.EmitError(f"member {k}: budget/level check fails")
            self.mem.append((em, bl))
        # σ_ok per interface
        for e in range(len(ifaces)):
            for k, (em, bl) in enumerate(self.mem):
                tot = sum((sg for s in bl for sg, src in zip(s.sigma, s.src) if src == e),
                          Fraction(0))
                if tot > 0:
                    raise Q.EmitError(f"member {k}: supply on interface {e} does not cancel")

    def check_facts(self):
        """The atom side conditions, in Python first (Lean re-decides each)."""
        for k, (em, bl) in enumerate(self.mem):
            for b, sd in enumerate(bl):
                for (qz, pos, lo, hi) in sd.sectors:
                    j = sd.blk.signals[pos][1]
                    f = self.fact[j]
                    if f[0] == "range":
                        r = f[2]
                        if r is None or not (lo <= r[0] and r[1] <= hi):
                            raise Q.EmitError(f"sector channel {j}: δ range {r} not in "
                                              f"[{lo}, {hi}]")
                    elif f[0] == "singain":
                        a = max(-f[2][0], f[2][1])
                        if not (lo <= -a and a <= hi):
                            raise Q.EmitError(f"sin-gain channel {j}: sector fails")
                    elif f[0] == "sin":
                        r = range_(f[1], self.bY)
                        a = max(-r[0], r[1])
                        if not (lo <= -(a ** 2 / 6) and 0 <= hi):
                            raise Q.EmitError(f"sin channel {j}: sector fails")
                for pos, (kind, j) in enumerate(sd.blk.signals):
                    if sd.gamma[pos] == 0:
                        continue
                    if kind == "chan":
                        r = range_(self.E[j], self.bY)
                        dd = sd.delta[pos]
                        if r is None or not (-dd <= r[0] and r[1] <= dd):
                            raise Q.EmitError(f"bounded channel {j}: range {r} exceeds {dd}")
                    elif kind == "dist":
                        widx = self.M.input_index[self.sp.dists[j]]
                        pk = dict((jj, Fraction(bb)) for jj, bb in reversed(self.P.peak))
                        if pk.get(widx) is None or pk[widx] > sd.delta[pos]:
                            raise Q.EmitError(f"disturbance {j}: peak bound exceeds δ")
        for i in range(self.n):
            pass
        if not all(dom_ok(f, self.bX, [(lo, hi) for lo, hi in self.P.params])
                   for f in self.P.f):
            raise Q.EmitError("domain check fails on the region box")

    def outputs(self):
        """Per guarantee: (member, block, LinBoundData at the member level, v, d, certified)."""
        out = []
        sp_ = self.sp
        names = [o[0] for o in sp_.outputs]
        for g in self.P.guar:
            lv = lin(g.e, self.n)
            if lv is None:
                raise Q.EmitError(f"guarantee {g.id}: not affine in the states")
            v, d = lv
            best = None
            for k, (em, bl) in enumerate(self.mem):
                for b, sd in enumerate(bl):
                    qv = Q.solve_q(sd.L, v)
                    if qv is None:
                        continue
                    if any(Fraction(sum(sd.L[a][i] * qv[a] for a in range(sd.N))) != v[i]
                           for i in range(self.n)):
                        continue
                    try:
                        B = Q.lin_bound(sd.P, em.level, qv, den=10**6)
                    except Q.EmitError:
                        continue
                    val = Q.lin_ok(g.kind, B.b, d)
                    if best is None or (val < best[5] if g.kind != "lower" else val > best[5]):
                        best = (k, b, B, v, d, val)
            if best is None:
                raise Q.EmitError(f"guarantee {g.id}: no block bounds it")
            out.append(best)
        self.outs = out

    def run(self):
        self.build_y()
        self.boxes()
        self.channels()
        self.members()
        self.check_facts()
        self.outputs()
        return self


# ------------------------------------------------------------------------------------------
# Lean rendering
# ------------------------------------------------------------------------------------------

def _iv(b) -> str:
    return "none" if b is None else f"some ({R.qQ(b[0])}, {R.qQ(b[1])})"


def _lin_real(row, x="x") -> str:
    terms = [f"{R.qR(c)} * {x} {i}" for i, c in enumerate(row) if c != 0]
    return "(" + (" + ".join(terms) if terms else "0") + ")"


class CertText(str):
    """Cert.lean text; `modules` maps further module names (files `OUT/<name>.lean`, imported
    by Cert.lean) to their text, in build order."""
    def __new__(cls, text, modules=None):
        o = super().__new__(cls, text)
        o.modules = dict(modules or {})
        return o


def emit(cand, P: Problem, model=None, spec_module: str = "Spec", ns: str = "Cert",
         problem: str = "problem", split: bool | None = None) -> tuple[str, dict]:
    """`split`: one module per member (default: when there is more than one member)."""
    if model is None:
        raise Q.EmitError("sector/compose emit needs the search model (algebraics)")
    bd = Builder(cand, P, model).run()
    if split is None:
        split = len(bd.mem) > 1
    n, m, k = P.n, P.m, P.k
    K = len(bd.ys)
    common, final = [], []
    mem_o = [[] for _ in bd.mem]
    o = common
    o += R.fixed_param_lemma(P, problem)
    obt, hps = R.obtain_params(P)
    EV = R.EVAL_SIMP + R.LIN_SIMP

    # generic: InBox from per-index facts
    o += ["theorem inBox_of_fin {K : ℕ} {bx : List Iv} {v : Fin K → ℝ} (hlen : bx.length ≤ K)",
          "    (h : ∀ i : Fin K, (bx.getD i none).Mem (v i)) : InBox bx v := by",
          "  intro i",
          "  by_cases hi : i < K",
          "  · have := h ⟨i, hi⟩",
          "    simp only [Dynacert.Sem.get, hi, dite_true]",
          "    exact this",
          "  · rw [List.getD_eq_default _ _ (by omega)]",
          "    trivial", ""]

    # blocks and members
    for kk, (em, bl) in enumerate(bd.mem):
        o = mem_o[kk]
        for b, sd in enumerate(bl):
            o += _block_lean(sd, f"{kk}_{b}", n)
        o.append(f"def M{kk} : Dynacert.QC.Storage {n} where")
        o.append(f"  nb := {len(bl)}")
        o.append("  B := ![" + ", ".join(f"B{kk}_{b}" for b in range(len(bl))) + "]")
        o.append(f"  α := {R.qQ(em.alpha)}")
        o.append("  hα := by decide +kernel")
        o.append("  α_pos := by decide +kernel")
        o.append(f"  Q := {len(bd.ifaces)}")
        o.append("  src_lt := by decide +kernel")
        o.append("  σ_ok := by decide +kernel")
        o.append(f"  level := {R.qQ(em.level)}")
        o.append(f"  outer := {R.qQ(em.outer)}")
        o.append("  level_lt := by decide +kernel")
        o.append("  budget := by decide +kernel")
        o.append("")
    s = len(bd.mem)
    o = final
    o.append(f"def S : Fin {s} → Dynacert.QC.Storage {n} := ![" +
             ", ".join(f"M{i}" for i in range(s)) + "]")
    o.append("")

    # the extended vector y
    o = common
    ent = []
    for i, y in enumerate(bd.ys):
        if y.kind == "state":
            ent.append(f"x {i}")
        elif y.kind == "coord":
            ent.append(_lin_real(y.row))
        else:
            ent.append(f"Real.sqrt (Expr.eval p x (0 : Fin {m} → ℝ) {bd.sqrt_arg.to_lean()}) - 1")
    o.append(f"/-- `y = (x, {', '.join(y.name for y in bd.ys[n:])})`. -/")
    o.append(f"noncomputable def yv (p : Fin {k} → ℝ) (x : Fin {n} → ℝ) : Fin {K} → ℝ :=")
    o.append("  ![" + ", ".join(ent) + "]")
    o.append("")
    if bd.rho is not None:
        o.append(f"def asq : Expr := {bd.sqrt_arg.to_lean()}")
        o.append("")
    o.append(f"def by0 : List Iv := [{', '.join(_iv(b) for b in bd.by0)}]")
    o.append(f"def bY : List Iv := [{', '.join(_iv(b) for b in bd.bY)}]")
    o.append(f"def bX : List Iv := [{', '.join(_iv(b) for b in bd.bX)}]")
    o.append("")

    # region facts
    o = final
    for i, y in enumerate(bd.ys):
        if y.src is None:
            continue
        kk, b, bx = y.src
        sd = bd.mem[kk][1][b]
        v = y.row
        qv = list(bx.row)
        Bd = Q.LinBoundData(qv, bx.bound, bx.L, bx.d)
        o += Q.lin_bound_lean(f"rb{i}", f"B{kk}_{b}.sto", n, bd.mem[kk][0].outer, v, Bd)
        entry = f"x {i}" if y.kind == "state" else _lin_real(y.row)
        o.append(f"theorem reg{i} (x : Fin {n} → ℝ) (h : Region S x) :")
        o.append(f"    (({R.qQ(-bx.bound)} : ℚ) : ℝ) ≤ {entry} ∧ {entry} ≤ (({R.qQ(bx.bound)} : ℚ) : ℝ) := by")
        o.append(f"  have hb := (S {kk}).block_le ⟨{b}, by decide +kernel⟩ x")
        o.append(f"  have hv : B{kk}_{b}.sto.V x ≤ (({R.qQ(bd.mem[kk][0].outer)} : ℚ) : ℝ) := hb.trans (h {kk})")
        o.append(f"  have h1 := (rb{i}).abs_sub_le (x := x) hv")
        o.append(f"  have hz : (rb{i}).q ⬝ᵥ B{kk}_{b}.sto.z = 0 := by decide +kernel")
        o.append("  rw [hz, Rat.cast_zero, sub_zero] at h1")
        o.append(f"  have e : {entry} = ∑ i, ((({R.vec(v)} : Fin {n} → ℚ) i : ℚ) : ℝ) * x i := by")
        o.append(f"    simp only {R.simp_list(['rb' + str(i), 'QC.Block.sto', f'B{kk}_{b}', 'Rat.cast_add', 'Rat.cast_mul', 'Rat.cast_sub', 'Rat.cast_sum', 'mul_zero', 'add_zero', 'Fin.sum_univ_two', 'Fin.sum_univ_three', 'Fin.sum_univ_four'] + EV)}")
        o.append("    ring")
        o.append("  rw [← e] at h1")
        o.append("  obtain ⟨l, u⟩ := abs_le.mp h1")
        o.append(f"  exact ⟨by rw [show (({R.qQ(-bx.bound)} : ℚ) : ℝ) = -(({R.qQ(bx.bound)} : ℚ) : ℝ) by push_cast; ring]; exact l, u⟩")
        o.append("")

    def mem_fact(i, h):
        y = bd.ys[i]
        lo, hi = y.bound
        return f"reg{i} x {h}"

    # InBox by0 (yv p x), bY, bX
    def inbox_lines(name, lst, vec_term, entries_fact):
        out = [f"theorem {name} (p : Fin {k} → ℝ) (x : Fin {n} → ℝ) (h : Region S x) :",
               f"    InBox {lst} ({vec_term}) := by",
               "  refine inBox_of_fin (by decide +kernel) fun i => ?_",
               "  fin_cases i"]
        for i, fct in entries_fact:
            out.append(f"  · {fct}")
        return out + [""]

    def facts_y(include_rho):
        out = []
        for i, y in enumerate(bd.ys):
            if y.kind == "rho":
                out.append((i, "exact rho_mem p x h" if include_rho else "trivial"))
            elif y.src is None:
                out.append((i, "trivial"))
            else:
                out.append((i, "exact " + mem_fact(i, "h")))
        return out

    o += inbox_lines("inBox0", "by0", "yv p x", facts_y(False))
    if bd.rho is not None:
        la, ha, A, B = bd.rho_range
        o.append(f"theorem asq_eval (p : Fin {k} → ℝ) (x : Fin {n} → ℝ) (w : Fin {m} → ℝ) :")
        o.append(f"    asq.eval p (yv p x) w = Expr.eval p x (0 : Fin {m} → ℝ) asq := by")
        o.append(f"  simp only {R.simp_list(['asq', 'yv'] + EV)}")
        o.append("")
        o.append(f"theorem rho_mem (p : Fin {k} → ℝ) (x : Fin {n} → ℝ) (h : Region S x) :")
        o.append(f"    (({R.qQ(A)} : ℚ) : ℝ) ≤ Real.sqrt (Expr.eval p x (0 : Fin {m} → ℝ) asq) - 1 ∧")
        o.append(f"      Real.sqrt (Expr.eval p x (0 : Fin {m} → ℝ) asq) - 1 ≤ (({R.qQ(B)} : ℚ) : ℝ) := by")
        o.append(f"  have := sqrt_sub_one_range (inBox0 p x h) (inBox_nil (0 : Fin {m} → ℝ)) "
                 f"(inBox_nil p) (a := asq) (lo := {R.qQ(la)}) (hi := {R.qQ(ha)}) "
                 f"(A := {R.qQ(A)}) (B := {R.qQ(B)})")
        o.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        o.append("  rw [asq_eval] at this")
        o.append("  exact this")
        o.append("")
    o += inbox_lines("inBoxY", "bY", "yv p x", facts_y(True))
    o += [f"theorem inBoxX (x : Fin {n} → ℝ) (h : Region S x) : InBox bX x := by",
          "  refine inBox_of_fin (by decide +kernel) fun i => ?_",
          "  fin_cases i"]
    for i in range(n):
        y = bd.ys[i]
        o.append("  · trivial" if y.src is None else "  · exact " + mem_fact(i, "h"))
    o.append("")

    # channels
    o = common
    for j, Ej in enumerate(bd.E):
        o.append(f"def E{j} : Expr := {Ej.to_lean()}")
    for j, f in enumerate(bd.fact):
        if f[0] == "range":
            o.append(f"def G{j} : Expr := {f[1].to_lean()}")
        elif f[0] in ("sin", "singain"):
            o.append(f"def TH{j} : Expr := {f[1].to_lean()}")
    o.append("")

    # interface signal values
    Qn = len(bd.ifaces)
    iv = [_lin_real(bd.row_P(I.row)) for I in bd.ifaces]
    o.append(f"noncomputable def yf (x : Fin {n} → ℝ) : ℕ → ℝ := fun e => "
             f"Dynacert.Sem.get (![{', '.join(iv)}] : Fin {Qn} → ℝ) e")
    o.append("")

    # per block normal forms
    for kk, (em, bl) in enumerate(bd.mem):
        o = mem_o[kk]
        for b, sd in enumerate(bl):
            o += _block_normal(bd, sd, kk, b, problem, obt, hps, EV)

    # outputs
    o = final
    bvals = []
    for j, (kk, b, Bd, v, d, val) in enumerate(bd.outs):
        o += Q.lin_bound_lean(f"out{j}", f"B{kk}_{b}.sto", n, bd.mem[kk][0].level, v, Bd)
        bvals.append(val)
    o.append(f"def b : Fin {P.g} → ℚ := {R.vec(bvals)}")
    o.append("")

    # link
    a0 = [Fraction(bb[0]) for bb in P.init] if all(bb is not None and bb[0] == bb[1]
                                                    for bb in P.init) else None
    if a0 is None:
        raise Q.EmitError("only fixed initial states are supported yet")
    o.append(f"theorem link : Link {problem} S b where")
    o.append(f"  init := init_point S {R.vec(a0)} (fun i => by fin_cases i <;> rfl) "
             "(by decide +kernel)")
    o.append("  normal := by")
    o.append("    intro p x wv hp hin hreg i")
    o.append("    have hY := inBoxY p x hreg")
    o.append("    fin_cases i")
    for kk, (em, bl) in enumerate(bd.mem):
        o.append(f"    · refine ⟨yf x, fun bb => ?_⟩")
        o.append("      fin_cases bb")
        for b in range(len(bl)):
            o.append(f"      · exact QC.Block.normal_of_vertex (nf{kk}_{b} p hp x wv hin hY)")
    o.append("  dom := by")
    o.append("    intro p x wv hp hinner")
    o.append("    exact ODE.dom_of_domOk (bx := bX) (by decide +kernel) "
             "(inBoxX x hinner.region) (Problem.inBox_paramBox hp) wv")
    o.append("  guar := by")
    o.append("    intro p x wv _ hinner j")
    o.append("    fin_cases j")
    for j, (kk, b, Bd, v, d, val) in enumerate(bd.outs):
        o.append(f"    · exact (S {kk}).guar_of_block (b := ⟨{b}, by decide +kernel⟩) out{j} (e := ({problem}.guar {j}).e) "
                 f"(d := {R.qQ(d)}) (by decide +kernel) (by decide +kernel) p wv (hinner {kk})")
    o.append("")
    o.append(f"theorem main : {problem}.Claim := claim_of_link (by decide +kernel) link")
    o.append("")
    bounds = {g.id: val for g, (_, _, _, _, _, val) in zip(P.guar, bd.outs)}
    libs = [spec_module, "Dynacert.QC.Methods", "Dynacert.QC.Atoms", "Dynacert.QC.Init"]
    title = f"{cand.method} certificate"

    def file(imports, body, sub, tail=()):
        h = R.header(f"{title}{sub}", cand.method, imports)
        return "\n".join(h + [f"namespace {ns}", "", R.OPEN, ""] + body + [f"end {ns}", ""]
                         + list(tail)) + "\n"
    tail = [f"theorem certified : {problem}.Claim := {ns}.main"]
    if not split:
        return CertText(file(libs, common + [x for mo in mem_o for x in mo] + final, "",
                             tail)), bounds
    mods = {f"{ns}Common": file(libs, common, ": shared definitions")}
    for kk, mo in enumerate(mem_o):
        mods[f"{ns}M{kk}"] = file([f"{ns}Common"], mo, f": member {kk}")
    main = file(list(mods)[1:], final, "", tail)
    return CertText(main, mods), bounds


def _block_lean(sd, tag: str, n: int) -> list[str]:
    """Like `StorageData.lean` with sector constraints rendered as `qcSector`."""
    out = sd.lean(tag, n, qc_terms=[
        f"qcSector (Sum.elim {R.vec(q[:sd.N])} {R.vec(q[sd.N:])}) {pos} {R.qQ(lo)} {R.qQ(hi)}"
        for q, pos, lo, hi in sd.sectors], pw=sd.PW)
    return out


def _block_normal(bd, sd, kk, b, problem, obt, hps, EV) -> list[str]:
    P = bd.P
    n, k, m = P.n, P.k, P.m
    tag = f"{kk}_{b}"
    # ω entries
    om = []
    for kind, j in sd.blk.signals:
        if kind == "chan":
            om.append(f"E{j}.eval p (yv p x) wv")
        elif kind == "dist":
            om.append(f"Dynacert.Sem.get wv {bd.M.input_index[bd.sp.dists[j]]}")
        else:
            om.append(_lin_real(bd.row_P(bd.ifaces[j].row)))
    omega = "![" + ", ".join(om) + "]"
    o = Q.vertex_eq_lean(f"veq{tag}", P, sd.L, sd.A[0], sd.B, sd.z0, omega, problem,
                         extra_simp=["yv"] + [f"E{j}" for kind, j in sd.blk.signals
                                              if kind == "chan"],
                         sig=f"(p : Fin {k} → ℝ) (hp : {problem}.ParamsOk p) (x : Fin {n} → ℝ) "
                             f"(wv : Fin {m} → ℝ)")
    N, r_ = sd.N, sd.r
    for l, (row, e) in enumerate(zip(sd.rows, sd.src)):
        val = _lin_real(bd.row_P(bd.ifaces[e].row))
        o.append(f"theorem sup{tag}_{l} (p : Fin {k} → ℝ) (x : Fin {n} → ℝ) (wv : Fin {m} → ℝ) :")
        o.append(f"    rv (Sum.elim ({R.vec(row[:N])} : Fin {N} → ℚ) ({R.vec(row[N:])} : Fin {r_} → ℚ)) ⬝ᵥ")
        o.append(f"      Sum.elim (toReal ({R.mat(sd.L, N, n)} : Matrix (Fin {N}) (Fin {n}) ℚ) *ᵥ x - "
                 f"rvec ({R.vec(sd.z0)} : Fin {N} → ℚ)) ({omega} : Fin {r_} → ℝ) = {val} := by")
        o.append(f"  simp only {R.simp_list(['rv', 'yv', 'Fintype.sum_sum_type', 'Sum.elim_inl', 'Sum.elim_inr', 'Rat.cast_mul', 'Rat.cast_add', 'Rat.cast_sub'] + [f'E{j}' for kind, j in sd.blk.signals if kind == 'chan'] + EV)}")
        o.append("  ring")
        o.append("")
    zsimp = ["rv", "QC.Block.z_eq", f"B{tag}", f"D{tag}", "yv", "Fintype.sum_sum_type", "Sum.elim_inl",
             "Sum.elim_inr", "Rat.cast_mul", "Rat.cast_add", "Rat.cast_sub"] + EV
    o.append(f"theorem nf{tag} (p : Fin {k} → ℝ) (hp : {problem}.ParamsOk p) (x : Fin {n} → ℝ)")
    o.append(f"    (wv : Fin {m} → ℝ) (hin : InputsAt {problem} wv) (hY : InBox bY (yv p x)) :")
    o.append(f"    B{tag}.Vertex ({problem}.model.rhs p x wv) x (yf x) ⟨0, by decide +kernel⟩ {omega} := by")
    o.append("  refine ⟨?_, ?_, ?_, ?_⟩")
    o.append(f"  · rw [QC.Block.z_eq]")
    o.append(f"    exact veq{tag} p hp x wv")
    # constraints
    if sd.sectors:
        o.append("  · intro j")
        o.append("    fin_cases j")
        for (qz, pos, lo, hi) in sd.sectors:
            j = sd.blk.signals[pos][1]
            f = bd.fact[j]
            if f[0] == "range":
                r = f[2]
                o.append(f"    · refine qcSector_of_range hY (inBox_nil wv) (inBox_nil p) (e := G{j})")
                o.append(f"        (a := {R.qQ(r[0])}) (b := {R.qQ(r[1])}) (by decide +kernel) "
                         "(by decide +kernel) (by decide +kernel) ?_")
                o.append(f"      simp only {R.simp_list(zsimp + [f'G{j}', f'E{j}'])}")
                o.append("      ring")
            elif f[0] == "singain":
                r = f[2]
                a = max(-r[0], r[1])
                o.append(f"    · have hs := abs_le.mp (abs_sin_le' (a := {R.qQ(a)}) "
                         f"(abs_le_of_range hY (inBox_nil wv) (inBox_nil p) (θ := TH{j}) "
                         f"(lo := {R.qQ(r[0])}) (hi := {R.qQ(r[1])}) (by decide +kernel) "
                         "(by decide +kernel) (by decide +kernel)))")
                o.append(f"      refine qcSector_of_gain (δ := Real.sin (TH{j}.eval p (yv p x) wv)) ?_ "
                         f"((show (({R.qQ(lo)} : ℚ) : ℝ) ≤ -(({R.qQ(a)} : ℚ) : ℝ) by norm_num).trans hs.1) "
                         f"(hs.2.trans (show (({R.qQ(a)} : ℚ) : ℝ) ≤ (({R.qQ(hi)} : ℚ) : ℝ) by norm_num))")
                o.append(f"      simp only {R.simp_list(zsimp + [f'TH{j}', f'E{j}'])}")
                o.append("      ring")
            else:
                r = range_(f[1], bd.bY)
                a = max(-r[0], r[1])
                o.append(f"    · refine qcSector_of_sin (a := {R.qQ(a)}) "
                         f"(abs_le_of_range hY (inBox_nil wv) (inBox_nil p) (θ := TH{j}) "
                         f"(lo := {R.qQ(r[0])}) (hi := {R.qQ(r[1])}) (by decide +kernel) "
                         "(by decide +kernel) (by decide +kernel))")
                o.append("        (by decide +kernel) (by decide +kernel) ?_ ?_")
                o.append(f"      · simp only {R.simp_list(zsimp + [f'TH{j}'])}")
                o.append("        ring")
                o.append(f"      · simp only {R.simp_list(zsimp + [f'TH{j}', f'E{j}'])}")
                o.append("        ring")
    else:
        o.append("  · intro j; exact j.elim0")
    # peak bounds
    o.append("  · intro j hγ")
    o.append("    fin_cases j")
    for pos, (kind, j) in enumerate(sd.blk.signals):
        if sd.gamma[pos] == 0:
            o.append("    · exact (hγ rfl).elim")
        elif kind == "chan":
            r = range_(bd.E[j], bd.bY)
            o.append(f"    · exact abs_eval_le hY (inBox_nil wv) (inBox_nil p) (e := E{j}) "
                     f"(lo := {R.qQ(r[0])}) (hi := {R.qQ(r[1])}) (by decide +kernel) "
                     "(by decide +kernel) (by decide +kernel)")
        elif kind == "dist":
            widx = bd.M.input_index[bd.sp.dists[j]]
            bnd = next(Fraction(bb) for jj, bb in P.peak if jj == widx)
            o.append(f"    · exact (peak_le hin (j := {widx}) (b := {R.qQ(bnd)}) (by decide +kernel)).trans "
                     f"(Rat.cast_le.mpr (by decide +kernel))")
        else:
            o.append("    · exact (hγ rfl).elim")
    # supply values
    if sd.sigma:
        o.append("  · intro l")
        o.append("    rw [QC.Block.z_eq]")
        o.append("    fin_cases l")
        for l in range(len(sd.sigma)):
            o.append(f"    · exact sup{tag}_{l} p x wv")
    else:
        o.append("  · intro l; exact l.elim0")
    o.append("")
    return o
