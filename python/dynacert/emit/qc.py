"""QCCert assembly shared by every QC method (lean/Dynacert/QC/Sound.lean).

A `StorageData` is the exact rational data of one `Dynacert.QC.Storage n`; `check` re-verifies,
in Python, every fact Lean will `decide` (so a failure shows here, not after a long kernel run),
and `lean` renders its definitions:

    def D{i} : QCData N r v c 0      -- vertices A, input matrix B, constraints, γ, P, α, τ
    def C{i} : QCCert D{i}           -- hα, hτ, hγ, P_symm, one DomWitness per vertex LMI
    def S{i} : Dynacert.QC.Storage n -- L, z0, δ, level < outer, budget
    def T{i} : Dynacert.Sem.Storage n -- the same quadratic storage, for `LinBound`/`BoxCert`

`T{i}.V` is definitionally `S{i}.V` (both `quad (toReal P) (toReal L *ᵥ x - z0)`).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction

from .. import exact as ex
from ..methods.search import sector as Ssearch
from . import render as R


class EmitError(Exception):
    pass


def lmi_matrix(A, B, P, alpha, S):
    """Mirror of `supplyLmi A B P α S` = `channelLmi A B P α 0 + S`, i.e.
    `-[[AᵀP + PA + αP, PB], [BᵀP, 0]] + S`."""
    N, r = len(A), len(B[0]) if B else 0
    At = ex.transpose(A)
    TL = ex.add(ex.add(ex.matmul(At, P), ex.matmul(P, A)), ex.scale(alpha, P))
    PB = ex.matmul(P, B) if r else [[] for _ in range(N)]
    M = [[Fraction(0)] * (N + r) for _ in range(N + r)]
    for i in range(N):
        for j in range(N):
            M[i][j] = -TL[i][j]
        for j in range(r):
            M[i][N + j] = -PB[i][j]
            M[N + j][i] = -PB[i][j]
    for i in range(N + r):
        for j in range(N + r):
            M[i][j] += S[i][j]
    return M


def witness(M):
    """`(L, d)` for `DomWitness M`: a rounded dominance witness when `M` is safely positive
    definite, else the exact LDLᵀ (residual 0)."""
    W = Ssearch.dom_witness(M)
    if W is not None:
        return W
    W = ex.psd_witness(M)
    if W is None:
        raise EmitError("matrix is not positive semidefinite")
    return W


def dom_check(M, L, d) -> bool:
    k = len(M)
    if any(x < 0 for x in d):
        return False
    Rm = [[M[i][j] - sum(L[p][i] * d[p] * L[p][j] for p in range(k)) for j in range(k)]
          for i in range(k)]
    return Ssearch.dom_ok(Rm)


@dataclass
class StorageData:
    N: int
    r: int
    L: list                    # N × n
    z0: list                   # N
    A: list                    # vertices, each N × N
    B: list                    # N × r
    qc: list                   # constraint matrices, each (N+r) × (N+r)
    gamma: list                # r
    P: list
    alpha: Fraction
    tau: list                  # len(qc)
    delta: list                # r
    level: Fraction
    outer: Fraction
    W: list = field(default_factory=list)      # (L, d) per vertex
    note: str = ""
    sigma: list = field(default_factory=list)  # supply weights (ks)
    rows: list = field(default_factory=list)   # supply rows over (z, ω), each N + r
    src: list = field(default_factory=list)    # interface signal id per supply term

    @property
    def v(self):
        return len(self.A)

    @property
    def c(self):
        return len(self.qc)

    def supply(self):
        N, r = self.N, self.r
        S = [[Fraction(0)] * (N + r) for _ in range(N + r)]
        for j, g in enumerate(self.gamma):
            S[N + j][N + j] += Fraction(g)
        for sg, row in zip(self.sigma, self.rows):
            for a in range(N + r):
                for b in range(N + r):
                    S[a][b] += Fraction(sg) * Fraction(row[a]) * Fraction(row[b])
        for t, M in zip(self.tau, self.qc):
            for a in range(N + r):
                for b in range(N + r):
                    S[a][b] -= Fraction(t) * M[a][b]
        return S

    def lmis(self):
        S = self.supply()
        return [lmi_matrix(Ai, self.B, self.P, self.alpha, S) for Ai in self.A]

    def solve_witnesses(self):
        self.W = [witness(M) for M in self.lmis()]

    def budget(self):
        return sum((Fraction(g) * Fraction(d) ** 2 for g, d in zip(self.gamma, self.delta)),
                   Fraction(0))

    def check(self):
        if not self.alpha > 0:
            raise EmitError("α ≤ 0")
        if any(t < 0 for t in self.tau) or any(g < 0 for g in self.gamma):
            raise EmitError("negative multiplier")
        if ex.transpose(self.P) != self.P:
            raise EmitError("P not symmetric")
        if not self.level < self.outer:
            raise EmitError("level ≥ outer")
        if not self.budget() <= self.alpha * self.level:
            raise EmitError(f"budget {float(self.budget())} > α·level "
                            f"{float(self.alpha * self.level)}")
        if not self.W:
            self.solve_witnesses()
        for M, (L, d) in zip(self.lmis(), self.W):
            if not dom_check(M, L, d):
                raise EmitError("LMI witness fails")

    def V(self, x):
        z = [sum((Fraction(a) * Fraction(b) for a, b in zip(row, x)), Fraction(0)) - Fraction(c)
             for row, c in zip(self.L, self.z0)]
        return ex.quad(self.P, z)

    def p_witness(self):
        W = witness([[Fraction(x) for x in r] for r in self.P])
        return W

    def lean(self, i, n: int, qc_terms=None, pw=None) -> list[str]:
        """`D{i}`, `W…`, `C{i}`, `B{i} : Dynacert.QC.Block n`."""
        N, r, v, c, ks = self.N, self.r, self.v, self.c, len(self.sigma)
        o = []
        if self.note:
            o.append(f"/-- Block {i}: {self.note} -/")
        o.append(f"def D{i} : QCData {N} {r} {v} {c} {ks} where")
        o.append("  A := ![" + ",\n    ".join(R.mat(Ai, N, N) for Ai in self.A) + "]")
        o.append(f"  B := {R.mat(self.B, N, r)}")
        qcl = qc_terms if qc_terms is not None else [R.blocks(M, N, r) for M in self.qc]
        o.append("  qc := ![" + ",\n    ".join(qcl) + "]")
        o.append(f"  γ := {R.vec(self.gamma)}")
        o.append(f"  σ := {R.vec(self.sigma)}")
        o.append("  r := ![" + ", ".join(f"Sum.elim {R.vec(row[:N])} {R.vec(row[N:])}"
                                          for row in self.rows) + "]")
        o.append(f"  P := {R.mat(self.P, N, N)}")
        o.append(f"  α := {R.qQ(self.alpha)}")
        o.append(f"  τ := {R.vec(self.tau)}")
        o.append("")
        for k, (L, d) in enumerate(self.W):
            o.append(f"def W{i}_{k}L : Matrix (Fin {N} ⊕ Fin {r}) (Fin {N} ⊕ Fin {r}) ℚ :=")
            o.append("  " + R.blocks(L, N, r))
            o.append(f"def W{i}_{k}d : Fin {N} ⊕ Fin {r} → ℚ := {R.sumvec(d, N)}")
            o.append("")

        def wit(k):
            return (f"(⟨W{i}_{k}L, W{i}_{k}d, by decide +kernel, by decide +kernel⟩ : "
                    f"DomWitness (D{i}.lmi {k}))")
        term = "fun j => j.elim0"
        for k in reversed(range(v)):
            idx = "j" + ".succ" * k
            term = (f"Fin.cases (motive := fun j => DomWitness (D{i}.lmi {idx})) {wit(k)} "
                    f"({term})")
        o.append(f"def C{i}_lmi : ∀ j, DomWitness (D{i}.lmi j) :=")
        o.append("  " + term)
        o.append("")
        o.append(f"def C{i} : QCCert D{i} :=")
        o.append(f"  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,"
                 f" C{i}_lmi⟩")
        o.append("")
        PL, Pd = pw if pw is not None else self.p_witness()
        o.append(f"def B{i} : Dynacert.QC.Block {n} where")
        o.append(f"  N := {N}")
        o.append(f"  r := {r}")
        o.append(f"  v := {v}")
        o.append(f"  c := {c}")
        o.append(f"  ks := {ks}")
        o.append(f"  L := {R.mat(self.L, N, n)}")
        o.append(f"  z0 := {R.vec(self.z0)}")
        o.append(f"  D := D{i}")
        o.append(f"  C := C{i}")
        o.append(f"  Ppsd := ⟨{R.mat(PL, N, N)}, {R.vec(Pd)}, by decide +kernel, "
                 "by decide +kernel⟩")
        o.append(f"  δ := {R.vec(self.delta)}")
        o.append("  src := ![" + ", ".join(str(x) for x in self.src) + "]")
        o.append("")
        return o


# ------------------------------------------------------------------------------------------
# Output bounds on a storage sublevel (`Dynacert.Sem.Storage.LinBound`)
# ------------------------------------------------------------------------------------------

def solve_q(L, v):
    """`q` with `Lᵀ q = v` exactly (L: N × n), or None."""
    import sympy as sp
    N = len(L)
    n = len(v)
    qs = sp.symbols(f"_q0:{N}")
    eqs = [sum((sp.Rational(Fraction(L[a][i]).numerator, Fraction(L[a][i]).denominator) * qs[a]
                for a in range(N)), sp.Integer(0))
           - sp.Rational(Fraction(v[i]).numerator, Fraction(v[i]).denominator) for i in range(n)]
    sol = sp.linsolve(eqs, list(qs))
    if not sol:
        return None
    (vals,) = sol
    free = {s: 0 for x in vals for s in sp.sympify(x).free_symbols}
    out = []
    for x in vals:
        x = sp.nsimplify(sp.sympify(x).subs(free))
        out.append(Fraction(int(x.p), int(x.q)))
    return out


@dataclass
class LinBoundData:
    q: list
    b: Fraction
    L: list
    d: list


def lin_bound(P, c, q, den: int = 10**4) -> LinBoundData:
    """Smallest rounded-up `b` (denominator `den`) with a `LinearBoxDom P c q b` witness."""
    import math
    import numpy as np
    Pf = np.array([[float(x) for x in r] for r in P])
    qf = np.array([float(x) for x in q])
    s = math.sqrt(max(float(c) * float(qf @ np.linalg.solve(Pf, qf)), 0.0))
    b = Fraction(math.ceil(s * 1.00005 * den + 1), den)
    n = len(P)
    for _ in range(200):
        M = [[b * b * Fraction(P[i][j]) - Fraction(c) * Fraction(q[i]) * Fraction(q[j])
              for j in range(n)] for i in range(n)]
        W = Ssearch.dom_witness(M)
        if W is not None and dom_check(M, *W):
            return LinBoundData(list(q), b, W[0], W[1])
        b = Fraction(math.ceil(float(b) * 1.0005 * den), den)
    raise EmitError("no output bound witness")


def lin_bound_lean(name: str, T: str, n: int, c, v, B: LinBoundData) -> list[str]:
    N = len(B.q)
    return [f"def {name} : ({T}).LinBound {R.qQ(c)} {R.vec(v)} {R.qQ(B.b)} where",
            f"  q := {R.vec(B.q)}",
            "  hv := by decide +kernel",
            f"  dom := ⟨by decide +kernel, by decide +kernel, ⟨{R.mat(B.L, N, N)},",
            f"    {R.vec(B.d)}, by decide +kernel, by decide +kernel⟩⟩", ""]


def lin_ok(kind: str, b: Fraction, o: Fraction) -> Fraction:
    """The tightest certified value `L` with `LinOk kind b o L`."""
    if kind == "bound":
        return b + abs(o)
    if kind == "upper":
        return o + b
    return o - b


def vertex_eq_lean(name: str, P, L, A, B, z0, omega: str, problem: str = "problem",
                   extra_simp=(), pre=(), sig=None) -> list[str]:
    """`theorem name`: `toReal L *ᵥ rhs = toReal A *ᵥ (toReal L *ᵥ x - rvec z0) + toReal B *ᵥ ω`
    with literal matrices (typed `Fin N`, so `simp only` sees through every index), proved per
    coordinate by evaluating the trees and `ring`. `omega` is the Lean term of `ω`; `pre` are
    tactic lines run first (e.g. obtaining the fixed parameters)."""
    N, n, r = len(L), P.n, len(B[0]) if B else 0
    from . import render as R
    obt, hps = R.obtain_params(P)
    simp = R.simp_list([problem] + list(extra_simp) + R.EVAL_SIMP + R.LIN_SIMP + hps)
    o = [f"theorem {name} (p : Fin {P.k} → ℝ) (hp : {problem}.ParamsOk p) (x : Fin {n} → ℝ)",
         f"    (wv : Fin {P.m} → ℝ) :",
         f"    toReal ({R.mat(L, N, n)} : Matrix (Fin {N}) (Fin {n}) ℚ) *ᵥ "
         f"{problem}.model.rhs p x wv =",
         f"      toReal ({R.mat(A, N, N)} : Matrix (Fin {N}) (Fin {N}) ℚ) *ᵥ",
         f"        (toReal ({R.mat(L, N, n)} : Matrix (Fin {N}) (Fin {n}) ℚ) *ᵥ x - "
         f"rvec ({R.vec(z0)} : Fin {N} → ℚ)) +",
         f"      toReal ({R.mat(B, N, r)} : Matrix (Fin {N}) (Fin {r}) ℚ) *ᵥ ({omega} : Fin {r} → ℝ) := by"]
    o += ["  " + s for s in list(pre) + obt]
    o += ["  funext i", "  fin_cases i <;>", f"    simp only {simp} <;>", "    ring", ""]
    return o


# ------------------------------------------------------------------------------------------
# Link obligations shared by the methods
# ------------------------------------------------------------------------------------------

def init_point(P):
    if any(b is None or Fraction(b[0]) != Fraction(b[1]) for b in P.init):
        raise EmitError("only fixed initial states are supported yet (Box: TODO)")
    return [Fraction(b[0]) for b in P.init]


def init_fixed_lean(P, blk: str, level_term: str, name: str = "init_le") -> list[str]:
    """`theorem name : x₀ admissible → blk.V x₀ ≤ level` for a fixed initial state:
    `x₀ = c` from `InitOk`, then `V(c)` computed exactly (`decide`)."""
    from . import render as R
    c = R.vec(init_point(P))
    n = P.n
    return [
        f"theorem {name} (x₀ : Fin {n} → ℝ) (hx : problem.InitOk x₀) :",
        f"    {blk}.V x₀ ≤ (({level_term} : ℚ) : ℝ) := by",
        f"  have e : x₀ = fun i => ((({c} : Fin {n} → ℚ) i : ℚ) : ℝ) := by",
        "    funext i",
        "    fin_cases i <;> exact le_antisymm (hx _ _ _ rfl).2 (hx _ _ _ rfl).1",
        "  subst e",
        f"  have hz : {blk}.z (fun i => ((({c} : Fin {n} → ℚ) i : ℚ) : ℝ)) =",
        f"      fun i => ((({blk}.L *ᵥ {c} - {blk}.z0) i : ℚ) : ℝ) := by",
        "    rw [QC.Block.z_eq]",
        "    funext i",
        "    simp only [rvec, Pi.sub_apply, Rat.cast_sub, Matrix.mulVec, dotProduct,",
        "      Matrix.map_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul]",
        f"  rw [QC.Block.V_eq, hz]",
        f"  refine (quad_toReal_cast {blk}.D.P _).trans_le ?_",
        f"  exact_mod_cast (by decide +kernel : quad {blk}.D.P ({blk}.L *ᵥ {c} - {blk}.z0) ≤ "
        f"{level_term})", ""]


def peak_lines(P, sig_inputs: list, indent: str = "    ", offset: int = 0) -> list[str]:
    """Goal `∀ j, γ j ≠ 0 → |ω j| ≤ δ j` where `ω` lists `offset` residuals then the inputs
    `sig_inputs`; residual components are discharged by the caller (`· sorry` never: the
    caller passes their proofs via `residual`)."""
    from . import render as R
    o = [f"{indent}intro j _", f"{indent}fin_cases j"]
    for j in sig_inputs:
        pk = next(i for i, (jj, _) in enumerate(P.peak) if jj == j)
        o.append(f"{indent}· exact hin.1 ({j}, {R.qQ(P.peak[pk][1])}) (by decide +kernel)")
    return o


def dom_lean(P, box: str | None, indent: str = "  ", hyp: str = "hS") -> list[str]:
    """`dom` by `ODE.dom_of_domOk` on a state box (`box` a Lean `List Iv` proven by
    `{box}_mem`, or the unbounded box when None)."""
    o = [f"{indent}dom := by", f"{indent}  intro p x wv hp {hyp}"]
    if box is None:
        o.append(f"{indent}  exact ODE.dom_of_domOk (bx := []) (by decide +kernel) "
                 "(fun _ => trivial) (Problem.inBox_paramBox hp) wv")
    else:
        o.append(f"{indent}  exact ODE.dom_of_domOk (bx := {box}) (by decide +kernel) "
                 f"({box}_mem {hyp}) (Problem.inBox_paramBox hp) wv")
    return o


def guar_lean(P, outs: list, hyp_term: str, indent: str = "  ", reg: str = "hS") -> list[str]:
    """`guar` by `LinBound.holds`: `outs[j] = (LinBound name, d)`; `hyp_term` proves the
    storage level hypothesis the LinBound needs (a term in `reg`)."""
    from . import render as R
    o = [f"{indent}guar := by", f"{indent}  intro p x wv _ {reg} j", f"{indent}  fin_cases j"]
    for j, (name, d) in enumerate(outs):
        o.append(f"{indent}  · exact ({name}).holds (e := (problem.guar {j}).e) "
                 f"(d := {R.qQ(d)}) (by decide +kernel) (by decide +kernel) p wv {hyp_term}")
    return o
