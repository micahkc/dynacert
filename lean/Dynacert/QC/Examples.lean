import Dynacert.QC.Methods
import Dynacert.QC.Atoms
import Dynacert.QC.Init

/-!
# End-to-end tests of the QC soundness theorems

Small hand-written `Sem.Problem`s certified through `lmi_sound`, `sector_sound` and
`compose_sound` with concrete rational data, written in the shape a generated `Cert.lean`
has: data `def`s, kernel-checked witnesses (`decide +kernel`), a link proved with library
lemmas and `simp only`/`ring`, and `theorem certified : problem.Claim`.
-/

namespace Dynacert.QC.Examples

open Matrix Dynacert Dynacert.Sector Dynacert.Normal Dynacert.Sem

/-! ### 1. Scalar LTI with a peak-bounded disturbance: `ẋ = -x + w`, `|w| ≤ 1`, `|x| ≤ 11/10` -/

def ex1 : Problem 1 1 0 1 where
  model := ⟨![.add (.neg (.state 0)) (.input 0)]⟩
  params := fun l => l.elim0
  init := ![some (0, 0)]
  peak := [(0, 1)]
  guar := ![⟨.state 0, .bound, 11 / 10⟩]

/-- `V = x²`, `α = 1`, `γ = 1`: `-[[A+Aᵀ+α, 1],[1, 0]] + diag(0, 1) = [[1, -1], [-1, 1]]`. -/
abbrev blk1 : Block 1 where
  N := 1
  r := 1
  v := 1
  c := 0
  ks := 0
  L := !![1]
  z0 := ![0]
  D := { A := ![!![-1]], B := !![1], qc := fun j => j.elim0, γ := ![1], σ := ![], r := ![],
         P := !![1], α := 1, τ := ![] }
  C := { hα := by decide +kernel, hτ := by decide +kernel, hγ := by decide +kernel,
         P_symm := by decide +kernel,
         lmi := domWitnesses _ ![0] ![0] (by decide +kernel) (by decide +kernel) }
  Ppsd := ⟨0, 0, by decide +kernel, by decide +kernel⟩
  δ := ![1]
  src := ![]

/-- `|x| ≤ 1` on `{x² ≤ 1}`. -/
def bound1 : blk1.sto.LinBound 1 (Pi.single 0 1) 1 :=
  ⟨![1], by decide +kernel, ⟨by decide +kernel, by decide +kernel,
    ⟨0, 0, by decide +kernel, by decide +kernel⟩⟩⟩

theorem link1 : LmiLink ex1 blk1 1 2 ![1] where
  no_qc := rfl
  init := fun _ _ _ hx => blk1.init_point ![0] (by decide +kernel) (by decide +kernel) hx
  normal := by
    intro p x wv hp hw hr
    refine ⟨(0 : Fin 1), ![Sem.get wv 0], ?_, ?_⟩
    · funext i
      fin_cases i
      simp only [ex1, blk1, Sem.ODE.rhs, Sem.Expr.eval, Sem.get, Block.z_eq,
        mulVec_toReal_apply, Pi.add_apply, Pi.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Matrix.cons_val_zero, Matrix.of_apply, rvec, Fin.isValue]
      norm_num
    · intro j _
      fin_cases j
      exact peak_le hw (j := 0) (b := 1) (by decide +kernel)
  dom := fun _ x wv hp _ =>
    ODE.dom_of_domOk (bx := []) (by decide +kernel) (inBox_nil x) (Problem.inBox_paramBox hp) wv
  guar := by
    intro p x wv hp hx j
    fin_cases j
    exact bound1.holds (d := 0) (by decide +kernel) (by decide +kernel) p wv hx

theorem certified1 : ex1.Claim :=
  ex1.claim_of_claimWith (by decide +kernel)
    (lmi_sound rfl (by decide +kernel) (by decide +kernel) link1)

/-! ### 2. Scalar nonlinear with the `√` atom: `ẋ = -2 √(1 - x²) x + w`, `|w| ≤ 1/10`

Normal form `ẋ = -2x + w - 2 ω₁` with `ω₁ = (√(1 - x²) - 1) x`, a sector term in `x` with
gain `√(1 - x²) - 1 ∈ [-1/40, 0]` on `|x| ≤ 1/5` (outer level `x² ≤ 1/25`). The claim
includes the domain `1 - x² > 0`. -/

def ex2 : Problem 1 1 0 1 where
  model := ⟨![.add (.mul (.mul (.const (-2)) (.sqrt (.sub (.const 1) (.pow (.state 0) 2))))
    (.state 0)) (.input 0)]⟩
  params := fun l => l.elim0
  init := ![some (0, 0)]
  peak := [(0, 1 / 10)]
  guar := ![⟨.state 0, .bound, 1 / 5⟩]

/-- The `√` argument. -/
def arg2 : Expr := .sub (.const 1) (.pow (.state 0) 2)

abbrev blk2 : Block 1 where
  N := 1
  r := 2
  v := 1
  c := 1
  ks := 0
  L := !![1]
  z0 := ![0]
  D := { A := ![!![-2]], B := !![1, -2],
         qc := ![qcSector (Sum.elim ![1] ![0, 0]) 1 (-1 / 40) 0],
         γ := ![1, 0], σ := ![], r := ![], P := !![1], α := 1 / 2, τ := ![8] }
  C := { hα := by decide +kernel, hτ := by decide +kernel, hγ := by decide +kernel,
         P_symm := by decide +kernel,
         lmi := domWitnesses _ ![0] ![0] (by decide +kernel) (by decide +kernel) }
  Ppsd := ⟨0, 0, by decide +kernel, by decide +kernel⟩
  δ := ![1 / 10, 0]
  src := ![]

/-- `|x| ≤ 1/5` on the outer level `x² ≤ 1/25`. -/
def outer2 : blk2.sto.LinBound (1 / 25) (Pi.single 0 1) (1 / 5) :=
  ⟨![1], by decide +kernel, ⟨by decide +kernel, by decide +kernel,
    ⟨0, 0, by decide +kernel, by decide +kernel⟩⟩⟩

/-- `|x| ≤ 3/20` on the level `x² ≤ 1/50`. -/
def inner2 : blk2.sto.LinBound (1 / 50) (Pi.single 0 1) (3 / 20) :=
  ⟨![1], by decide +kernel, ⟨by decide +kernel, by decide +kernel,
    ⟨0, 0, by decide +kernel, by decide +kernel⟩⟩⟩

def outerBox2 : blk2.sto.BoxCert (1 / 25) := ⟨fun i => match i with | 0 => some ⟨1 / 5, outer2⟩⟩
def innerBox2 : blk2.sto.BoxCert (1 / 50) := ⟨fun i => match i with | 0 => some ⟨3 / 20, inner2⟩⟩

theorem link2 : SectorLink ex2 blk2 (1 / 50) (1 / 25) ![1 / 5] where
  init := fun _ _ _ hx => blk2.init_point ![0] (by decide +kernel) (by decide +kernel) hx
  normal := by
    intro p x wv hp hw hr
    have hx : InBox outerBox2.box x := outerBox2.inBox hr
    refine ⟨(0 : Fin 1), ![Sem.get wv 0, (√(arg2.eval p x wv) - 1) * x 0], ?_, ?_, ?_⟩
    · funext i
      fin_cases i
      simp only [ex2, arg2, blk2, Sem.ODE.rhs, Sem.Expr.eval, Sem.get, Block.z_eq,
        mulVec_toReal_apply, Pi.add_apply, Pi.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Matrix.cons_val_zero, Matrix.of_apply, rvec, Fin.isValue]
      norm_num
      ring
    · intro j
      fin_cases j
      exact qcSector_of_sqrt (a := arg2) (la := 24 / 25) (ha := 1) hx (inBox_nil wv) (Problem.inBox_paramBox hp)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp only [rv, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
              Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
              Block.z_eq, mulVec_toReal_apply, Pi.sub_apply, rvec, Fin.isValue]
            norm_num)
    · intro j hj
      fin_cases j
      · exact peak_le hw (j := 0) (b := 1 / 10) (by decide +kernel)
      · exact absurd rfl hj
  dom := fun _ x wv hp hx =>
    ODE.dom_of_domOk (by decide +kernel) (innerBox2.inBox hx) (Problem.inBox_paramBox hp) wv
  guar := by
    intro p x wv hp hx j
    fin_cases j
    exact inner2.holds (d := 0) (by decide +kernel) (by decide +kernel) p wv hx

theorem certified2 : ex2.Claim :=
  ex2.claim_of_claimWith (by decide +kernel)
    (sector_sound rfl (by decide +kernel) (by decide +kernel) link2)

/-! ### 3. Two subsystems in a loop (compose):
`ẋ₀ = -x₀ + x₁/10 + w`, `ẋ₁ = -x₁ + x₀/10`, `|w| ≤ 1/10`, guarantee `|x₀| ≤ 1/4`

Member 0 (state `x₀`) reads `x₁` as a peak-bounded input, bounded by member 1's outer level;
member 1 reads `x₀`, bounded by member 0's outer level. The loop is closed by
`members_invariant` (joint first exit). -/

def ex3 : Problem 2 1 0 1 where
  model := ⟨![.add (.add (.neg (.state 0)) (.mul (.const (1 / 10)) (.state 1))) (.input 0),
    .add (.neg (.state 1)) (.mul (.const (1 / 10)) (.state 0))]⟩
  params := fun l => l.elim0
  init := ![some (0, 0), some (0, 0)]
  peak := [(0, 1 / 10)]
  guar := ![⟨.state 0, .bound, 1 / 4⟩]

/-- Subsystem 0: `z = x₀`, `ω = (w, x₁)`. -/
abbrev blk30 : Block 2 where
  N := 1
  r := 2
  v := 1
  c := 0
  ks := 0
  L := !![1, 0]
  z0 := ![0]
  D := { A := ![!![-1]], B := !![1, 1 / 10], qc := fun j => j.elim0, γ := ![1, 1 / 10],
         σ := ![], r := ![], P := !![1], α := 1 / 2, τ := ![] }
  C := { hα := by decide +kernel, hτ := by decide +kernel, hγ := by decide +kernel,
         P_symm := by decide +kernel,
         lmi := domWitnesses _ ![0] ![0] (by decide +kernel) (by decide +kernel) }
  Ppsd := ⟨0, 0, by decide +kernel, by decide +kernel⟩
  δ := ![1 / 10, 1 / 8]
  src := ![]

/-- Subsystem 1: `z = x₁`, `ω = (x₀)`. -/
abbrev blk31 : Block 2 where
  N := 1
  r := 1
  v := 1
  c := 0
  ks := 0
  L := !![0, 1]
  z0 := ![0]
  D := { A := ![!![-1]], B := !![1 / 10], qc := fun j => j.elim0, γ := ![1 / 10],
         σ := ![], r := ![], P := !![1], α := 1 / 2, τ := ![] }
  C := { hα := by decide +kernel, hτ := by decide +kernel, hγ := by decide +kernel,
         P_symm := by decide +kernel,
         lmi := domWitnesses _ ![0] ![0] (by decide +kernel) (by decide +kernel) }
  Ppsd := ⟨0, 0, by decide +kernel, by decide +kernel⟩
  δ := ![1 / 4]
  src := ![]

abbrev mem30 : Storage 2 :=
  Storage.ofBlock blk30 rfl (1 / 25) (1 / 16) (by decide +kernel) (by decide +kernel)
abbrev mem31 : Storage 2 :=
  Storage.ofBlock blk31 rfl (1 / 80) (1 / 64) (by decide +kernel) (by decide +kernel)

/-- `|x₀| ≤ 1/4` on member 0's outer level, `|x₀| ≤ 1/5` on its level. -/
def b30o : blk30.sto.LinBound (1 / 16) (Pi.single 0 1) (1 / 4) :=
  ⟨![1], by decide +kernel, ⟨by decide +kernel, by decide +kernel,
    ⟨0, 0, by decide +kernel, by decide +kernel⟩⟩⟩
def b30i : blk30.sto.LinBound (1 / 25) (Pi.single 0 1) (1 / 5) :=
  ⟨![1], by decide +kernel, ⟨by decide +kernel, by decide +kernel,
    ⟨0, 0, by decide +kernel, by decide +kernel⟩⟩⟩
/-- `|x₁| ≤ 1/8` on member 1's outer level. -/
def b31o : blk31.sto.LinBound (1 / 64) (Pi.single 1 1) (1 / 8) :=
  ⟨![1], by decide +kernel, ⟨by decide +kernel, by decide +kernel,
    ⟨0, 0, by decide +kernel, by decide +kernel⟩⟩⟩

/-- Block 0's normal form, given the bound on its interface input `x₁`. -/
theorem normal30 (p : Fin 0 → ℝ) (x : Fin 2 → ℝ) (wv : Fin 1 → ℝ) (hw : InputsAt ex3 wv)
    (h1 : |x 1| ≤ (1 / 8 : ℚ)) : blk30.Normal (ex3.model.rhs p x wv) x (fun _ => 0) := by
  refine Block.normal_of_vertex (i := (0 : Fin 1)) (ω := ![Sem.get wv 0, x 1])
    ⟨?_, fun j => j.elim0, ?_, fun l => l.elim0⟩
  · funext r
    fin_cases r
    simp only [ex3, Sem.ODE.rhs, Sem.Expr.eval, Sem.get, Block.z_eq, mulVec_toReal_apply,
      Pi.add_apply, Pi.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.of_apply, rvec,
      Fin.isValue]
    norm_num
    ring
  · intro j _
    fin_cases j
    · exact peak_le hw (j := 0) (b := 1 / 10) (by decide +kernel)
    · exact h1

/-- Block 1's normal form, given the bound on its interface input `x₀`. -/
theorem normal31 (p : Fin 0 → ℝ) (x : Fin 2 → ℝ) (wv : Fin 1 → ℝ)
    (h0 : |x 0| ≤ (1 / 4 : ℚ)) : blk31.Normal (ex3.model.rhs p x wv) x (fun _ => 0) := by
  refine Block.normal_of_vertex (i := (0 : Fin 1)) (ω := ![x 0])
    ⟨?_, fun j => j.elim0, ?_, fun l => l.elim0⟩
  · funext r
    fin_cases r
    simp only [ex3, Sem.ODE.rhs, Sem.Expr.eval, Sem.get, Block.z_eq, mulVec_toReal_apply,
      Pi.add_apply, Pi.sub_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.of_apply, rvec,
      Fin.isValue]
    norm_num
  · intro j _
    fin_cases j
    exact h0

theorem link3 : Link ex3 ![mem30, mem31] ![1 / 5] where
  init := init_point _ ![0, 0] (by decide +kernel) (by decide +kernel)
  normal := by
    intro p x wv hp hw hr i
    have h0 : |x 0| ≤ (1 / 4 : ℚ) :=
      mem30.abs_coord_le (b := (0 : Fin 1)) b30o (by decide +kernel) (hr 0)
    have h1 : |x 1| ≤ (1 / 8 : ℚ) :=
      mem31.abs_coord_le (b := (0 : Fin 1)) b31o (by decide +kernel) (hr 1)
    fin_cases i
    · exact ⟨fun _ => 0, fun b => by fin_cases b; exact normal30 p x wv hw h1⟩
    · exact ⟨fun _ => 0, fun b => by fin_cases b; exact normal31 p x wv h0⟩
  dom := fun _ x wv hp _ =>
    ODE.dom_of_domOk (bx := []) (by decide +kernel) (inBox_nil x) (Problem.inBox_paramBox hp) wv
  guar := by
    intro p x wv hp hx j
    fin_cases j
    exact mem30.guar_of_block (b := (0 : Fin 1)) b30i (d := 0) (by decide +kernel) (by decide +kernel)
      p wv (hx 0)

theorem certified3 : ex3.Claim :=
  ex3.claim_of_claimWith (by decide +kernel) (compose_sound link3)

end Dynacert.QC.Examples

#print axioms Dynacert.QC.Examples.certified1
#print axioms Dynacert.QC.Examples.certified2
#print axioms Dynacert.QC.Examples.certified3
