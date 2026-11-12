import Dynacert.Linear.Channels
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Symmetry reduction of vertex LMIs

A polytopic certificate needs the per-channel LMI at every vertex `Aᵢ`. When the family has a
symmetry (a matrix `S` on states and `S_w` on disturbance channels with `A_r S = S Aᵢ`,
`B S_w = S B`, and a storage `P` with `SᵀPS = P`), the LMI at `Aᵢ` is a congruence of the LMI
at the representative `A_r`, so one PSD witness serves the whole orbit (`PSDWitness.ofVertex`).

A parameter that enters through a direction `Δ` with `ΔᵀP + PΔ = 0` cancels from the LMI, so
vertices that differ only along `Δ` also share a witness. For a skew `Δ` that commutes with
`P` this is automatic (`free_parameter_cancels`); on SE_K(3) the reference angular velocity is
such a direction for every `P = P̂ ⊗ I₃` (`omega_cancels`).

The conditions are equalities of rational matrices, so a generated certificate discharges them
with `decide +kernel`. `S` need not be orthogonal: congruence by any matrix preserves PSD.
Search, group detection and orbit choice are untrusted (`python/dynacert/symmetry.py`).
-/

namespace Dynacert.Linear

open Matrix Dynacert

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n m : ℕ}

/-! ### Congruence of witnesses -/

/-- A witness for `M` gives one for any congruence `Tᵀ M T`. -/
def _root_.Dynacert.PSDWitness.congr {M M' : Matrix ι ι ℚ} (W : PSDWitness M) (T : Matrix ι ι ℚ)
    (h : M' = Tᵀ * M * T) : PSDWitness M' where
  L := W.L * T
  d := W.d
  d_nonneg := W.d_nonneg
  factor := by
    have hf := congrArg (fun X => Tᵀ * X * T) W.factor
    simp only at hf
    rw [h, hf, transpose_mul]
    simp only [Matrix.mul_assoc]

/-- The per-channel LMI at `Aᵢ` is the congruence of the LMI at `A_r` by `diag(S, S_w)`. -/
theorem channelLmi_congr {R : Type*} [CommRing R] (Ar Ai Δ S P : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) (Sw : Matrix (Fin m) (Fin m) R) (α : R) (γ : Fin m → R)
    (hA : Ar * S = S * (Ai - Δ)) (hΔ : Δᵀ * P + P * Δ = 0) (hB : B * Sw = S * B)
    (hP : Sᵀ * P * S = P) (hγ : Swᵀ * diagonal γ * Sw = diagonal γ) :
    channelLmi Ai B P α γ =
      (fromBlocks S 0 0 Sw)ᵀ * channelLmi Ar B P α γ * fromBlocks S 0 0 Sw := by
  -- `Sᵀ Arᵀ P S = (Aᵢ - Δ)ᵀ P` and `Sᵀ P Ar S = P (Aᵢ - Δ)`
  have h1 : Sᵀ * Arᵀ * P * S = (Ai - Δ)ᵀ * P := by
    have : Sᵀ * Arᵀ = (S * (Ai - Δ))ᵀ := by rw [← hA, transpose_mul]
    rw [this, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, hP]
  have h2 : Sᵀ * P * Ar * S = P * (Ai - Δ) := by
    rw [Matrix.mul_assoc _ Ar, hA, ← Matrix.mul_assoc, hP]
  have hTL : Sᵀ * (-(Arᵀ * P + P * Ar + α • P)) * S = -(Aiᵀ * P + P * Ai + α • P) := by
    have e : Sᵀ * (-(Arᵀ * P + P * Ar + α • P)) * S =
        -(Sᵀ * Arᵀ * P * S + Sᵀ * P * Ar * S + α • (Sᵀ * P * S)) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e, h1, h2, hP, transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    have : Aiᵀ * P + P * Ai = Aiᵀ * P - Δᵀ * P + (P * Ai - P * Δ) + (Δᵀ * P + P * Δ) := by abel
    rw [hΔ, add_zero] at this
    rw [this]
  have hTR : Sᵀ * (-(P * B)) * Sw = -(P * B) := by
    have e : Sᵀ * (-(P * B)) * Sw = -(Sᵀ * P * (B * Sw)) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e, hB, ← Matrix.mul_assoc, hP]
  have hBL : Swᵀ * (-(Bᵀ * P)) * S = -(Bᵀ * P) := by
    have e : Swᵀ * (-(Bᵀ * P)) * S = -(Swᵀ * Bᵀ * P * S) := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    have : Swᵀ * Bᵀ = (S * B)ᵀ := by rw [← hB, transpose_mul]
    rw [e, this, transpose_mul, Matrix.mul_assoc Bᵀ, Matrix.mul_assoc Bᵀ, hP]
  simp only [channelLmi, fromBlocks_transpose, fromBlocks_multiply, transpose_zero,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hTL, hTR, hBL, hγ]

/-- **One witness per orbit.** The PSD witness of the LMI at a representative vertex `A_r`
certifies the LMI at `Aᵢ` whenever `Aᵢ` is in its orbit (`A_r S = S (Aᵢ - Δ)`) and the
storage is invariant. -/
def _root_.Dynacert.PSDWitness.ofVertex {Ar Ai : Matrix (Fin n) (Fin n) ℚ} {B : Matrix (Fin n) (Fin m) ℚ}
    {P : Matrix (Fin n) (Fin n) ℚ} {α : ℚ} {γ : Fin m → ℚ}
    (W : PSDWitness (channelLmi Ar B P α γ)) (S Δ : Matrix (Fin n) (Fin n) ℚ)
    (Sw : Matrix (Fin m) (Fin m) ℚ)
    (hA : Ar * S = S * (Ai - Δ)) (hΔ : Δᵀ * P + P * Δ = 0) (hB : B * Sw = S * B)
    (hP : Sᵀ * P * S = P) (hγ : Swᵀ * diagonal γ * Sw = diagonal γ) :
    PSDWitness (channelLmi Ai B P α γ) :=
  W.congr _ (channelLmi_congr Ar Ai Δ S P B Sw α γ hA hΔ hB hP hγ)

/-! ### Facts behind the reduction (symmetry-reduced LMIs, Section 8) -/

section Algebra

variable {R : Type*} [CommRing R]

omit [DecidableEq ι] in
/-- A skew direction that commutes with `P` cancels from `AᵀP + PA`. -/
theorem free_parameter_cancels (A P : Matrix ι ι R) (hA : Aᵀ = -A) (hc : A * P = P * A) :
    Aᵀ * P + P * A = 0 := by
  rw [hA, Matrix.neg_mul, hc, neg_add_cancel]

omit [DecidableEq ι] in
/-- The commutant is closed under brackets of generators, so commuting with the generators of
a Lie algebra implies commuting with all of it. -/
theorem commutes_bracket (P X Y : Matrix ι ι R) (hX : P * X = X * P) (hY : P * Y = Y * P) :
    P * (X * Y - Y * X) = (X * Y - Y * X) * P := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hX, hY]
  simp only [Matrix.mul_assoc, hX, hY]

/-- Inverse congruence: for orthogonal `Q`, `M' = Q M Qᵀ` gives back `M = Qᵀ M' Q`. -/
theorem congruence_inverse (Q M M' : Matrix ι ι R) (hQ : Qᵀ * Q = 1) (h : M' = Q * M * Qᵀ) :
    M = Qᵀ * M' * Q := by
  calc M = (Qᵀ * Q) * M * (Qᵀ * Q) := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
    _ = Qᵀ * (Q * M * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
    _ = Qᵀ * M' * Q := by rw [h]

/-- Cofactor identity: `(Ma) × (Mb) = adj(M)ᵀ (a × b)` for every `3 × 3` matrix. -/
theorem cross_mulVec_cofactor (M : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R) :
    (M *ᵥ a) ⨯₃ (M *ᵥ b) = (adjugate M)ᵀ *ᵥ (a ⨯₃ b) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

/-- Rotations commute with the cross product: `Q (a × b) = Qa × Qb` on `SO(3)`. -/
theorem rot_cross (Q : Matrix (Fin 3) (Fin 3) R) (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1)
    (a b : Fin 3 → R) : Q *ᵥ (a ⨯₃ b) = (Q *ᵥ a) ⨯₃ (Q *ᵥ b) := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hadj : adjugate Q = Qᵀ := by
    calc adjugate Q = adjugate Q * (Q * Qᵀ) := by rw [hQ', Matrix.mul_one]
      _ = Qᵀ := by rw [← Matrix.mul_assoc, adjugate_mul, hdet, one_smul, Matrix.one_mul]
  rw [cross_mulVec_cofactor, hadj, transpose_transpose]

open scoped Kronecker in
/-- On SE_K(3) with coordinates `(ξ₀, …, ξ_K) ∈ (ℝ³)^{K+1}`, the reference angular velocity
enters as `I ⊗ W` with `W` skew. It cancels for every storage `P = P̂ ⊗ I₃`. -/
theorem omega_cancels {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Phat : Matrix κ κ R) (W : Matrix (Fin 3) (Fin 3) R) (hW : Wᵀ = -W) :
    ((1 : Matrix κ κ R) ⊗ₖ W)ᵀ * (Phat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R)) +
      (Phat ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R)) * ((1 : Matrix κ κ R) ⊗ₖ W) = 0 := by
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, ← kronecker_add, hW,
    neg_add_cancel, kronecker_zero]

end Algebra

end Dynacert.Linear
