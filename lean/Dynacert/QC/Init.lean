-- STATEMENTS PUBLISHED
import Dynacert.QC.Sound

/-!
# The `init` obligation: the initial box lies in the invariant set

Two ways to prove `Vᵢ(x₀) ≤ ρᵢ` for every admissible initial state:

* `Storage.init_point`: every state has a fixed start value `aᵢ` (`P.init i = some (aᵢ, aᵢ)`,
  Modelica `start = aᵢ, fixed = true`); then `V(a) ≤ ρ` is one rational computation (`decide`).
* `InitCert` (S-procedure): for the initial box `lo ≤ x ≤ hi` (states with `μᵢ = 0` may be
  unconstrained), the matrix
  `ρ e₀e₀ᵀ - Σ_b K_bᵀ P_b K_b - Σᵢ μᵢ (hiᵢ e₀ - eᵢ)(eᵢ - loᵢ e₀)ᵀ` over `y = (1, x)`, with
  `K_b y = L_b x - z₀_b`, is PSD (a `DomWitness`, `decide`). Then on the box
  `0 ≤ ρ - V(x) - Σ μᵢ (hiᵢ - xᵢ)(xᵢ - loᵢ) ≤ ρ - V(x)`.
-/

namespace Dynacert.QC

open Matrix Set Dynacert Dynacert.Linear Dynacert.Sector Dynacert.Normal Dynacert.Sem

variable {n m k g : ℕ}

/-! ### Fixed start values -/

theorem Block.V_cast (Bk : Block n) (a : Fin n → ℚ) :
    Bk.V (fun i => (a i : ℝ)) = ((quad Bk.D.P (Bk.L *ᵥ a - Bk.z0) : ℚ) : ℝ) := by
  rw [← quad_toReal_cast]
  rw [Block.V_eq, Block.z_eq]
  congr 1
  funext i
  simp [mulVec, dotProduct, toReal, rvec]

theorem init_eq_of_point {P : Problem n m k g} (a : Fin n → ℚ)
    (ha : ∀ i, P.init i = some (a i, a i)) {x₀ : Fin n → ℝ} (hx : P.InitOk x₀) :
    x₀ = fun i => (a i : ℝ) := by
  funext i
  obtain ⟨h1, h2⟩ := hx i _ _ (ha i)
  exact le_antisymm h2 h1

/-- **Point initial condition, one block.** -/
theorem Block.init_point (Bk : Block n) {P : Problem n m k g} (a : Fin n → ℚ)
    (ha : ∀ i, P.init i = some (a i, a i)) {level : ℚ}
    (hV : quad Bk.D.P (Bk.L *ᵥ a - Bk.z0) ≤ level)
    {x₀ : Fin n → ℝ} (hx : P.InitOk x₀) : Bk.V x₀ ≤ level := by
  rw [init_eq_of_point a ha hx, Block.V_cast]
  exact_mod_cast hV

/-- **Point initial condition.** Side conditions (`decide`): every state has a fixed start
value, and the storage at that point is below its level. -/
theorem Storage.init_point (S : Storage n) {P : Problem n m k g} (a : Fin n → ℚ)
    (ha : ∀ i, P.init i = some (a i, a i))
    (hV : ∑ b, quad (S.B b).D.P ((S.B b).L *ᵥ a - (S.B b).z0) ≤ S.level)
    {x₀ : Fin n → ℝ} (hx : P.InitOk x₀) : S.V x₀ ≤ S.level := by
  have hx0 : x₀ = fun i => (a i : ℝ) := by
    funext i
    obtain ⟨h1, h2⟩ := hx i _ _ (ha i)
    exact le_antisymm h2 h1
  subst hx0
  unfold Storage.V
  simp_rw [Block.V_cast]
  exact_mod_cast hV

/-- Point initial condition for a whole family (the `init` field of a `Link`). -/
theorem init_point {s : ℕ} (S : Fin s → Storage n) {P : Problem n m k g} (a : Fin n → ℚ)
    (ha : ∀ i, P.init i = some (a i, a i))
    (hV : ∀ i, ∑ b, quad ((S i).B b).D.P (((S i).B b).L *ᵥ a - ((S i).B b).z0) ≤ (S i).level) :
    ∀ (p : Fin k → ℝ) x₀, P.ParamsOk p → P.InitOk x₀ → Inner S x₀ :=
  fun _ _ _ hx i => (S i).init_point a ha (hV i) hx

/-! ### Initial boxes, by the S-procedure -/

/-- The unit vector on the constant coordinate of `y = (1, x)`. -/
def e₀ : Fin 1 ⊕ Fin n → ℚ := Sum.elim (fun _ => 1) 0

/-- The unit vector on state `i` of `y = (1, x)`. -/
def eX (i : Fin n) : Fin 1 ⊕ Fin n → ℚ := Sum.elim 0 (Pi.single i 1)

/-- `K y = L x - z₀` on `y = (1, x)`. -/
def Block.initK (Bk : Block n) : Matrix (Fin Bk.N) (Fin 1 ⊕ Fin n) ℚ :=
  Matrix.of fun a j => Sum.elim (fun _ => -Bk.z0 a) (fun c => Bk.L a c) j

/-- The S-procedure matrix for the initial box `box` with multipliers `μ`. -/
def initMat (S : Storage n) (μ : Fin n → ℚ) (box : Fin n → ℚ × ℚ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℚ :=
  form ![S.level] ![e₀] ![e₀] -
    ∑ b, ((S.B b).initK)ᵀ * (S.B b).D.P * (S.B b).initK -
    form μ (fun i => (box i).2 • e₀ - eX i) (fun i => eX i - (box i).1 • e₀)

/-- The initial box of a problem (`(0, 0)` where there is none; such states need `μᵢ = 0`). -/
def initBox (P : Problem n m k g) (i : Fin n) : ℚ × ℚ := (P.init i).getD (0, 0)

/-- A certificate that the initial box lies in `{V ≤ ρ}`. -/
structure InitCert (P : Problem n m k g) (S : Storage n) where
  μ : Fin n → ℚ
  hμ : ∀ i, 0 ≤ μ i
  hbox : ∀ i, μ i ≠ 0 → (P.init i).isSome = true
  psd : DomWitness (initMat S μ (initBox P))

section Proof

variable {ι : Type*} [Fintype ι]

theorem quad_sub' {R : Type*} [CommRing R] (M N : Matrix ι ι R) (y : ι → R) :
    quad (M - N) y = quad M y - quad N y := by
  simp [quad, sub_mulVec, dotProduct_sub]

theorem quad_sandwich {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] (K : Matrix κ ι R)
    (M : Matrix κ κ R) (y : ι → R) : quad (Kᵀ * M * K) y = quad M (K *ᵥ y) := by
  unfold quad
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

end Proof

/-- The point `y = (1, x)`. -/
def yOf (x : Fin n → ℝ) : Fin 1 ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) x

theorem sum_single_cast (i : Fin n) (x : Fin n → ℝ) :
    ∑ j, (((if j = i then 1 else 0 : ℚ)) : ℝ) * x j = x i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem dot_e₀ (x : Fin n → ℝ) : rv (e₀ (n := n)) ⬝ᵥ yOf x = 1 := by
  simp [e₀, yOf, dotProduct, rv, Fintype.sum_sum_type]

theorem dot_eX (i : Fin n) (x : Fin n → ℝ) : rv (eX i) ⬝ᵥ yOf x = x i := by
  simp [eX, yOf, dotProduct, rv, Fintype.sum_sum_type, Pi.single_apply, sum_single_cast]

theorem dot_lin1 (c : ℚ) (i : Fin n) (x : Fin n → ℝ) :
    rv (c • e₀ - eX i) ⬝ᵥ yOf x = (c : ℝ) - x i := by
  simp [e₀, eX, yOf, dotProduct, rv, Fintype.sum_sum_type, Pi.single_apply, sum_single_cast]; ring

theorem dot_lin2 (c : ℚ) (i : Fin n) (x : Fin n → ℝ) :
    rv (eX i - c • e₀) ⬝ᵥ yOf x = x i - (c : ℝ) := by
  simp [e₀, eX, yOf, dotProduct, rv, Fintype.sum_sum_type, Pi.single_apply, sum_single_cast]; ring

theorem Block.initK_mulVec (Bk : Block n) (x : Fin n → ℝ) :
    toReal Bk.initK *ᵥ yOf x = Bk.z x := by
  funext a
  simp [Block.initK, yOf, mulVec, dotProduct, Fintype.sum_sum_type, toReal, Block.z_eq, rvec]
  ring

theorem toReal_sum' {ι κ : Type*} [Fintype ι] (s : Finset κ) (M : κ → Matrix ι ι ℚ) :
    toReal (∑ b ∈ s, M b) = ∑ b ∈ s, toReal (M b) := by
  ext a c; simp [toReal, Matrix.sum_apply]

/-- **Soundness of `InitCert`.** -/
theorem InitCert.le {P : Problem n m k g} {S : Storage n} (I : InitCert P S)
    {x₀ : Fin n → ℝ} (hx : P.InitOk x₀) : S.V x₀ ≤ S.level := by
  have h := I.psd.quad_nonneg (yOf x₀)
  rw [initMat, toReal, Matrix.map_sub (Rat.castHom ℝ) (map_sub _), Matrix.map_sub (Rat.castHom ℝ) (map_sub _), ← toReal, ← toReal, ← toReal,
    quad_sub', quad_sub', quad_form, quad_form, toReal_sum', quad_sum] at h
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, dot_e₀, mul_one] at h
  have hb : ∀ b, quad (toReal (((S.B b).initK)ᵀ * (S.B b).D.P * (S.B b).initK)) (yOf x₀) =
      (S.B b).V x₀ := by
    intro b
    rw [toReal, Matrix.map_mul, Matrix.map_mul, transpose_map, ← toReal, ← toReal,
      quad_sandwich, Block.initK_mulVec]
    rfl
  simp only [hb] at h
  have hterm : ∀ i, 0 ≤ (I.μ i : ℝ) * ((rv ((initBox P i).2 • e₀ - eX i) ⬝ᵥ yOf x₀) *
      (rv (eX i - (initBox P i).1 • e₀) ⬝ᵥ yOf x₀)) := by
    intro i
    by_cases hμ : I.μ i = 0
    · simp [hμ]
    · have hs := I.hbox i hμ
      obtain ⟨⟨lo, hi⟩, he⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨h1, h2⟩ := hx i lo hi he
      have hd1 : rv ((initBox P i).2 • e₀ - eX i) ⬝ᵥ yOf x₀ = (hi : ℝ) - x₀ i := by
        rw [dot_lin1]; simp [initBox, he]
      have hd2 : rv (eX i - (initBox P i).1 • e₀) ⬝ᵥ yOf x₀ = x₀ i - (lo : ℝ) := by
        rw [dot_lin2]; simp [initBox, he]
      rw [hd1, hd2]
      exact mul_nonneg (Rat.cast_nonneg.mpr (I.hμ i))
        (mul_nonneg (by linarith) (by linarith))
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hterm i
  unfold Storage.V
  linarith

end Dynacert.QC
