-- STATEMENTS PUBLISHED
import Dynacert.Sem.Model
import Dynacert.Linear.LTI

/-!
# R2 library: quadratic storages along solutions

A *storage* is a quadratic function of the state, `V(x) = (L x - z)ᵀ P (L x - z)`, with rational
`L`, `P`, `z`. `L` covers projections onto a subsystem and linear changes of coordinates; `z`
moves the centre (an equilibrium that is not the origin).

The main result is the **storage identity** (`Storage.V_sub`): along a solution in integral form
(`ODE.IsSolutionOn`), for `0 ≤ s ≤ t ≤ T`,

  `V(x t) - V(x s) = ∫ₛᵗ V̇(τ) dτ`,   `V̇(τ) = rate (x τ) (f(p, x τ, w τ))`,

where `rate x v = (L v)ᵀ P (L x - z) + (L x - z)ᵀ P (L v)`, which is `2 (L x - z)ᵀ P (L v)` for a
symmetric `P` (`rate_eq_two_mul`). No differentiability of `x` is assumed: each coordinate of a
solution is absolutely continuous (it is an indefinite integral), and Mathlib's fundamental
theorem of calculus for absolutely continuous functions does the rest.

This file also collects the facts about solutions that every method needs: restriction to a
prefix (`IsSolutionOn.mono`) and the increment form of the integral equation.
-/

namespace Dynacert.Sem

open MeasureTheory Set Matrix Dynacert Dynacert.Linear

variable {n m k : ℕ}

/-! ### Solutions -/

namespace ODE.IsSolutionOn

variable {M : ODE n m k} {p : Fin k → ℝ} {w : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} {T : ℝ}

/-- A solution on `[0, T]` is a solution on every prefix `[0, τ]`. -/
theorem mono (h : M.IsSolutionOn p w x T) {τ : ℝ} (hτ : τ ≤ T) : M.IsSolutionOn p w x τ :=
  ⟨h.cont.mono (Icc_subset_Icc_right hτ),
    fun i => (h.integrable i).mono_set (Icc_subset_Icc_right hτ),
    fun t ht i => h.integral t ⟨ht.1, ht.2.trans hτ⟩ i⟩

/-- Each coordinate of the right-hand side is interval integrable on `0..t`, `t ≤ T`. -/
theorem intervalIntegrable (h : M.IsSolutionOn p w x T) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
    (i : Fin n) : IntervalIntegrable (fun s => M.rhs p (x s) (w s) i) MeasureTheory.volume 0 t :=
  ((h.integrable i).mono_set
    (by rw [uIcc_of_le ht0]; exact Icc_subset_Icc_right ht)).intervalIntegrable

/-- The integral equation between two times. -/
theorem sub_eq_integral (h : M.IsSolutionOn p w x T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) (i : Fin n) :
    x t i - x s i = ∫ τ in s..t, M.rhs p (x τ) (w τ) i := by
  rw [h.integral t ⟨hs.trans hst, ht⟩ i, h.integral s ⟨hs, hst.trans ht⟩ i, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (h.intervalIntegrable (hs.trans hst) ht i)
      (h.intervalIntegrable hs (hst.trans ht) i)]

end ODE.IsSolutionOn

/-! ### Absolutely continuous functions -/

theorem acOn_const (c a b : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem acOn_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using acOn_const 0 a b
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).fun_add (ih fun i hi => h i (by simp [hi]))

/-! ### Quadratic storages with real data

`RStorage` is the same storage with real `L`, `P`, `z`; the rational `Storage` is its cast
(`Storage.toR`, definitionally). The analysis is done here once. -/

/-- A quadratic storage `V(x) = (L x - z)ᵀ P (L x - z)` with real data. -/
structure RStorage (n : ℕ) where
  r : ℕ
  L : Matrix (Fin r) (Fin n) ℝ
  P : Matrix (Fin r) (Fin r) ℝ
  z : Fin r → ℝ

namespace RStorage

variable (S : RStorage n)

noncomputable def coord (x : Fin n → ℝ) : Fin S.r → ℝ := S.L *ᵥ x - S.z

noncomputable def V (x : Fin n → ℝ) : ℝ := quad S.P (S.coord x)

noncomputable def rate (x v : Fin n → ℝ) : ℝ := quadDeriv S.P (S.coord x) (S.L *ᵥ v)

theorem coord_apply (x : Fin n → ℝ) (a : Fin S.r) :
    S.coord x a = ∑ j, S.L a j * x j - S.z a := by
  simp [coord, mulVec, dotProduct]

theorem V_eq_sum (x : Fin n → ℝ) :
    S.V x = ∑ a, S.coord x a * ∑ b, S.P a b * S.coord x b := by
  simp [V, quad, dotProduct, mulVec]

theorem continuous_coord : Continuous S.coord := by
  refine continuous_pi fun a => ?_
  simp only [coord_apply]
  fun_prop

theorem continuous_V : Continuous S.V := by
  have h : S.V = fun x => ∑ a, S.coord x a * ∑ b, S.P a b * S.coord x b :=
    funext S.V_eq_sum
  have hc : ∀ a, Continuous fun x => S.coord x a := fun a =>
    (continuous_apply a).comp S.continuous_coord
  rw [h]
  fun_prop

/-- The vector with `rate x v = v ⬝ᵥ gradV x`. -/
noncomputable def gradV (x : Fin n → ℝ) : Fin n → ℝ :=
  S.Lᵀ *ᵥ ((S.P + S.Pᵀ) *ᵥ S.coord x)

theorem rate_eq_dot (x v : Fin n → ℝ) : S.rate x v = v ⬝ᵥ S.gradV x := by
  rw [gradV, dotProduct_transpose_mulVec, dotProduct_comm, add_mulVec, dotProduct_add,
    dotProduct_transpose_mulVec, rate, quadDeriv]

theorem continuous_gradV : Continuous S.gradV := by
  have hc := S.continuous_coord
  refine continuous_pi fun j => ?_
  simp only [gradV, mulVec, dotProduct]
  have hc' : ∀ a, Continuous fun x => S.coord x a := fun a => (continuous_apply a).comp hc
  fun_prop

theorem acOn_V_comp {F : ℝ → Fin n → ℝ} {a b : ℝ}
    (hF : ∀ i, AbsolutelyContinuousOnInterval (fun t => F t i) a b) :
    AbsolutelyContinuousOnInterval (fun t => S.V (F t)) a b := by
  have hc : ∀ i, AbsolutelyContinuousOnInterval (fun t => S.coord (F t) i) a b := by
    intro i
    simp only [coord_apply]
    exact (acOn_sum _ fun j _ => (hF j).const_mul _).fun_sub (acOn_const _ a b)
  simp only [V_eq_sum]
  exact acOn_sum _ fun i _ => (hc i).fun_mul (acOn_sum _ fun j _ => (hc j).const_mul _)

theorem hasDerivAt_V_comp {y : ℝ → Fin n → ℝ} {y' : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun τ => y τ i) (y' i) t) :
    HasDerivAt (fun τ => S.V (y τ)) (S.rate (y t) y') t := by
  have hc : HasDerivAt (fun τ => S.coord (y τ)) (S.L *ᵥ y') t := by
    refine hasDerivAt_pi.2 fun a => ?_
    simp only [coord_apply]
    have : (S.L *ᵥ y') a = ∑ j, S.L a j * y' j := by
      simp [mulVec, dotProduct]
    rw [this]
    exact (HasDerivAt.fun_sum fun j _ => (h j).const_mul _).sub_const _
  have := quad_hasDirDeriv S.P _ _ univ t hc.hasDerivWithinAt
  exact hasDerivWithinAt_univ.mp this

variable {M : ODE n m k} {p : Fin k → ℝ} {w : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} {T : ℝ}

theorem integrableOn_rate (hx : M.IsSolutionOn p w x T) :
    IntegrableOn (fun τ => S.rate (x τ) (M.rhs p (x τ) (w τ))) (Icc 0 T) := by
  simp only [rate_eq_dot, dotProduct]
  refine integrable_finset_sum _ fun j _ => ?_
  exact (hx.integrable j).mul_continuousOn
    ((continuous_apply j).comp_continuousOn (S.continuous_gradV.comp_continuousOn hx.cont))
    isCompact_Icc

/-- **The storage identity** (real data). -/
theorem V_sub (hx : M.IsSolutionOn p w x T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    S.V (x t) - S.V (x s) = ∫ τ in s..t, S.rate (x τ) (M.rhs p (x τ) (w τ)) := by
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  set f : Fin n → ℝ → ℝ := fun i τ => M.rhs p (x τ) (w τ) i with hf
  have hfi : ∀ i, IntervalIntegrable (f i) volume 0 T := fun i => hx.intervalIntegrable hT le_rfl i
  set F : ℝ → Fin n → ℝ := fun τ i => x 0 i + ∫ σ in (0)..τ, f i σ with hF
  have hFx : ∀ τ ∈ Icc 0 T, F τ = x τ := fun τ hτ => funext fun i => (hx.integral τ hτ i).symm
  have hsub : uIcc s t ⊆ uIcc 0 T := by
    rw [uIcc_of_le hst, uIcc_of_le hT]; exact Icc_subset_Icc hs ht
  have hac : AbsolutelyContinuousOnInterval (fun τ => S.V (F τ)) s t :=
    (S.acOn_V_comp fun i => (acOn_const (x 0 i) 0 T).fun_add
      ((hfi i).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).mono hsub
  have hder : ∀ᵐ τ, τ ∈ uIcc 0 T → ∀ i, HasDerivAt (fun σ => F σ i) (f i τ) τ := by
    have := ae_all_iff.2 fun i => (hfi i).ae_hasDerivAt_integral
    filter_upwards [this] with τ hτ hmem i
    exact (hτ i hmem 0 (by simp)).const_add _
  rw [← hFx t ⟨hs.trans hst, ht⟩, ← hFx s ⟨hs, hst.trans ht⟩, ← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hder] with τ hτ hmem
  rw [uIoc_of_le hst] at hmem
  have hτT : τ ∈ Icc 0 T := ⟨hs.trans hmem.1.le, hmem.2.trans ht⟩
  have hτu : τ ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact hτT
  rw [(S.hasDerivAt_V_comp (hτ hτu)).deriv, hFx τ hτT]

end RStorage

/-! ### Storages -/

/-- A quadratic storage `V(x) = (L x - z)ᵀ P (L x - z)` on `ℝⁿ`, with `r` storage coordinates. -/
structure Storage (n : ℕ) where
  r : ℕ
  L : Matrix (Fin r) (Fin n) ℚ
  P : Matrix (Fin r) (Fin r) ℚ
  z : Fin r → ℚ := 0

namespace Storage

variable (S : Storage n)

/-- The storage coordinates `L x - z`. -/
noncomputable def coord (x : Fin n → ℝ) : Fin S.r → ℝ :=
  toReal S.L *ᵥ x - fun i => (S.z i : ℝ)

/-- The storage value `V(x) = (L x - z)ᵀ P (L x - z)`. -/
noncomputable def V (x : Fin n → ℝ) : ℝ := quad (toReal S.P) (S.coord x)

/-- The rate of `V` at `x` in direction `v`: `(L v)ᵀ P (L x - z) + (L x - z)ᵀ P (L v)`. Along a
solution, `v` is the right-hand side `f(p, x, w)`. -/
noncomputable def rate (x v : Fin n → ℝ) : ℝ := quadDeriv (toReal S.P) (S.coord x) (toReal S.L *ᵥ v)

/-- The plain storage `xᵀ P x` (`L = 1`, `z = 0`). -/
def ofP (P : Matrix (Fin n) (Fin n) ℚ) : Storage n := ⟨n, 1, P, 0⟩

@[simp] theorem ofP_coord (P : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :
    (ofP P).coord x = x := by
  ext i
  change ((1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) *ᵥ x - fun i =>
    (((0 : Fin n → ℚ) i : ℚ) : ℝ)) i = x i
  simp [Matrix.map_one]

@[simp] theorem ofP_V (P : Matrix (Fin n) (Fin n) ℚ) (x : Fin n → ℝ) :
    (ofP P).V x = quad (toReal P) x := by
  simp only [V, ofP_coord]; rfl

@[simp] theorem ofP_rate (P : Matrix (Fin n) (Fin n) ℚ) (x v : Fin n → ℝ) :
    (ofP P).rate x v = quadDeriv (toReal P) x v := by
  have h1 : toReal (ofP P).L *ᵥ v = v := by
    change (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ) *ᵥ v = v
    simp [Matrix.map_one]
  simp only [rate, ofP_coord, h1]; rfl

/-- For symmetric `P` the rate is `2 (L x - z)ᵀ P (L v)`. -/
theorem rate_eq_two_mul {S : Storage n} (hP : S.Pᵀ = S.P) (x v : Fin n → ℝ) :
    S.rate x v = 2 * (S.coord x ⬝ᵥ toReal S.P *ᵥ (toReal S.L *ᵥ v)) := by
  have hPr : (toReal S.P)ᵀ = toReal S.P := by rw [toReal, ← transpose_map, hP]
  have h := dotProduct_transpose_mulVec (toReal S.L *ᵥ v) (toReal S.P) (S.coord x)
  rw [hPr] at h
  rw [rate, quadDeriv, h]
  ring

/-- The storage with real data. -/
noncomputable def toR : RStorage n := ⟨S.r, toReal S.L, toReal S.P, fun i => (S.z i : ℝ)⟩

theorem V_toR : S.toR.V = S.V := rfl
theorem rate_toR : S.toR.rate = S.rate := rfl

theorem coord_apply (x : Fin n → ℝ) (a : Fin S.r) :
    S.coord x a = ∑ j, (S.L a j : ℝ) * x j - S.z a := by
  simp [coord, mulVec, dotProduct, toReal]

theorem continuous_V : Continuous S.V := S.toR.continuous_V

theorem continuousOn_V_comp {x : ℝ → Fin n → ℝ} {I : Set ℝ} (hx : ContinuousOn x I) :
    ContinuousOn (fun t => S.V (x t)) I :=
  S.continuous_V.comp_continuousOn hx

variable {M : ODE n m k} {p : Fin k → ℝ} {w : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} {T : ℝ}

/-- The rate along a solution is integrable on `[0, T]`. -/
theorem integrableOn_rate (hx : M.IsSolutionOn p w x T) :
    IntegrableOn (fun τ => S.rate (x τ) (M.rhs p (x τ) (w τ))) (Icc 0 T) :=
  S.toR.integrableOn_rate hx

/-- **The storage identity.** Along a solution, `V(x t) - V(x s) = ∫ₛᵗ rate(x, f(p, x, w))`. -/
theorem V_sub (hx : M.IsSolutionOn p w x T) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    S.V (x t) - S.V (x s) = ∫ τ in s..t, S.rate (x τ) (M.rhs p (x τ) (w τ)) :=
  S.toR.V_sub hx hs hst ht

/-- The storage identity for a finite sum of storages (block-diagonal composition). -/
theorem sum_V_sub {ι : Type*} [Fintype ι] (S : ι → Storage n) (hx : M.IsSolutionOn p w x T)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∑ i, (S i).V (x t) - ∑ i, (S i).V (x s) =
      ∫ τ in s..t, ∑ i, (S i).rate (x τ) (M.rhs p (x τ) (w τ)) := by
  have hT : 0 ≤ T := hs.trans (hst.trans ht)
  rw [intervalIntegral.integral_finset_sum, ← Finset.sum_sub_distrib]
  · exact Finset.sum_congr rfl fun i _ => (S i).V_sub hx hs hst ht
  · intro i _
    refine ((S i).integrableOn_rate hx).mono_set ?_ |>.intervalIntegrable
    rw [uIcc_of_le hst]; exact Icc_subset_Icc hs ht

end Storage

end Dynacert.Sem
