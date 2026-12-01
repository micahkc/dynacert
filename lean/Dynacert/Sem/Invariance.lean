-- STATEMENTS PUBLISHED
import Dynacert.Sem.Storage
import Dynacert.Compose.AssumeGuarantee

/-!
# R2 library: invariant sublevel sets by first exit

Scalar lemmas first. `u` is continuous on `[0, T]` with increments `u t - u s = ∫ₛᵗ φ`
(an integral, so `φ` need only be defined almost everywhere). If `φ ≤ 0` almost everywhere
on the set where `c < u ≤ b`, with a margin `c < b`, and `u 0 ≤ c`, then `u ≤ c` on `[0, T]`
(`scalar_le`). The margin is what lets the hypothesis be needed only in a region: just after a
first exit `u` is still below `b`.

`family_le` is the version for several functions at once, each allowed to use all the margins
`u j ≤ b j` (mutual assume-guarantee, as in DynaCert 1's `Compose.assume_guarantee`): this is
what a combinator over several certificates (the compose method) uses.

The storage versions (`Storage.invariant`, `Storage.invariant_family`) take the usual
dissipation form `V̇ ≤ -α V + β` with `β ≤ α c`, required only for almost every `τ` at which
the state is in a region `R` that contains the sublevel `{V ≤ b}`.
-/

namespace Dynacert.Sem

open MeasureTheory Set Matrix

/-! ### Scalar first-exit lemmas -/

/-- Local step: on `[a, t₁]`, starting at or below `c`, `u` cannot rise above `c` if `φ ≤ 0`
almost everywhere where `u > c`. -/
theorem le_of_integral_local {u φ : ℝ → ℝ} {a t₁ c : ℝ}
    (hcont : ContinuousOn u (Icc a t₁))
    (hu : ∀ s ∈ Icc a t₁, ∀ t ∈ Icc s t₁, u t - u s = ∫ τ in s..t, φ τ)
    (hφ : ∀ᵐ τ ∂(volume.restrict (Icc a t₁)), c < u τ → φ τ ≤ 0) (ha : u a ≤ c) :
    ∀ t ∈ Icc a t₁, u t ≤ c := by
  intro t₂ ht₂
  by_contra hlt'
  have hlt : c < u t₂ := not_le.mp hlt'
  set A : Set ℝ := Icc a t₂ ∩ u ⁻¹' Iic c with hA
  have hAc : IsClosed A :=
    (hcont.mono (Icc_subset_Icc_right ht₂.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have haA : a ∈ A := ⟨⟨le_rfl, ht₂.1⟩, ha⟩
  have hbdd : BddAbove A := ⟨t₂, fun s hs => hs.1.2⟩
  set s₀ := sSup A
  have hs₀ : s₀ ∈ A := hAc.csSup_mem ⟨a, haA⟩ hbdd
  have hs₀t : s₀ < t₂ := by
    refine lt_of_le_of_ne hs₀.1.2 fun h => ?_
    have := hs₀.2
    rw [h] at this
    exact absurd (show u t₂ ≤ c from this) (not_le.mpr hlt)
  -- above `s₀`, `u > c`
  have habove : ∀ τ ∈ Ioc s₀ t₂, c < u τ := by
    intro τ hτ
    by_contra h'
    have h : u τ ≤ c := not_lt.mp h'
    have : τ ∈ A := ⟨⟨hs₀.1.1.trans hτ.1.le, hτ.2⟩, h⟩
    exact absurd (le_csSup hbdd this) (not_le.mpr hτ.1)
  have hsub : Ioc s₀ t₂ ⊆ Icc a t₁ := fun τ hτ => ⟨hs₀.1.1.trans hτ.1.le, hτ.2.trans ht₂.2⟩
  have hneg : ∀ᵐ τ ∂(volume.restrict (Ioc s₀ t₂)), φ τ ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hφ,
      ae_restrict_mem measurableSet_Ioc] with τ h hτ
    exact h (habove τ hτ)
  have hint : ∫ τ in s₀..t₂, φ τ ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs₀t.le]
    exact integral_nonpos_of_ae hneg
  have heq := hu s₀ ⟨hs₀.1.1, hs₀.1.2.trans ht₂.2⟩ t₂ ⟨hs₀t.le, ht₂.2⟩
  have := hs₀.2
  simp only [mem_preimage, mem_Iic] at this
  linarith

/-- **First exit, several functions.** Each `φ i ≤ 0` is needed only while every `u j ≤ b j`
(and `u i > c i`); with margins `c i < b i` and `u i 0 ≤ c i`, every `u i ≤ c i` on `[0, T]`. -/
theorem family_le {ι : Type*} [Finite ι] {u φ : ι → ℝ → ℝ} {b c : ι → ℝ} {T : ℝ}
    (hcont : ∀ i, ContinuousOn (u i) (Icc 0 T))
    (hu : ∀ i, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, u i t - u i s = ∫ τ in s..t, φ i τ)
    (hcb : ∀ i, c i < b i)
    (hdiss : ∀ i, ∀ᵐ τ ∂(volume.restrict (Icc 0 T)),
      (∀ j, u j τ ≤ b j) → c i < u i τ → φ i τ ≤ 0)
    (h0 : ∀ i, u i 0 ≤ c i) :
    ∀ i, ∀ t ∈ Icc 0 T, u i t ≤ c i := by
  refine Compose.assume_guarantee hcont hcb fun τ hτ hass i => ?_
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ.2
  have hmem : ∀ᵐ σ ∂(volume.restrict (Icc 0 τ)), σ ∈ Ico 0 τ := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ico
  refine le_of_integral_local ((hcont i).mono hsub)
    (fun s hs t ht => hu i s (hsub hs) t ⟨ht.1, ht.2.trans hτ.2⟩) ?_ (h0 i)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hdiss i), hmem] with σ h hσ
  exact h fun j => hass j σ hσ

/-- **First exit, one function.** -/
theorem scalar_le {u φ : ℝ → ℝ} {b c T : ℝ}
    (hcont : ContinuousOn u (Icc 0 T))
    (hu : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc s T, u t - u s = ∫ τ in s..t, φ τ)
    (hcb : c < b)
    (hdiss : ∀ᵐ τ ∂(volume.restrict (Icc 0 T)), u τ ≤ b → c < u τ → φ τ ≤ 0)
    (h0 : u 0 ≤ c) :
    ∀ t ∈ Icc 0 T, u t ≤ c :=
  family_le (ι := Unit) (u := fun _ => u) (φ := fun _ => φ) (b := fun _ => b) (c := fun _ => c)
    (fun _ => hcont) (fun _ => hu) (fun _ => hcb)
    (fun _ => by filter_upwards [hdiss] with τ h hb using h (hb ())) (fun _ => h0) ()

/-- The dissipation form `φ ≤ -α u + β` with `α ≥ 0`, `β ≤ α c` gives `φ ≤ 0` where `u > c`. -/
theorem dissip_nonpos {α β c u φ : ℝ} (hα : 0 ≤ α) (hβ : β ≤ α * c) (hu : c < u)
    (hφ : φ ≤ -α * u + β) : φ ≤ 0 := by
  nlinarith [mul_le_mul_of_nonneg_left hu.le hα]

/-! ### Storage versions -/

namespace Storage

variable {n m k : ℕ} {M : ODE n m k} {p : Fin k → ℝ} {w : ℝ → Fin m → ℝ}
  {x : ℝ → Fin n → ℝ} {T : ℝ}

/-- **Regional invariance of a storage sublevel.** If `V̇ ≤ -α V + β` (with `β ≤ α c`) for
almost every `τ` at which `x τ` is in `R`, and `R` contains `{V ≤ b}` for some `b > c`, then a
solution that starts in `{V ≤ c}` stays there on `[0, T]`. -/
theorem invariant (S : Storage n) (hx : M.IsSolutionOn p w x T) {R : Set (Fin n → ℝ)}
    {α β b c : ℝ} (hα : 0 ≤ α) (hβ : β ≤ α * c) (hcb : c < b)
    (hR : ∀ y, S.V y ≤ b → y ∈ R)
    (hdiss : ∀ᵐ τ ∂(volume.restrict (Icc 0 T)),
      x τ ∈ R → S.rate (x τ) (M.rhs p (x τ) (w τ)) ≤ -α * S.V (x τ) + β)
    (h0 : S.V (x 0) ≤ c) :
    ∀ t ∈ Icc 0 T, S.V (x t) ≤ c :=
  scalar_le (S.continuousOn_V_comp hx.cont)
    (fun s hs t ht => S.V_sub hx hs.1 ht.1 ht.2) hcb
    (by filter_upwards [hdiss] with τ h hb hc using dissip_nonpos hα hβ hc (h (hR _ hb))) h0

/-- **Regional invariance, several storages.** Storage `i` dissipates while the state is in
`R i`, and `R i` contains the intersection of all the margin sublevels `{V j ≤ b j}`. Then all
levels `V i ≤ c i` hold together on `[0, T]`. -/
theorem invariant_family {ι : Type*} [Finite ι] (S : ι → Storage n)
    (hx : M.IsSolutionOn p w x T) {R : ι → Set (Fin n → ℝ)} {α β b c : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, β i ≤ α i * c i) (hcb : ∀ i, c i < b i)
    (hR : ∀ i y, (∀ j, (S j).V y ≤ b j) → y ∈ R i)
    (hdiss : ∀ i, ∀ᵐ τ ∂(volume.restrict (Icc 0 T)),
      x τ ∈ R i → (S i).rate (x τ) (M.rhs p (x τ) (w τ)) ≤ -α i * (S i).V (x τ) + β i)
    (h0 : ∀ i, (S i).V (x 0) ≤ c i) :
    ∀ i, ∀ t ∈ Icc 0 T, (S i).V (x t) ≤ c i :=
  family_le (u := fun i t => (S i).V (x t)) (fun i => (S i).continuousOn_V_comp hx.cont)
    (fun i s hs t ht => (S i).V_sub hx hs.1 ht.1 ht.2) hcb
    (fun i => by
      filter_upwards [hdiss i] with τ h hb hc using
        dissip_nonpos (hα i) (hβ i) hc (h (hR i _ hb))) h0

end Storage


/-- **Family invariance of quadratic storages with real data** (joint first exit), in the shape
used by `Dynacert.QC.family_invariant`: storages `Vᵢ(x) = (Lᵢx - cᵢ)ᵀ Pᵢ (Lᵢx - cᵢ)` that
dissipate, `V̇ᵢ ≤ -αᵢ Vᵢ + βᵢ` for almost every `t`, as long as every `Vⱼ ≤ ρ'ⱼ`, stay below
their levels `ρᵢ` on `[0, T]`. -/
theorem family_invariant {n m k s : ℕ} {M : ODE n m k} {p : Fin k → ℝ} {w : ℝ → Fin m → ℝ}
    {x : ℝ → Fin n → ℝ} {T : ℝ} (hs : M.IsSolutionOn p w x T)
    {N : Fin s → ℕ} (Lm : ∀ i, Matrix (Fin (N i)) (Fin n) ℝ) (c : ∀ i, Fin (N i) → ℝ)
    (Pm : ∀ i, Matrix (Fin (N i)) (Fin (N i)) ℝ) (α β ρ ρ' : Fin s → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, β i ≤ α i * ρ i) (hρ : ∀ i, ρ i < ρ' i)
    (h0 : ∀ i, Dynacert.quad (Pm i) (Lm i *ᵥ x 0 - c i) ≤ ρ i)
    (hdiss : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (∀ j, Dynacert.quad (Pm j) (Lm j *ᵥ x t - c j) ≤ ρ' j) →
      ∀ i, Dynacert.Linear.quadDeriv (Pm i) (Lm i *ᵥ x t - c i) (Lm i *ᵥ M.rhs p (x t) (w t)) ≤
        -α i * Dynacert.quad (Pm i) (Lm i *ᵥ x t - c i) + β i) :
    ∀ t ∈ Icc 0 T, ∀ i, Dynacert.quad (Pm i) (Lm i *ᵥ x t - c i) ≤ ρ i := by
  let S : Fin s → RStorage n := fun i => ⟨N i, Lm i, Pm i, c i⟩
  have key := family_le (u := fun i t => (S i).V (x t))
    (φ := fun i τ => (S i).rate (x τ) (M.rhs p (x τ) (w τ))) (b := ρ') (c := ρ)
    (fun i => (S i).continuous_V.comp_continuousOn hs.cont)
    (fun i s' hs' t ht => (S i).V_sub hs hs'.1 ht.1 ht.2) hρ
    (fun i => by
      filter_upwards [hdiss] with τ h hb hc using
        dissip_nonpos (hα i).le (hβ i) hc (h hb i)) h0
  exact fun t ht i => key i t ht

end Dynacert.Sem
