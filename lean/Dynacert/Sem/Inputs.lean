-- STATEMENTS PUBLISHED
import Dynacert.Sem.Spec

/-!
# R2 library: input assumptions, almost everywhere

`Problem.InputsOk` states each bound separately, almost everywhere. Certificates need all of
them at once at almost every instant, and on prefixes `[0, τ]` of the horizon. Finitely many
almost-everywhere statements hold together almost everywhere (`Filter.eventually_all_finite`).
-/

namespace Dynacert.Sem

open MeasureTheory Set

namespace Problem

variable {n m k g : ℕ} {P : Problem n m k g} {w : ℝ → Fin m → ℝ} {T : ℝ}

/-- Every peak bound at once, almost everywhere. -/
theorem InputsOk.ae_peak (h : P.InputsOk w T) :
    AE T fun t => ∀ jb ∈ P.peak, |get (w t) jb.1| ≤ jb.2 :=
  (Set.Finite.eventually_all (List.finite_toSet P.peak)).2 h.2.1

/-- Every range bound at once, almost everywhere. -/
theorem InputsOk.ae_range (h : P.InputsOk w T) :
    AE T fun t => ∀ jr ∈ P.range, (jr.2.1 : ℝ) ≤ get (w t) jr.1 ∧ get (w t) jr.1 ≤ jr.2.2 :=
  (Set.Finite.eventually_all (List.finite_toSet P.range)).2 h.2.2.1

/-- Every ball bound at once, almost everywhere. -/
theorem InputsOk.ae_ball (h : P.InputsOk w T) :
    AE T fun t => ∀ Jr ∈ P.ball, ∑ j ∈ Jr.1.toFinset, get (w t) j ^ 2 ≤ (Jr.2 : ℝ) ^ 2 :=
  (Set.Finite.eventually_all (List.finite_toSet P.ball)).2 h.2.2.2.1

/-- All bounded-input assumptions at once, almost everywhere. -/
theorem InputsOk.ae_all (h : P.InputsOk w T) :
    AE T fun t => (∀ jb ∈ P.peak, |get (w t) jb.1| ≤ jb.2) ∧
      (∀ jr ∈ P.range, (jr.2.1 : ℝ) ≤ get (w t) jr.1 ∧ get (w t) jr.1 ≤ jr.2.2) ∧
      (∀ Jr ∈ P.ball, ∑ j ∈ Jr.1.toFinset, get (w t) j ^ 2 ≤ (Jr.2 : ℝ) ^ 2) := by
  filter_upwards [h.ae_peak, h.ae_range, h.ae_ball] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- An almost-everywhere statement on `[0, T]` holds almost everywhere on `[0, τ]`. -/
theorem AE.mono {q : ℝ → Prop} (h : AE T q) {τ : ℝ} (hτ : τ ≤ T) : AE τ q :=
  ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ) h

/-- Input assumptions on `[0, T]` hold on every prefix `[0, τ]`. -/
theorem InputsOk.mono (h : P.InputsOk w T) {τ : ℝ} (hτ : τ ≤ T) : P.InputsOk w τ := by
  obtain ⟨hm, hpk, hrg, hbl, href⟩ := h
  refine ⟨fun j => (hm j).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hτ) le_rfl),
    fun jb hjb => AE.mono (hpk jb hjb) hτ, fun jr hjr => AE.mono (hrg jr hjr) hτ,
    fun Jr hJr => AE.mono (hbl Jr hJr) hτ, fun rs hrs d hd => ?_⟩
  obtain ⟨h0, h1, h2⟩ := href rs hrs d hd
  exact ⟨h0.mono_set (Icc_subset_Icc_right hτ), fun t ht => h1 t ⟨ht.1, ht.2.trans hτ⟩, h2⟩

end Problem

end Dynacert.Sem
