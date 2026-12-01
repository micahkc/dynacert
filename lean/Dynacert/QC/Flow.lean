-- STATEMENTS PUBLISHED
import Dynacert.Sem.Spec
import Dynacert.Linear.LTI

/-!
# Pointwise input assumptions

The analytic step of the QC methods (joint first exit for sums of quadratic storages) is
`Dynacert.QC.members_invariant` in `QC/Sound.lean`, proved from R2's storage identity
(`Sem.Storage.sum_V_sub`) and family first-exit lemma (`Sem.family_le`).

`inputsAt_ae` turns the almost-everywhere input assumptions of `Problem.InputsOk` into one
pointwise predicate `InputsAt` that holds at almost every instant.
-/

namespace Dynacert.QC

open Matrix Set MeasureTheory Dynacert Dynacert.Linear Dynacert.Sem

variable {n m k g : ℕ}

/-- The pointwise input assumptions of a problem at one input value: peak, range and ball
bounds (the parts of `InputsOk` that hold at almost every instant). -/
def InputsAt (P : Problem n m k g) (wv : Fin m → ℝ) : Prop :=
  (∀ jb ∈ P.peak, |get wv jb.1| ≤ jb.2) ∧
  (∀ jr ∈ P.range, (jr.2.1 : ℝ) ≤ get wv jr.1 ∧ get wv jr.1 ≤ jr.2.2) ∧
  (∀ Jr ∈ P.ball, ∑ j ∈ Jr.1.toFinset, get wv j ^ 2 ≤ (Jr.2 : ℝ) ^ 2)

/-- The input assumptions hold pointwise at almost every instant. -/
theorem inputsAt_ae {P : Problem n m k g} {w : ℝ → Fin m → ℝ} {T : ℝ} (h : P.InputsOk w T) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), InputsAt P (w t) := by
  obtain ⟨_, hpk, hrg, hbl, _⟩ := h
  have hpk' := (Set.Finite.eventually_all (List.finite_toSet P.peak)).2 hpk
  have hrg' := (Set.Finite.eventually_all (List.finite_toSet P.range)).2 hrg
  have hbl' := (Set.Finite.eventually_all (List.finite_toSet P.ball)).2 hbl
  filter_upwards [hpk', hrg', hbl'] with t h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Dynacert.QC
