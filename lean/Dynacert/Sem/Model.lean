import Dynacert.Sem.Expr

/-!
# R2: models and their solutions

A model is an explicit ODE `ẋ = f(p, x, w)` with `n` states, `m` inputs and `k` parameters,
each `fᵢ` an `Expr`. Inputs are measurable signals, bounded only almost everywhere
(decision 3), so a solution is defined in integral form (Carathéodory): `x` is continuous on
`[0, T]`, `s ↦ f(p, x s, w s)` is integrable there, and

  `x t = x 0 + ∫₀ᵗ f(p, x s, w s) ds`   for every `t ∈ [0, T]`.

This is the same as an absolutely continuous `x` with `ẋ = f` almost everywhere, without
needing absolute continuity in the statement. Existence is outside the claim (decision 4):
the claim speaks about every solution that exists, on every horizon `T`.

This file is part of the trusted claim.
-/

namespace Dynacert.Sem

open MeasureTheory Set

/-- An explicit ODE over expression trees. -/
structure ODE (n m k : ℕ) where
  f : Fin n → Expr

namespace ODE

variable {n m k : ℕ} (M : ODE n m k)

/-- The right-hand side as a vector field. -/
noncomputable def rhs (p : Fin k → ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) : Fin n → ℝ :=
  fun i => (M.f i).eval p x w

/-- Every right-hand side is in its domain at `(p, x, w)`. -/
def Dom (p : Fin k → ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) : Prop :=
  ∀ i, (M.f i).Dom p x w

/-- `x` solves the model on `[0, T]` under parameters `p` and input `w`. -/
structure IsSolutionOn (p : Fin k → ℝ) (w : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (T : ℝ) :
    Prop where
  cont : ContinuousOn x (Icc 0 T)
  integrable : ∀ i, IntegrableOn (fun s => M.rhs p (x s) (w s) i) (Icc 0 T)
  integral : ∀ t ∈ Icc 0 T, ∀ i, x t i = x 0 i + ∫ s in (0)..t, M.rhs p (x s) (w s) i

end ODE

end Dynacert.Sem
