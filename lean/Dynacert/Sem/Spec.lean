import Dynacert.Sem.Model

/-!
# R1: the meaning of the spec blocks, and the claim

A generated `Spec.lean` contains one `Problem`: the plant as an `ODE` plus one entry for each
`DynaCert.Assume.*` and `DynaCert.Guarantee.*` block in the spec model. Its `Claim` is the
theorem a certificate has to prove. The table below gives each block's meaning (the "semantics
table" of the specification). Indices refer to the plant's states `x`, inputs `w` and
parameters `p`.

| Block | Field | Meaning on `[0, T]` |
|---|---|---|
| `Assume.Interval` | `params l = (lo, hi)` | the constant parameter satisfies `lo ≤ p l ≤ hi`; a parameter fixed by the plant has `lo = hi` |
| `Assume.VaryingInterval` | `range` | `lo ≤ w j t ≤ hi` for almost every `t` |
| `Assume.Box` | `init i = some (lo, hi)` | `lo ≤ x i 0 ≤ hi`; a `fixed = true` start value has `lo = hi` |
| `Assume.PeakBounded` | `peak` | `abs (w j t) ≤ b` for almost every `t` |
| `Assume.BallBounded` | `ball` | `∑ j ∈ J, (w j t)² ≤ r²` for almost every `t` |
| `Assume.Reference` | `ref` | the inputs `j₀ … j_d` are a signal and its derivatives: for `k < d`, `w jₖ₊₁` is integrable and `w jₖ t = w jₖ 0 + ∫₀ᵗ w jₖ₊₁`, and `w jₖ 0 = sₖ` where a start value is given |
| `Assume.ReferenceEnvelope` | `peak` | `abs (w jₖ t) ≤ bₖ` almost everywhere, one entry per bounded derivative |
| `Guarantee.Bound` | `guar i`, `.bound` | `abs (e (x t)) ≤ L` for every `t` |
| `Guarantee.Upper` | `.upper` | `e (x t) ≤ L` for every `t` |
| `Guarantee.Lower` | `.lower` | `L ≤ e (x t)` for every `t` |

All inputs are measurable on `[0, T]` (decision 3, L∞ disturbances). The claim also states
that solutions stay inside the model's domain, so a `√` never reaches a zero or negative
argument (decision of 2026-11-18). The claim quantifies over every horizon `T` (no
`horizon`) or every `T ≤ horizon`.

This file is part of the trusted claim.
-/

namespace Dynacert.Sem

open MeasureTheory Set

/-- The three guarantee forms. -/
inductive Kind where
  | bound
  | upper
  | lower
  deriving Repr, DecidableEq

/-- `v` meets bound `b` in form `κ`. -/
def Kind.Holds : Kind → ℚ → ℝ → Prop
  | .bound, b, v => |v| ≤ b
  | .upper, b, v => v ≤ b
  | .lower, b, v => (b : ℝ) ≤ v

/-- A bound within the limit in the guarantee's direction. -/
def Kind.Within : Kind → ℚ → ℚ → Prop
  | .bound, b, L => b ≤ L
  | .upper, b, L => b ≤ L
  | .lower, b, L => L ≤ b

theorem Kind.holds_mono {κ : Kind} {b L : ℚ} {v : ℝ} (h : Kind.Within κ b L)
    (hv : κ.Holds b v) : κ.Holds L v := by
  cases κ <;> simp only [Kind.Within, Kind.Holds] at h hv ⊢
  · exact hv.trans (by exact_mod_cast h)
  · exact hv.trans (by exact_mod_cast h)
  · exact (show (L : ℝ) ≤ b by exact_mod_cast h).trans hv

/-- One guarantee block: its expression in plant names, form and limit. -/
structure Guarantee where
  e : Expr
  kind : Kind
  limit : ℚ
  deriving Repr

/-- A plant together with its spec: `n` states, `m` inputs, `k` parameters, `g` guarantees. -/
structure Problem (n m k g : ℕ) where
  model : ODE n m k
  /-- Parameter ranges `(lo, hi)`; `lo = hi` for a fixed value. -/
  params : Fin k → ℚ × ℚ
  /-- Initial-state ranges; `none` for a state with no fixed start and no `Box`. -/
  init : Fin n → Option (ℚ × ℚ)
  /-- `PeakBounded` and `ReferenceEnvelope`: `(j, b)` means `abs (w j t) ≤ b` a.e. -/
  peak : List (ℕ × ℚ) := []
  /-- `VaryingInterval`: `(j, lo, hi)` means `lo ≤ w j t ≤ hi` a.e. -/
  range : List (ℕ × ℚ × ℚ) := []
  /-- `BallBounded`: `(J, r)` means `∑ j ∈ J, (w j t)² ≤ r²` a.e. -/
  ball : List (List ℕ × ℚ) := []
  /-- `Reference`: input indices `[j₀, …, j_d]` and start values for `j₀ … j_{d-1}`. -/
  ref : List (List ℕ × List (Option ℚ)) := []
  /-- The guarantees. -/
  guar : Fin g → Guarantee
  /-- `none`: every horizon; `some H`: horizons up to `H`. -/
  horizon : Option ℚ := none

namespace Problem

variable {n m k g : ℕ} (P : Problem n m k g)

/-- Almost every `t ∈ [0, T]`. -/
abbrev AE (T : ℝ) (q : ℝ → Prop) : Prop := ∀ᵐ t ∂(volume.restrict (Icc 0 T)), q t

def HorizonOk (T : ℝ) : Prop := ∀ H, P.horizon = some H → T ≤ H

def ParamsOk (p : Fin k → ℝ) : Prop := ∀ l, ((P.params l).1 : ℝ) ≤ p l ∧ p l ≤ (P.params l).2

def InitOk (x₀ : Fin n → ℝ) : Prop :=
  ∀ i lo hi, P.init i = some (lo, hi) → (lo : ℝ) ≤ x₀ i ∧ x₀ i ≤ hi

/-- `k`-th derivative chain of one `Reference` block. -/
def RefOk {m : ℕ} (w : ℝ → Fin m → ℝ) (T : ℝ) (js : List ℕ) (start : List (Option ℚ)) : Prop :=
  ∀ d, d + 1 < js.length →
    IntegrableOn (fun t => get (w t) js[d + 1]!) (Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, get (w t) js[d]! =
        get (w 0) js[d]! + ∫ s in (0)..t, get (w s) js[d + 1]!) ∧
    (∀ s : ℚ, start[d]? = some (some s) → get (w 0) js[d]! = s)

/-- Every input assumption. -/
def InputsOk (w : ℝ → Fin m → ℝ) (T : ℝ) : Prop :=
  (∀ j, AEStronglyMeasurable (fun t => w t j) (volume.restrict (Icc 0 T))) ∧
  (∀ jb ∈ P.peak, AE T fun t => |get (w t) jb.1| ≤ jb.2) ∧
  (∀ jr ∈ P.range, AE T fun t => (jr.2.1 : ℝ) ≤ get (w t) jr.1 ∧ get (w t) jr.1 ≤ jr.2.2) ∧
  (∀ Jr ∈ P.ball, AE T fun t => ∑ j ∈ Jr.1.toFinset, get (w t) j ^ 2 ≤ (Jr.2 : ℝ) ^ 2) ∧
  (∀ rs ∈ P.ref, RefOk w T rs.1 rs.2)

/-- **The claim with bounds `b`**: every solution, on every admissible horizon, under every
admissible parameter, input and initial state, stays in the model's domain and meets every
guarantee with bound `b i` in place of its limit. -/
def ClaimWith (b : Fin g → ℚ) : Prop :=
  ∀ (T : ℝ) (p : Fin k → ℝ) (w : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ),
    P.HorizonOk T → P.ParamsOk p → P.InputsOk w T → P.InitOk (x 0) →
    P.model.IsSolutionOn p w x T →
    ∀ t ∈ Icc 0 T, P.model.Dom p (x t) (w t) ∧
      ∀ i, (P.guar i).kind.Holds (b i) ((P.guar i).e.eval p (x t) (w t))

/-- **The claim**: `ClaimWith` at the spec's own limits. -/
def Claim : Prop := P.ClaimWith fun i => (P.guar i).limit

/-- Certified bounds within the limits prove the claim. -/
theorem claim_of_claimWith {b : Fin g → ℚ}
    (hb : ∀ i, Kind.Within (P.guar i).kind (b i) (P.guar i).limit)
    (h : P.ClaimWith b) : P.Claim := by
  intro T p w x hT hp hw hx hs t ht
  obtain ⟨hd, hg⟩ := h T p w x hT hp hw hx hs t ht
  exact ⟨hd, fun i => Kind.holds_mono (hb i) (hg i)⟩

end Problem

end Dynacert.Sem
