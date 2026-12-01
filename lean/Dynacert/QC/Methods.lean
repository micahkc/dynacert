-- STATEMENTS PUBLISHED
import Dynacert.QC.Sound

/-!
# The QC methods, each an instance of `Link.claimWith`

Every method supplies blocks (rational data plus kernel-checked LMIs) and proves the
per-model obligations of its link. The methods differ only in the shape of the data and of
the obligations:

| Method | Storages | Vertices | Constraints | Obligation `normal` | Theorem |
|---|---|---|---|---|---|
| `lmi` | 1 block | one used | none (`c = 0`) | `L f = A z + B ω`, `ω` peak-bounded | `lmi_sound` |
| `sector` | 1 block | one used | sector / diagonal QCs | as `lmi`, plus `0 ≤ ζᵀ Mⱼ ζ` | `sector_sound` |
| `polytopic` | 1 block | `v` | any | convex combination of vertices | `polytopic_sound` |
| `compose` | `s` members, each a sum of blocks | any | any | per block, on the joint region | `compose_sound` |

One-block methods read `normal` on `{V ≤ outer}` and `dom`/`guar` on `{V ≤ level}`; their
side conditions (`ks = 0`, `level < outer`, `budget ≤ α level`) are `decide +kernel`.
In `compose` every block treats the signals it reads from other subsystems as components of
its `ω` (peak-bounded on the joint region `Region S`) or as supply terms (cancelled across
blocks by `Storage.σ_ok`); the circular assume–guarantee is closed by the joint first-exit
argument `members_invariant` inside `Link.claimWith`.
-/

namespace Dynacert.QC

open Matrix Set Dynacert Dynacert.Linear Dynacert.Sector Dynacert.Normal Dynacert.Sem

variable {n m k g : ℕ}

/-! ### One block -/

/-- A one-block storage without supply terms. -/
def Storage.ofBlock (Bk : Block n) (hks : Bk.ks = 0) (level outer : ℚ) (hlt : level < outer)
    (hb : Bk.budget ≤ Bk.D.α * level) : Storage n where
  nb := 1
  B := ![Bk]
  α := Bk.D.α
  hα := fun b => by fin_cases b; rfl
  α_pos := Bk.C.hα
  Q := 0
  src_lt := fun b l => by
    fin_cases b
    exact absurd (lt_of_lt_of_eq l.isLt hks) (Nat.not_lt_zero _)
  σ_ok := fun a => a.elim0
  level := level
  outer := outer
  level_lt := hlt
  budget := by simpa using hb

theorem Storage.ofBlock_V {Bk : Block n} {hks : Bk.ks = 0} {level outer : ℚ} {hlt hb}
    (x : Fin n → ℝ) : (Storage.ofBlock Bk hks level outer hlt hb).V x = Bk.V x := by
  simp [Storage.ofBlock, Storage.V]

theorem region_ofBlock {Bk : Block n} {hks : Bk.ks = 0} {level outer : ℚ} {hlt hb}
    {x : Fin n → ℝ} :
    Region ![Storage.ofBlock Bk hks level outer hlt hb] x ↔ Bk.V x ≤ outer := by
  constructor
  · intro h; have := h 0; simpa [Storage.ofBlock_V] using this
  · intro h i; fin_cases i; simpa [Storage.ofBlock_V] using h

theorem inner_ofBlock {Bk : Block n} {hks : Bk.ks = 0} {level outer : ℚ} {hlt hb}
    {x : Fin n → ℝ} :
    Inner ![Storage.ofBlock Bk hks level outer hlt hb] x ↔ Bk.V x ≤ level := by
  constructor
  · intro h; have := h 0; simpa [Storage.ofBlock_V] using this
  · intro h i; fin_cases i; simpa [Storage.ofBlock_V] using h

/-- Obligations of a one-block polytopic certificate. -/
structure PolytopicLink (P : Problem n m k g) (Bk : Block n) (level outer : ℚ)
    (b : Fin g → ℚ) : Prop where
  init : ∀ p x₀, P.ParamsOk p → P.InitOk x₀ → Bk.V x₀ ≤ level
  normal : ∀ p x wv, P.ParamsOk p → InputsAt P wv → Bk.V x ≤ outer →
    ∃ (wt : Fin Bk.v → ℝ) (ω : Fin Bk.r → ℝ), (∀ i, 0 ≤ wt i) ∧ ∑ i, wt i = 1 ∧
      toReal Bk.L *ᵥ P.model.rhs p x wv =
        (∑ i, wt i • toReal (Bk.D.A i)) *ᵥ Bk.z x + toReal Bk.D.B *ᵥ ω ∧
      Bk.D.Holds (Bk.z x) ω ∧ ∀ j, Bk.D.γ j ≠ 0 → |ω j| ≤ Bk.δ j
  dom : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Bk.V x ≤ level → P.model.Dom p x wv
  guar : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Bk.V x ≤ level →
    ∀ j, (P.guar j).kind.Holds (b j) ((P.guar j).e.eval p x wv)

/-- Obligations of a one-block, one-vertex certificate with quadratic constraints
(`sector`). -/
structure SectorLink (P : Problem n m k g) (Bk : Block n) (level outer : ℚ)
    (b : Fin g → ℚ) : Prop where
  init : ∀ p x₀, P.ParamsOk p → P.InitOk x₀ → Bk.V x₀ ≤ level
  normal : ∀ p x wv, P.ParamsOk p → InputsAt P wv → Bk.V x ≤ outer →
    ∃ (i : Fin Bk.v) (ω : Fin Bk.r → ℝ),
      toReal Bk.L *ᵥ P.model.rhs p x wv = toReal (Bk.D.A i) *ᵥ Bk.z x + toReal Bk.D.B *ᵥ ω ∧
      Bk.D.Holds (Bk.z x) ω ∧ ∀ j, Bk.D.γ j ≠ 0 → |ω j| ≤ Bk.δ j
  dom : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Bk.V x ≤ level → P.model.Dom p x wv
  guar : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Bk.V x ≤ level →
    ∀ j, (P.guar j).kind.Holds (b j) ((P.guar j).e.eval p x wv)

/-- Obligations of a linear certificate (`lmi`): one vertex, no quadratic constraints. -/
structure LmiLink (P : Problem n m k g) (Bk : Block n) (level outer : ℚ)
    (b : Fin g → ℚ) : Prop where
  no_qc : Bk.c = 0
  init : ∀ p x₀, P.ParamsOk p → P.InitOk x₀ → Bk.V x₀ ≤ level
  normal : ∀ p x wv, P.ParamsOk p → InputsAt P wv → Bk.V x ≤ outer →
    ∃ (i : Fin Bk.v) (ω : Fin Bk.r → ℝ),
      toReal Bk.L *ᵥ P.model.rhs p x wv = toReal (Bk.D.A i) *ᵥ Bk.z x + toReal Bk.D.B *ᵥ ω ∧
      ∀ j, Bk.D.γ j ≠ 0 → |ω j| ≤ Bk.δ j
  dom : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Bk.V x ≤ level → P.model.Dom p x wv
  guar : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Bk.V x ≤ level →
    ∀ j, (P.guar j).kind.Holds (b j) ((P.guar j).e.eval p x wv)

/-- **`polytopic` soundness.** Side conditions (`decide`): no supply terms, margin, budget. -/
theorem polytopic_sound {P : Problem n m k g} {Bk : Block n} {level outer : ℚ}
    {b : Fin g → ℚ} (hks : Bk.ks = 0) (hlt : level < outer)
    (hb : Bk.budget ≤ Bk.D.α * level) (h : PolytopicLink P Bk level outer b) :
    P.ClaimWith b := by
  refine Link.claimWith (S := ![Storage.ofBlock Bk hks level outer hlt hb]) ⟨?_, ?_, ?_, ?_⟩
  · intro p x₀ hp hx; exact inner_ofBlock.2 (h.init p x₀ hp hx)
  · intro p x wv hp hw hr i
    fin_cases i
    obtain ⟨wt, ω, h1, h2, h3, h4, h5⟩ := h.normal p x wv hp hw (region_ofBlock.1 hr)
    refine ⟨fun _ => 0, fun b => ?_⟩
    fin_cases b
    exact ⟨wt, ω, h1, h2, h3, h4, h5,
      fun l => absurd (lt_of_lt_of_eq l.isLt hks) (Nat.not_lt_zero _)⟩
  · intro p x wv hp hr; exact h.dom p x wv hp (inner_ofBlock.1 hr)
  · intro p x wv hp hr; exact h.guar p x wv hp (inner_ofBlock.1 hr)

/-- **`sector` soundness.** -/
theorem sector_sound {P : Problem n m k g} {Bk : Block n} {level outer : ℚ}
    {b : Fin g → ℚ} (hks : Bk.ks = 0) (hlt : level < outer)
    (hb : Bk.budget ≤ Bk.D.α * level) (h : SectorLink P Bk level outer b) :
    P.ClaimWith b := by
  refine polytopic_sound hks hlt hb ⟨h.init, ?_, h.dom, h.guar⟩
  intro p x wv hp hw hr
  obtain ⟨i, ω, heq, hH, hδ⟩ := h.normal p x wv hp hw hr
  have hv : Bk.Vertex (P.model.rhs p x wv) x (fun _ => 0) i ω :=
    ⟨heq, hH, hδ, fun l => absurd (lt_of_lt_of_eq l.isLt hks) (Nat.not_lt_zero _)⟩
  obtain ⟨wt, ω', h1, h2, h3, h4, h5, -⟩ := Block.normal_of_vertex hv
  exact ⟨wt, ω', h1, h2, h3, h4, h5⟩

/-- With no constraints, `Holds` is vacuous. -/
theorem Block.holds_of_c_eq_zero {Bk : Block n} (hc : Bk.c = 0) (z : Fin Bk.N → ℝ)
    (ω : Fin Bk.r → ℝ) : Bk.D.Holds z ω :=
  fun j => absurd (lt_of_lt_of_eq j.isLt hc) (Nat.not_lt_zero _)

/-- **`lmi` soundness.** -/
theorem lmi_sound {P : Problem n m k g} {Bk : Block n} {level outer : ℚ}
    {b : Fin g → ℚ} (hks : Bk.ks = 0) (hlt : level < outer)
    (hb : Bk.budget ≤ Bk.D.α * level) (h : LmiLink P Bk level outer b) :
    P.ClaimWith b := by
  refine sector_sound hks hlt hb ⟨h.init, ?_, h.dom, h.guar⟩
  intro p x wv hp hw hr
  obtain ⟨i, ω, heq, hδ⟩ := h.normal p x wv hp hw hr
  exact ⟨i, ω, heq, Block.holds_of_c_eq_zero h.no_qc _ _, hδ⟩

/-! ### Several storages -/

/-- **`compose` soundness.** Subsystem storages on a cut of the state; each subsystem's
interface inputs are components of its `ω`, bounded on the joint region. -/
theorem compose_sound {P : Problem n m k g} {s : ℕ} {S : Fin s → Storage n} {b : Fin g → ℚ}
    (h : Link P S b) : P.ClaimWith b :=
  h.claimWith

end Dynacert.QC
