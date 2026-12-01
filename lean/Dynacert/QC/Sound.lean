-- STATEMENTS PUBLISHED
import Dynacert.Normal.QC
import Dynacert.QC.Flow
import Dynacert.Sem.Invariance
import Dynacert.Sem.Domain

/-!
# QCCert on `Sem`: blocks, storages, the link, and the one soundness theorem

A certificate for a `Sem.Problem` is a finite family of **storages** `S i` plus a **link**.

* A `Block n` is one normal-form certificate (`Dynacert.Normal.QCCert`) in affine coordinates
  `z = L x - z₀`: on a region, `ż = (Σ λᵥ Aᵥ) z + B ω` with `λ` in the simplex, quadratic
  constraints `0 ≤ ζᵀ Mⱼ ζ` on `ζ = (z, ω)`, one LMI per vertex with a common `P`, and supply
  terms `σᵢ (rᵢ ⬝ ζ)²` for interface signals exchanged with other blocks. Its storage is
  `V(x) = zᵀ P z` (`Block.sto`, a `Sem.Storage`). It also carries peak bounds `δⱼ` on the
  components of `ω` that the LMI charges as energy (`γⱼ ≠ 0`), a PSD witness for `P`, and for
  each supply term the id `src i` of the interface signal it carries.
* A `Storage n` is a sum of blocks `V = Σ_b V_b` with a common rate `α`, a level `ρ` and an
  outer level `ρ' > ρ` (the margin), the energy budget `Σ γ δ² ≤ α ρ`, and the supply
  cancellation check: for every interface signal, the supply weights on it add up to `≤ 0`
  (sent with `-σ`, received with `ρ ≤ σ`; Proposition 1 of "Where to Tear").
* `Region S x := ∀ i, Vᵢ x ≤ ρ'ᵢ` (where the normal form must hold) and
  `Inner S x := ∀ i, Vᵢ x ≤ ρᵢ` (the certified invariant set, where domain and guarantees
  are read).

A `Link P S b` is what a generated certificate proves about its model:
- `init`: every admissible initial state has `Vᵢ(x₀) ≤ ρᵢ` (`InitCert` discharges it);
- `normal`: on the region, at every admissible parameter and pointwise-admissible input
  value, the right-hand side in every block's coordinates is that block's normal form, and
  the interface signals named by the supply terms agree across blocks (`Storage.Normal`);
- `dom`: on the invariant set, the model's domain holds;
- `guar`: on the invariant set, every guarantee holds with the certified bound `b j`.

`Link.claimWith : Link P S b → P.ClaimWith b` is the soundness theorem. Every QC method is an
instance (`Dynacert.QC.Methods`).
-/

namespace Dynacert.QC

open Matrix Set MeasureTheory Dynacert Dynacert.Linear Dynacert.Sector Dynacert.Normal

variable {n m k g : ℕ}

/-- A rational vector, cast to the reals. -/
abbrev rvec {N : ℕ} (v : Fin N → ℚ) : Fin N → ℝ := fun i => (v i : ℝ)

/-- Entries of a cast matrix–vector product (for unfolding normal-form equations). -/
theorem mulVec_toReal_apply {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℚ) (x : Fin b → ℝ)
    (i : Fin a) : (toReal M *ᵥ x) i = ∑ j, (M i j : ℝ) * x j := by
  simp [mulVec, dotProduct, toReal]

/-- Witnesses for a family of LMIs (one per vertex), so that every check is one closed
`decide +kernel` goal: `lmi := domWitnesses _ ![L₀, …] ![d₀, …] (by decide +kernel)
(by decide +kernel)`. -/
def domWitnesses {v : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Fin v → Matrix ι ι ℚ)
    (L : Fin v → Matrix ι ι ℚ) (d : Fin v → ι → ℚ) (hd : ∀ i j, 0 ≤ d i j)
    (hdom : ∀ i, DiagDom (M i - (L i)ᵀ * diagonal (d i) * L i)) : ∀ i, DomWitness (M i) :=
  fun i => ⟨L i, d i, hd i, hdom i⟩

/-- One normal-form certificate in affine coordinates. -/
structure Block (n : ℕ) where
  /-- Dimension of the coordinates `z`. -/
  N : ℕ
  /-- Number of non-linear signals `ω`. -/
  r : ℕ
  /-- Number of vertices of the polytope. -/
  v : ℕ
  /-- Number of quadratic constraints. -/
  c : ℕ
  /-- Number of supply terms (interface signals). -/
  ks : ℕ
  /-- Coordinates `z = L x - z₀`. -/
  L : Matrix (Fin N) (Fin n) ℚ
  z0 : Fin N → ℚ
  /-- The normal-form data: vertices `A`, input matrix `B`, constraints, `γ`, `σ`, `r`, `P`,
  `α`, `τ`. -/
  D : QCData N r v c ks
  /-- The checked LMIs (one per vertex, common `P`). -/
  C : QCCert D
  /-- `P ⪰ 0`. -/
  Ppsd : DomWitness D.P
  /-- Peak bounds on the charged components of `ω`. -/
  δ : Fin r → ℚ
  /-- The interface signal carried by each supply term. -/
  src : Fin ks → ℕ

namespace Block

variable (B : Block n)

/-- The block's storage as a `Sem.Storage`. -/
def sto : Sem.Storage n := ⟨B.N, B.L, B.D.P, B.z0⟩

/-- The coordinates `z = L x - z₀`. -/
noncomputable def z (x : Fin n → ℝ) : Fin B.N → ℝ := B.sto.coord x

/-- The storage `V x = zᵀ P z`. -/
noncomputable def V (x : Fin n → ℝ) : ℝ := B.sto.V x

theorem z_eq (x : Fin n → ℝ) : B.z x = toReal B.L *ᵥ x - rvec B.z0 := rfl

theorem V_eq (x : Fin n → ℝ) : B.V x = quad (toReal B.D.P) (B.z x) := rfl

theorem V_nonneg (x : Fin n → ℝ) : 0 ≤ B.V x := B.Ppsd.quad_nonneg _

/-- The normal form at vertex `i` for the vector field value `F` at state `x`, with residual
`ω` and interface signal values `y`: the equation, the quadratic constraints, the peak bounds,
and the values of the supply terms. -/
def Vertex (F x : Fin n → ℝ) (y : ℕ → ℝ) (i : Fin B.v) (ω : Fin B.r → ℝ) : Prop :=
  toReal B.L *ᵥ F = toReal (B.D.A i) *ᵥ B.z x + toReal B.D.B *ᵥ ω ∧
    B.D.Holds (B.z x) ω ∧ (∀ j, B.D.γ j ≠ 0 → |ω j| ≤ B.δ j) ∧
    ∀ l, rv (B.D.r l) ⬝ᵥ Sum.elim (B.z x) ω = y (B.src l)

/-- The normal form: some convex combination of the vertices and some residual `ω`. -/
def Normal (F x : Fin n → ℝ) (y : ℕ → ℝ) : Prop :=
  ∃ (wt : Fin B.v → ℝ) (ω : Fin B.r → ℝ), (∀ i, 0 ≤ wt i) ∧ ∑ i, wt i = 1 ∧
    toReal B.L *ᵥ F = (∑ i, wt i • toReal (B.D.A i)) *ᵥ B.z x + toReal B.D.B *ᵥ ω ∧
    B.D.Holds (B.z x) ω ∧ (∀ j, B.D.γ j ≠ 0 → |ω j| ≤ B.δ j) ∧
    ∀ l, rv (B.D.r l) ⬝ᵥ Sum.elim (B.z x) ω = y (B.src l)

/-- One vertex is a normal form (weight `1` on that vertex). -/
theorem normal_of_vertex {B : Block n} {F x : Fin n → ℝ} {y : ℕ → ℝ} {i : Fin B.v}
    {ω : Fin B.r → ℝ} (h : B.Vertex F x y i ω) : B.Normal F x y := by
  classical
  refine ⟨Pi.single i 1, ω, fun j => ?_, by simp, ?_, h.2.1, h.2.2.1, h.2.2.2⟩
  · by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · rw [h.1]
    congr 2
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

/-- The energy budget of the block, `Σ γⱼ δⱼ²`. -/
def budget : ℚ := ∑ j, B.D.γ j * (B.δ j * B.δ j)

/-- The dissipation inequality of one block on its normal form. -/
theorem rate_le {B : Block n} {F x : Fin n → ℝ} {y : ℕ → ℝ} (h : B.Normal F x y) :
    B.sto.rate x F ≤ -(B.D.α : ℝ) * B.V x + (B.budget : ℝ) +
      ∑ l, (B.D.σ l : ℝ) * (y (B.src l) * y (B.src l)) := by
  obtain ⟨wt, ω, hwt, hsum, heq, hH, hδ, hy⟩ := h
  have hs := B.C.supply wt hwt hsum (B.z x) ω hH
  rw [← heq] at hs
  have he : B.D.energy ω ≤ (B.budget : ℝ) := Sector.energy_le B.C.hγ hδ
  have hc : B.D.coupling (B.z x) ω = ∑ l, (B.D.σ l : ℝ) * (y (B.src l) * y (B.src l)) := by
    unfold QCData.coupling
    exact Finset.sum_congr rfl fun l _ => by rw [hy l]
  change quadDeriv _ _ _ ≤ _
  rw [hc] at hs
  have hV : quad (toReal B.D.P) (B.z x) = B.V x := rfl
  rw [hV] at hs
  exact hs.trans (by linarith)

end Block

/-- One storage: a sum of blocks with a common rate, a level and an outer level. -/
structure Storage (n : ℕ) where
  nb : ℕ
  B : Fin nb → Block n
  α : ℚ
  hα : ∀ b, (B b).D.α = α
  α_pos : 0 < α
  /-- Interface signal ids are `< Q`. -/
  Q : ℕ
  src_lt : ∀ b, ∀ l, (B b).src l < Q
  /-- Supply cancellation: the weights on every interface signal add up to `≤ 0`. -/
  σ_ok : ∀ a : Fin Q, ∑ b, ∑ l, (if (B b).src l = a.val then (B b).D.σ l else 0) ≤ 0
  level : ℚ
  outer : ℚ
  level_lt : level < outer
  budget : ∑ b, (B b).budget ≤ α * level

namespace Storage

variable (S : Storage n)

/-- The storage `V = Σ_b V_b`. -/
noncomputable def V (x : Fin n → ℝ) : ℝ := ∑ b, (S.B b).V x

/-- The normal form of every block, with common interface signal values. -/
def Normal (F x : Fin n → ℝ) : Prop := ∃ y : ℕ → ℝ, ∀ b, (S.B b).Normal F x y

/-- A block's storage is at most the sum. -/
theorem block_le (b : Fin S.nb) (x : Fin n → ℝ) : (S.B b).V x ≤ S.V x :=
  Finset.single_le_sum (f := fun b => (S.B b).V x) (fun b _ => (S.B b).V_nonneg x)
    (Finset.mem_univ b)

theorem coupling_nonpos (y : ℕ → ℝ) :
    ∑ b, ∑ l, ((S.B b).D.σ l : ℝ) * (y ((S.B b).src l) * y ((S.B b).src l)) ≤ 0 := by
  have hexp : ∀ b l, ((S.B b).D.σ l : ℝ) * (y ((S.B b).src l) * y ((S.B b).src l)) =
      ∑ a : Fin S.Q, (((if (S.B b).src l = a.val then (S.B b).D.σ l else 0 : ℚ) : ℝ) *
        (y a.val * y a.val)) := by
    intro b l
    rw [Finset.sum_eq_single ⟨(S.B b).src l, S.src_lt b l⟩]
    · simp
    · intro a _ ha
      have : (S.B b).src l ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [this]
    · simp
  simp_rw [hexp]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_nonpos fun a _ => ?_
  have h1 : ∑ b, ∑ l, ((if (S.B b).src l = a.val then (S.B b).D.σ l else 0 : ℚ) : ℝ) *
      (y a.val * y a.val) =
      ((∑ b, ∑ l, (if (S.B b).src l = a.val then (S.B b).D.σ l else 0) : ℚ) : ℝ) *
        (y a.val * y a.val) := by
    push_cast [Finset.sum_mul]; rfl
  rw [h1]
  exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast S.σ_ok a) (mul_self_nonneg _)

/-- The dissipation inequality of the sum on its normal form. -/
theorem rate_le {S : Storage n} {F x : Fin n → ℝ} (h : S.Normal F x) :
    ∑ b, (S.B b).sto.rate x F ≤ -(S.α : ℝ) * S.V x + ((∑ b, (S.B b).budget : ℚ) : ℝ) := by
  obtain ⟨y, hy⟩ := h
  have hb := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => Block.rate_le (hy b)
  have hc := S.coupling_nonpos y
  simp only [S.hα, Finset.sum_add_distrib] at hb
  rw [← Finset.mul_sum] at hb
  push_cast
  unfold V
  linarith

end Storage

/-- The region of a family of storages: every storage below its outer level. -/
def Region {s : ℕ} (S : Fin s → Storage n) (x : Fin n → ℝ) : Prop :=
  ∀ i, (S i).V x ≤ (S i).outer

/-- The certified invariant set: every storage below its level. -/
def Inner {s : ℕ} (S : Fin s → Storage n) (x : Fin n → ℝ) : Prop :=
  ∀ i, (S i).V x ≤ (S i).level

theorem Inner.region {s : ℕ} {S : Fin s → Storage n} {x : Fin n → ℝ} (h : Inner S x) :
    Region S x := fun i => (h i).trans (Rat.cast_le.mpr (S i).level_lt.le)

/-- **Joint first exit for sums of quadratic storages** (from R2's storage identity and
family first-exit lemma). -/
theorem members_invariant {s : ℕ} {M : Sem.ODE n m k} {p : Fin k → ℝ} {w : ℝ → Fin m → ℝ}
    {x : ℝ → Fin n → ℝ} {T : ℝ} (hx : M.IsSolutionOn p w x T) (S : Fin s → Storage n)
    (hdiss : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), Region S (x t) →
      ∀ i, (S i).Normal (M.rhs p (x t) (w t)) (x t))
    (h0 : Inner S (x 0)) :
    ∀ t ∈ Icc 0 T, Inner S (x t) := by
  have key := Sem.family_le (u := fun i t => (S i).V (x t))
    (φ := fun i t => ∑ b, ((S i).B b).sto.rate (x t) (M.rhs p (x t) (w t)))
    (b := fun i => ((S i).outer : ℝ)) (c := fun i => ((S i).level : ℝ))
    (fun i => continuousOn_finset_sum _ fun b _ => ((S i).B b).sto.continuousOn_V_comp hx.cont)
    (fun i s hs t ht => Sem.Storage.sum_V_sub (fun b => ((S i).B b).sto) hx hs.1 ht.1 ht.2)
    (fun i => Rat.cast_lt.mpr (S i).level_lt) ?_ h0
  · exact fun t ht i => key i t ht
  · intro i
    filter_upwards [hdiss] with t h hreg hc
    have hr := Storage.rate_le (h hreg i)
    have hα : (0 : ℝ) ≤ (S i).α := Rat.cast_nonneg.mpr (S i).α_pos.le
    exact Sem.dissip_nonpos hα (by rw [← Rat.cast_mul]; exact Rat.cast_le.mpr (S i).budget) hc hr

/-- **The link**: what a generated certificate proves about its model. -/
structure Link (P : Sem.Problem n m k g) {s : ℕ} (S : Fin s → Storage n) (b : Fin g → ℚ) :
    Prop where
  init : ∀ p x₀, P.ParamsOk p → P.InitOk x₀ → Inner S x₀
  normal : ∀ p x wv, P.ParamsOk p → InputsAt P wv → Region S x →
    ∀ i, (S i).Normal (P.model.rhs p x wv) x
  dom : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Inner S x → P.model.Dom p x wv
  guar : ∀ p x (wv : Fin m → ℝ), P.ParamsOk p → Inner S x →
    ∀ j, (P.guar j).kind.Holds (b j) ((P.guar j).e.eval p x wv)

/-- **Soundness of QCCert on `Sem`.** A link for a family of checked storages proves the
claim with the certified bounds, including the domain conclusion. -/
theorem Link.claimWith {P : Sem.Problem n m k g} {s : ℕ} {S : Fin s → Storage n}
    {b : Fin g → ℚ} (h : Link P S b) : P.ClaimWith b := by
  intro T p w x _ hp hw hx hs
  have key := members_invariant hs S ?_ (h.init p (x 0) hp hx)
  · intro t ht
    exact ⟨h.dom p (x t) (w t) hp (key t ht), h.guar p (x t) (w t) hp (key t ht)⟩
  · filter_upwards [inputsAt_ae hw] with t hin hreg
    exact h.normal p (x t) (w t) hp hin hreg

/-! ### Decidability of the final bound check -/

instance (κ : Sem.Kind) (b L : ℚ) : Decidable (Sem.Kind.Within κ b L) := by
  cases κ <;> unfold Sem.Kind.Within <;> infer_instance

/-- The claim at the spec's limits from certified bounds within them (`decide`). -/
theorem claim_of_link {P : Sem.Problem n m k g} {s : ℕ} {S : Fin s → Storage n}
    {b : Fin g → ℚ} (hb : ∀ i, Sem.Kind.Within (P.guar i).kind (b i) (P.guar i).limit)
    (h : Link P S b) : P.Claim :=
  P.claim_of_claimWith hb h.claimWith

end Dynacert.QC
