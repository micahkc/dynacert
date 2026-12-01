-- STATEMENTS PUBLISHED
import Dynacert.QC.Sound
import Dynacert.Sector.Atoms

/-!
# Atom lemmas: the quadratic-constraint facts a link proves

The `normal` obligation of a link asks for `D.Holds z ω` (every constraint `0 ≤ ζᵀ Mⱼ ζ`)
and for peak bounds `|ωⱼ| ≤ δⱼ` on the charged components, on the region. A generated link
discharges these with the lemmas below, applied to the residuals it chose; every numeric side
condition is a rational inequality or an `Expr.range` evaluation, closed by `decide`.

Boxes come from the storages (`Storage.inBox_of_block`, R2's `Sem.Storage.BoxCert`) and are
combined with `mergeBox`. Enclosures of expressions are R2's `Sem.Expr.range` (rational
interval arithmetic over the expression tree: products, squares, polynomials).

| Residual `ωⱼ` | Constraint | Lemma |
|---|---|---|
| `δ · (q ⬝ ζ)`, `δ ∈ [ℓ, u]` | sector `qcSector q j ℓ u` | `qcSector_of_gain` |
| `e · (q ⬝ ζ)`, `e` an `Expr` (products, squares, polynomials) | sector, `ℓ, u` from `e.range` | `qcSector_of_range` |
| `(√a - 1) · (q ⬝ ζ)` (unit-quaternion chart `√(1 - Σx²)`) | sector, `[(ℓₐ-1)/(1+ℓₐ), (uₐ-1)/2]` | `qcSector_of_sqrt` |
| `sin θ - θ`, `θ = q ⬝ ζ`, `\|θ\| ≤ a` | sector `[-a²/6, 0]` in `θ` | `qcSector_of_sin` |
| any bounded `e` | peak bound `\|e\| ≤ d` | `abs_eval_le`, `abs_sqrt_sub_one_le`, `abs_cos_sub_one_le'` |
| norm bound `Σ b ω² ≤ Σ a z²` | diagonal `qcDiag a b` | `Normal.qcDiag_nonneg` (v1) |
| disturbance `ωⱼ = w_i` | peak bound from `P.peak` | `peak_le` |
-/

namespace Dynacert.QC

open Matrix Set Dynacert Dynacert.Linear Dynacert.Sector Dynacert.Normal Dynacert.Sem

variable {n m k g : ℕ}

/-! ### Boxes -/

/-- Entrywise combination of two boxes: the first known enclosure wins. -/
def mergeBox (a b : List Iv) : List Iv :=
  (List.range (max a.length b.length)).map fun i =>
    match a.getD i none with
    | some I => some I
    | none => b.getD i none

theorem inBox_mergeBox {a b : List Iv} {N : ℕ} {x : Fin N → ℝ} (ha : InBox a x)
    (hb : InBox b x) : InBox (mergeBox a b) x := by
  intro i
  unfold mergeBox
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < max a.length b.length
  · rw [List.getElem?_range hi]
    simp only [Option.map_some, Option.getD_some]
    have hai := ha i
    split
    · rename_i I h; rw [h] at hai; exact hai
    · exact hb i
  · rw [List.getElem?_eq_none (by simpa using hi)]
    trivial

/-- A box certified on one block of a storage holds wherever the storage is below `c`. -/
theorem Storage.inBox_of_block (S : Storage n) {b : Fin S.nb} {c : ℚ}
    (C : (S.B b).sto.BoxCert c) {x : Fin n → ℝ} (hx : S.V x ≤ c) : InBox C.box x :=
  C.inBox ((S.block_le b x).trans hx)

/-- The empty box (every entry unbounded). -/
theorem inBox_nil {N : ℕ} (x : Fin N → ℝ) : InBox [] x := fun _ => trivial

/-! ### Enclosures -/

variable {bx bw bp : List Iv} {p : Fin k → ℝ} {x : Fin n → ℝ} {w : Fin m → ℝ}

theorem eval_mem (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {e : Expr}
    {lo hi : ℚ} (h : e.range bx bw bp = some (lo, hi)) :
    (lo : ℝ) ≤ e.eval p x w ∧ e.eval p x w ≤ hi := by
  have := Expr.mem_range hx hw hp e (w := w)
  rw [h] at this
  exact this

/-- A bounded expression. Side conditions `-d ≤ lo`, `hi ≤ d` are `decide`. -/
theorem abs_eval_le (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {e : Expr}
    {lo hi d : ℚ} (h : e.range bx bw bp = some (lo, hi)) (h1 : -d ≤ lo) (h2 : hi ≤ d) :
    |e.eval p x w| ≤ d := by
  obtain ⟨a, b⟩ := eval_mem hx hw hp h
  have h1' : ((-d : ℚ) : ℝ) ≤ lo := Rat.cast_le.mpr h1
  have h2' : (hi : ℝ) ≤ d := Rat.cast_le.mpr h2
  push_cast at h1'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Peak-bounded disturbance channels. -/
theorem peak_le {P : Problem n m k g} {wv : Fin m → ℝ} (h : InputsAt P wv) {j : ℕ} {b : ℚ}
    (hj : (j, b) ∈ P.peak) : |get wv j| ≤ b :=
  h.1 _ hj

/-- The input box of a problem's peak bounds is an input box at every admissible input value
(entry `j` is `[-b, b]` for the first `(j, b)` in `P.peak`). -/
def peakBox (P : Problem n m k g) : List Iv :=
  (List.range m).map fun j => (P.peak.find? (fun jb => jb.1 == j)).map fun jb => (-jb.2, jb.2)

theorem inBox_peakBox {P : Problem n m k g} {wv : Fin m → ℝ} (h : InputsAt P wv) :
    InBox (peakBox P) wv := by
  intro j
  unfold peakBox
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hj : j < m
  · rw [List.getElem?_range hj]
    simp only [Option.map_some, Option.getD_some]
    rcases hf : P.peak.find? (fun jb => jb.1 == j) with _ | jb
    · rw [hf]; trivial
    · rw [hf]
      have hmem := List.mem_of_find?_eq_some hf
      have hj' : jb.1 = j := by simpa using List.find?_some hf
      have := h.1 jb hmem
      rw [hj'] at this
      simp only [Option.map_some, Iv.mem_some]
      push_cast
      exact abs_le.mp this
  · rw [List.getElem?_eq_none (by simpa using hj)]
    trivial

/-! ### Sector constraints -/

variable {N r : ℕ}

/-- **Sector from a gain.** `ωⱼ = δ · (q ⬝ ζ)` with `δ ∈ [ℓ, u]`. -/
theorem qcSector_of_gain {q : Fin N ⊕ Fin r → ℚ} {j : Fin r} {lo hi : ℚ} {z : Fin N → ℝ}
    {ω : Fin r → ℝ} {δ : ℝ} (hω : ω j = δ * (rv q ⬝ᵥ Sum.elim z ω)) (h1 : (lo : ℝ) ≤ δ)
    (h2 : δ ≤ hi) : 0 ≤ quad (toReal (qcSector q j lo hi)) (Sum.elim z ω) :=
  qcSector_nonneg ⟨δ, ⟨h1, h2⟩, hω⟩

/-- **Sector from an enclosed gain expression** (products of bounded states, squares,
polynomials). Side conditions `lo ≤ a`, `b ≤ hi` and the `range` value are `decide`. -/
theorem qcSector_of_range (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {e : Expr}
    {a b : ℚ} (hr : e.range bx bw bp = some (a, b)) {q : Fin N ⊕ Fin r → ℚ} {j : Fin r}
    {lo hi : ℚ} (ha : lo ≤ a) (hb : b ≤ hi) {z : Fin N → ℝ} {ω : Fin r → ℝ}
    (hω : ω j = e.eval p x w * (rv q ⬝ᵥ Sum.elim z ω)) :
    0 ≤ quad (toReal (qcSector q j lo hi)) (Sum.elim z ω) := by
  obtain ⟨h1, h2⟩ := eval_mem hx hw hp hr
  exact qcSector_of_gain hω ((Rat.cast_le.mpr ha).trans h1) (h2.trans (Rat.cast_le.mpr hb))

/-! ### The unit-quaternion chart `q₀ = √a`, `a = 1 - Σ x²` -/

/-- `√u - 1 ∈ [(ℓ - 1)/(1 + ℓ), (u₁ - 1)/2]` for `u ∈ [ℓ, u₁]`, `ℓ ≥ 0` (AM–GM at `1`). For
`ℓ = 1 - X` the lower end is `-X/(2 - X)`, DynaCert 1's bound. -/
theorem sqrt_sub_one_mem {u lo hi : ℝ} (h1 : lo ≤ u) (h2 : u ≤ hi) (hlo : 0 ≤ lo) :
    (lo - 1) / (1 + lo) ≤ √u - 1 ∧ √u - 1 ≤ (hi - 1) / 2 := by
  have hu : 0 ≤ u := hlo.trans h1
  have hs := Real.sq_sqrt hu
  have hs0 := Real.sqrt_nonneg u
  constructor
  · -- `√u ≥ 2u/(1+u) ≥ 2lo/(1+lo)`
    have key : 2 * u ≤ √u * (1 + u) := by nlinarith [sq_nonneg (√u - 1)]
    rw [div_le_iff₀ (by linarith)]
    have : 2 * lo * (1 + u) ≤ 2 * u * (1 + lo) := by nlinarith
    nlinarith
  · nlinarith [sq_nonneg (√u - 1)]

theorem sqrt_sub_one_range (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {a : Expr}
    {lo hi A B : ℚ} (hr : a.range bx bw bp = some (lo, hi)) (hlo : 0 ≤ lo)
    (hA : A ≤ (lo - 1) / (1 + lo)) (hB : (hi - 1) / 2 ≤ B) :
    (A : ℝ) ≤ √(a.eval p x w) - 1 ∧ √(a.eval p x w) - 1 ≤ B := by
  obtain ⟨h1, h2⟩ := eval_mem hx hw hp hr
  obtain ⟨k1, k2⟩ := sqrt_sub_one_mem h1 h2 (Rat.cast_nonneg.mpr hlo)
  have hA' : (A : ℝ) ≤ ((lo - 1) / (1 + lo) : ℚ) := Rat.cast_le.mpr hA
  have hB' : (((hi - 1) / 2 : ℚ) : ℝ) ≤ B := Rat.cast_le.mpr hB
  push_cast at hA' hB'
  exact ⟨hA'.trans k1, k2.trans hB'⟩

/-- **Sector from the quaternion chart.** `ωⱼ = (√a - 1)(q ⬝ ζ)`. -/
theorem qcSector_of_sqrt (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {a : Expr}
    {la ha : ℚ} (hr : a.range bx bw bp = some (la, ha)) (hla : 0 ≤ la)
    {q : Fin N ⊕ Fin r → ℚ} {j : Fin r} {lo hi : ℚ} (hlo : lo ≤ (la - 1) / (1 + la))
    (hhi : (ha - 1) / 2 ≤ hi) {z : Fin N → ℝ} {ω : Fin r → ℝ}
    (hω : ω j = (√(a.eval p x w) - 1) * (rv q ⬝ᵥ Sum.elim z ω)) :
    0 ≤ quad (toReal (qcSector q j lo hi)) (Sum.elim z ω) := by
  obtain ⟨h1, h2⟩ := sqrt_sub_one_range hx hw hp hr hla hlo hhi
  exact qcSector_of_gain hω h1 h2

/-- `|√a - 1| ≤ d` (a bounded channel). -/
theorem abs_sqrt_sub_one_le (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {a : Expr}
    {la ha d : ℚ} (hr : a.range bx bw bp = some (la, ha)) (hla : 0 ≤ la)
    (h1 : -d ≤ (la - 1) / (1 + la)) (h2 : (ha - 1) / 2 ≤ d) :
    |√(a.eval p x w) - 1| ≤ d := by
  obtain ⟨k1, k2⟩ := sqrt_sub_one_range hx hw hp hr hla h1 h2
  push_cast at k1
  exact abs_le.mpr ⟨k1, k2⟩

/-- `|√a| ≤ d`. -/
theorem abs_sqrt_le (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {a : Expr}
    {la ha d : ℚ} (hr : a.range bx bw bp = some (la, ha)) (hla : 0 ≤ la) (h2 : (ha + 1) / 2 ≤ d) :
    |√(a.eval p x w)| ≤ d := by
  obtain ⟨-, k2⟩ := sqrt_sub_one_range hx hw hp hr hla le_rfl (B := (ha + 1) / 2 - 1)
    (by ring_nf; exact le_rfl)
  have h2' : (((ha + 1) / 2 : ℚ) : ℝ) ≤ d := Rat.cast_le.mpr h2
  push_cast at k2 h2'
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  linarith

/-! ### sin and cos -/

/-- `|θ| ≤ a` from an enclosure of `θ`. -/
theorem abs_le_of_range (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) {θ : Expr}
    {lo hi a : ℚ} (hr : θ.range bx bw bp = some (lo, hi)) (h1 : -a ≤ lo) (h2 : hi ≤ a) :
    |θ.eval p x w| ≤ a := abs_eval_le hx hw hp hr h1 h2

/-- **Sector from `sin θ - θ`** in the linear form `θ = q ⬝ ζ`, on `|θ| ≤ a`. -/
theorem qcSector_of_sin {θ : ℝ} {a : ℚ} (hθ : |θ| ≤ a) {q : Fin N ⊕ Fin r → ℚ} {j : Fin r}
    {lo hi : ℚ} (hlo : lo ≤ -(a ^ 2 / 6)) (hhi : 0 ≤ hi) {z : Fin N → ℝ} {ω : Fin r → ℝ}
    (hq : rv q ⬝ᵥ Sum.elim z ω = θ) (hω : ω j = Real.sin θ - θ) :
    0 ≤ quad (toReal (qcSector q j lo hi)) (Sum.elim z ω) := by
  have hlo' : ((lo : ℚ) : ℝ) ≤ -((a : ℝ) ^ 2 / 6) := by
    have := Rat.cast_le (K := ℝ) |>.mpr hlo; push_cast at this; exact this
  obtain ⟨δ, hδ, he⟩ := sin_sub_self_gain hθ hlo' (Rat.cast_nonneg.mpr hhi)
  exact qcSector_of_gain (δ := δ) (by rw [hω, he, hq]) hδ.1 hδ.2

/-- `|cos θ - 1| ≤ d` on `|θ| ≤ a` with `a²/2 ≤ d`. -/
theorem abs_cos_sub_one_le' {θ : ℝ} {a d : ℚ} (hθ : |θ| ≤ a) (hd : a ^ 2 / 2 ≤ d) :
    |Real.cos θ - 1| ≤ d := by
  have := abs_cos_sub_one_le hθ
  have hd' : (((a ^ 2 / 2 : ℚ)) : ℝ) ≤ d := Rat.cast_le.mpr hd
  push_cast at hd'
  linarith

/-- `|sin θ| ≤ a` on `|θ| ≤ a`. -/
theorem abs_sin_le' {θ : ℝ} {a : ℚ} (hθ : |θ| ≤ a) : |Real.sin θ| ≤ a :=
  abs_sin_le_of hθ

end Dynacert.QC

namespace Dynacert.QC

open Dynacert.Sem

variable {n m k : ℕ}

/-! ### Guarantees and boxes read on a storage member -/

/-- A guarantee from a `LinBound` on one block of a member storage, on `{V ≤ c}`. -/
theorem Storage.guar_of_block (S : Storage n) {b : Fin S.nb} {c bd d L : ℚ} {v : Fin n → ℚ}
    (B : ((S.B b).sto).LinBound c v bd) {e : Expr} (he : e.lin n = some (v, d)) {κ : Kind}
    (hok : Sem.Storage.LinOk κ bd (B.q ⬝ᵥ (S.B b).sto.z + d) L) (p : Fin k → ℝ) {x : Fin n → ℝ}
    (w : Fin m → ℝ) (hx : S.V x ≤ c) : κ.Holds L (e.eval p x w) :=
  B.holds he hok p w ((S.block_le b x).trans hx)

end Dynacert.QC

namespace Dynacert.QC

open Dynacert.Sem

variable {n : ℕ}

/-- `|xᵢ| ≤ β` on a member's sublevel set, from a centred `LinBound` on one of its blocks. -/
theorem Storage.abs_coord_le (S : Storage n) {b : Fin S.nb} {c β : ℚ} {i : Fin n}
    (B : ((S.B b).sto).LinBound c (Pi.single i 1) β) (hz : B.q ⬝ᵥ (S.B b).sto.z = 0)
    {x : Fin n → ℝ} (hx : S.V x ≤ c) : |x i| ≤ β := by
  have h := B.coord_mem ((S.block_le b x).trans hx)
  rw [hz] at h
  simp only [zero_sub, zero_add, Rat.cast_neg] at h
  exact abs_le.mpr h

/-- `|xᵢ| ≤ β` on a block's sublevel set. -/
theorem Block.abs_coord_le (Bk : Block n) {c β : ℚ} {i : Fin n}
    (B : Bk.sto.LinBound c (Pi.single i 1) β) (hz : B.q ⬝ᵥ Bk.sto.z = 0)
    {x : Fin n → ℝ} (hx : Bk.V x ≤ c) : |x i| ≤ β := by
  have h := B.coord_mem hx
  rw [hz] at h
  simp only [zero_sub, zero_add, Rat.cast_neg] at h
  exact abs_le.mpr h

end Dynacert.QC
