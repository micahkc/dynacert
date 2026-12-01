-- STATEMENTS PUBLISHED
import Dynacert.Sem.Output

/-!
# R2 library: staying in the model's domain

The claim requires `M.Dom p (x t) (w t)` at every `t`: every `√` argument positive, every
divisor nonzero. A certificate discharges this with one check on a box that contains its
invariant region:

1. a box `bx` for the states (from the storage level, e.g. via `Storage.BoxCert`) and a box
   for the parameters (`Problem.paramBox`, from the `Interval` assumptions);
2. `ODE.domOk bx bp = true`, a computable check by rational interval arithmetic
   (`Expr.range`): on the box, the enclosure of each `√` argument has a positive lower end and
   the enclosure of each divisor excludes `0`.

Inputs get the unbounded enclosure (they are bounded only almost everywhere, and `Dom` must
hold at every `t`), so the check fails, as it must, when a `√` argument or a divisor depends on
an input. For Rdd2Hover, `√(1 - qx² - qy² - qz²)` passes on `|qx|, |qy|, |qz| ≤ r` when
`3 r² < 1`.

`ODE.domOk` is meant to be proved by `decide`.
-/

namespace Dynacert.Sem

open Set Dynacert

variable {n m k g : ℕ}

/-- An interval enclosure `[lo, hi]`, or `none` for no known bound. -/
abbrev Iv := Option (ℚ × ℚ)

/-- `v` lies in the enclosure. -/
def Iv.Mem : Iv → ℝ → Prop
  | none, _ => True
  | some (lo, hi), v => (lo : ℝ) ≤ v ∧ v ≤ hi

/-- A box: entry `i` of `bx` encloses coordinate `i` (missing entries are unbounded). -/
def InBox (bx : List Iv) {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i : ℕ, (bx.getD i none).Mem (get v i)

namespace Iv

def add : Iv → Iv → Iv
  | some (a, b), some (c, d) => some (a + c, b + d)
  | _, _ => none

def neg : Iv → Iv
  | some (a, b) => some (-b, -a)
  | none => none

def sub (I J : Iv) : Iv := add I (neg J)

def mul : Iv → Iv → Iv
  | some (a, b), some (c, d) =>
    some (min (min (a * c) (a * d)) (min (b * c) (b * d)),
      max (max (a * c) (a * d)) (max (b * c) (b * d)))
  | _, _ => none

/-- The enclosure excludes `0`. -/
def NoZero : Iv → Bool
  | some (a, b) => decide (0 < a) || decide (b < 0)
  | none => false

/-- Reciprocal of an enclosure that excludes `0`. -/
def inv : Iv → Iv
  | some (a, b) => if 0 < a ∨ b < 0 then some (b⁻¹, a⁻¹) else none
  | none => none

def div (I J : Iv) : Iv := mul I (inv J)

/-- `I ^ e`: exact for monotone (odd) powers and for even powers. -/
def pow : Iv → ℕ → Iv
  | _, 0 => some (1, 1)
  | some (a, b), e + 1 =>
    if Even (e + 1) then
      if 0 ≤ a then some (a ^ (e + 1), b ^ (e + 1))
      else if b ≤ 0 then some (b ^ (e + 1), a ^ (e + 1))
      else some (0, max (a ^ (e + 1)) (b ^ (e + 1)))
    else some (a ^ (e + 1), b ^ (e + 1))
  | none, _ + 1 => none

/-- `√ y ∈ [0, max 1 hi]` for `y ≤ hi`. -/
def sqrt : Iv → Iv
  | some (_, b) => some (0, max 1 b)
  | none => none

/-- The positive part: the lower end is `> 0`. -/
def Pos : Iv → Bool
  | some (a, _) => decide (0 < a)
  | none => false

theorem mem_some {a b : ℚ} {v : ℝ} : Iv.Mem (some (a, b)) v ↔ (a : ℝ) ≤ v ∧ v ≤ b := Iff.rfl

variable {I J : Iv} {u v : ℝ}

theorem mem_add (hI : I.Mem u) (hJ : J.Mem v) : (I.add J).Mem (u + v) := by
  rcases I with _ | ⟨a, b⟩ <;> rcases J with _ | ⟨c, d⟩ <;> try trivial
  obtain ⟨h1, h2⟩ := hI; obtain ⟨h3, h4⟩ := hJ
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem mem_neg (hI : I.Mem u) : I.neg.Mem (-u) := by
  rcases I with _ | ⟨a, b⟩
  · trivial
  · obtain ⟨h1, h2⟩ := hI
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩

theorem mem_sub (hI : I.Mem u) (hJ : J.Mem v) : (I.sub J).Mem (u - v) := by
  rw [sub_eq_add_neg]; exact mem_add hI (mem_neg hJ)

theorem mul_bounds {a b u c : ℝ} (h1 : a ≤ u) (h2 : u ≤ b) :
    min (a * c) (b * c) ≤ u * c ∧ u * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right h1 hc),
      le_max_of_le_right (mul_le_mul_of_nonneg_right h2 hc)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right h2 hc),
      le_max_of_le_left (mul_le_mul_of_nonpos_right h1 hc)⟩

theorem mem_mul (hI : I.Mem u) (hJ : J.Mem v) : (I.mul J).Mem (u * v) := by
  rcases I with _ | ⟨a, b⟩ <;> rcases J with _ | ⟨c, d⟩ <;> try trivial
  obtain ⟨h1, h2⟩ := hI; obtain ⟨h3, h4⟩ := hJ
  obtain ⟨l1, r1⟩ := mul_bounds (c := v) h1 h2
  obtain ⟨la, ra⟩ := mul_bounds (c := (a : ℝ)) h3 h4
  obtain ⟨lb, rb⟩ := mul_bounds (c := (b : ℝ)) h3 h4
  simp only [mul_comm _ (a : ℝ), mul_comm _ (b : ℝ)] at la ra lb rb
  refine ⟨?_, ?_⟩ <;> push_cast
  · refine le_trans ?_ l1
    rcases min_choice ((a : ℝ) * v) (b * v) with h | h <;> rw [h]
    · exact (min_le_left _ _).trans la
    · exact (min_le_right _ _).trans lb
  · refine r1.trans ?_
    rcases max_choice ((a : ℝ) * v) (b * v) with h | h <;> rw [h]
    · exact ra.trans (le_max_left _ _)
    · exact rb.trans (le_max_right _ _)

theorem mem_inv (hI : I.Mem u) : I.inv.Mem u⁻¹ := by
  rcases I with _ | ⟨a, b⟩
  · trivial
  · obtain ⟨h1, h2⟩ := hI
    simp only [inv]
    split_ifs with h
    · rcases h with h | h
      · have ha : (0 : ℝ) < a := by exact_mod_cast h
        have hu : 0 < u := ha.trans_le h1
        exact ⟨by push_cast; exact inv_anti₀ hu h2, by push_cast; exact inv_anti₀ ha h1⟩
      · have hb : (b : ℝ) < 0 := by exact_mod_cast h
        have hu : u < 0 := h2.trans_lt hb
        have ha : (a : ℝ) < 0 := h1.trans_lt hu
        exact ⟨by push_cast; exact (inv_le_inv_of_neg hb hu).2 h2,
          by push_cast; exact (inv_le_inv_of_neg hu ha).2 h1⟩
    · trivial

theorem mem_div (hI : I.Mem u) (hJ : J.Mem v) : (I.div J).Mem (u / v) := by
  rw [div_eq_mul_inv]; exact mem_mul hI (mem_inv hJ)

theorem mem_pow (hI : I.Mem u) (e : ℕ) : (I.pow e).Mem (u ^ e) := by
  rcases e with _ | e
  · exact ⟨by simp, by simp⟩
  rcases I with _ | ⟨a, b⟩
  · trivial
  obtain ⟨h1, h2⟩ := hI
  simp only [pow]
  split_ifs with he ha hb
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    exact ⟨by push_cast; exact pow_le_pow_left₀ ha' h1 _,
      by push_cast; exact pow_le_pow_left₀ (ha'.trans h1) h2 _⟩
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    have hu : u ≤ 0 := h2.trans hb'
    refine ⟨?_, ?_⟩ <;> push_cast <;> rw [← he.neg_pow u]
    · rw [← he.neg_pow (b : ℝ)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    · rw [← he.neg_pow (a : ℝ)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [mem_some]
    push_cast
    refine ⟨he.pow_nonneg u, ?_⟩
    rcases le_total 0 u with hu | hu
    · exact (pow_le_pow_left₀ hu h2 _).trans (le_max_right _ _)
    · rw [← he.neg_pow u]
      refine le_trans ?_ (le_max_left _ _)
      rw [← he.neg_pow (a : ℝ)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · have ho : Odd (e + 1) := Nat.not_even_iff_odd.mp he
    exact ⟨by push_cast; exact ho.strictMono_pow.monotone h1,
      by push_cast; exact ho.strictMono_pow.monotone h2⟩

theorem mem_sqrt (hI : I.Mem u) : I.sqrt.Mem (Real.sqrt u) := by
  rcases I with _ | ⟨a, b⟩
  · trivial
  obtain ⟨_, h2⟩ := hI
  refine ⟨by push_cast; exact Real.sqrt_nonneg _, ?_⟩
  push_cast
  rcases le_total u 1 with hu | hu
  · exact (Real.sqrt_le_one.2 hu).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_of_le_right h2)
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

theorem ne_zero_of_noZero (hI : I.Mem u) (h : I.NoZero = true) : u ≠ 0 := by
  rcases I with _ | ⟨a, b⟩
  · simp [NoZero] at h
  · obtain ⟨h1, h2⟩ := hI
    simp only [NoZero, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have : (0 : ℝ) < a := by exact_mod_cast h
      linarith
    · have : (b : ℝ) < 0 := by exact_mod_cast h
      linarith

theorem pos_of_pos (hI : I.Mem u) (h : I.Pos = true) : 0 < u := by
  rcases I with _ | ⟨a, b⟩
  · simp [Pos] at h
  · simp only [Pos, decide_eq_true_eq] at h
    have : (0 : ℝ) < a := by exact_mod_cast h
    exact this.trans_le hI.1

end Iv

namespace Expr

/-- Interval enclosure of an expression on a state box `bx`, input box `bw` and parameter box
`bp`. Usable for any bound on an expression (`mem_range`); the domain check uses it with no
input bounds (`bw = []`). -/
def range (bx bw bp : List Iv) : Expr → Iv
  | const q => some (q, q)
  | state i => bx.getD i none
  | input j => bw.getD j none
  | param l => bp.getD l none
  | add a b => (range bx bw bp a).add (range bx bw bp b)
  | sub a b => (range bx bw bp a).sub (range bx bw bp b)
  | mul a b => (range bx bw bp a).mul (range bx bw bp b)
  | div a b => (range bx bw bp a).div (range bx bw bp b)
  | neg a => (range bx bw bp a).neg
  | pow a e => (range bx bw bp a).pow e
  | sqrt a => (range bx bw bp a).sqrt
  | sin _ => some (-1, 1)
  | cos _ => some (-1, 1)
  | exp _ => none

/-- The domain check on a box: every `√` argument has a positive enclosure, every divisor an
enclosure that excludes `0`. -/
def domOk (bx bp : List Iv) : Expr → Bool
  | const _ | state _ | input _ | param _ => true
  | add a b | sub a b | mul a b => domOk bx bp a && domOk bx bp b
  | div a b => domOk bx bp a && domOk bx bp b && (range bx [] bp b).NoZero
  | neg a | pow a _ | sin a | cos a | exp a => domOk bx bp a
  | sqrt a => domOk bx bp a && (range bx [] bp a).Pos

variable {bx bw bp : List Iv} {p : Fin k → ℝ} {x : Fin n → ℝ} {w : Fin m → ℝ}

/-- Soundness of the enclosure. -/
theorem mem_range (hx : InBox bx x) (hw : InBox bw w) (hp : InBox bp p) (e : Expr) :
    (e.range bx bw bp).Mem (e.eval p x w) := by
  induction e with
  | const q => exact ⟨le_rfl, le_rfl⟩
  | state i => exact hx i
  | input j => exact hw j
  | param l => exact hp l
  | add a b iha ihb => exact Iv.mem_add iha ihb
  | sub a b iha ihb => exact Iv.mem_sub iha ihb
  | mul a b iha ihb => exact Iv.mem_mul iha ihb
  | div a b iha ihb => exact Iv.mem_div iha ihb
  | neg a iha => exact Iv.mem_neg iha
  | pow a e iha => exact Iv.mem_pow iha e
  | sqrt a iha => exact Iv.mem_sqrt iha
  | sin a _ =>
    exact ⟨by push_cast; exact Real.neg_one_le_sin _, by push_cast; exact Real.sin_le_one _⟩
  | cos a _ =>
    exact ⟨by push_cast; exact Real.neg_one_le_cos _, by push_cast; exact Real.cos_le_one _⟩
  | exp a _ => trivial

/-- Soundness of the domain check. -/
theorem dom_of_domOk (hx : InBox bx x) (hp : InBox bp p) {e : Expr}
    (h : e.domOk bx bp = true) : e.Dom p x w := by
  have hw : InBox ([] : List Iv) w := fun j => by simp [Iv.Mem]
  induction e with
  | const _ | state _ | input _ | param _ => trivial
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [domOk, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | div a b iha ihb =>
    simp only [domOk, Bool.and_eq_true] at h
    exact ⟨iha h.1.1, ihb h.1.2, Iv.ne_zero_of_noZero (mem_range hx hw hp b) h.2⟩
  | neg a iha | pow a _ iha | sin a iha | cos a iha | exp a iha =>
    exact iha h
  | sqrt a iha =>
    simp only [domOk, Bool.and_eq_true] at h
    exact ⟨iha h.1, Iv.pos_of_pos (mem_range hx hw hp a) h.2⟩

end Expr

/-- The model's domain check: every right-hand side passes `Expr.domOk`. -/
def ODE.domOk (M : ODE n m k) (bx bp : List Iv) : Bool :=
  (List.finRange n).all fun i => (M.f i).domOk bx bp

theorem ODE.dom_of_domOk {M : ODE n m k} {bx bp : List Iv} (h : M.domOk bx bp = true)
    {p : Fin k → ℝ} {x : Fin n → ℝ} (hx : InBox bx x) (hp : InBox bp p) (w : Fin m → ℝ) :
    M.Dom p x w := by
  intro i
  have := List.all_eq_true.1 h i (List.mem_finRange i)
  exact Expr.dom_of_domOk hx hp this

/-- The parameter box of a problem, from its `Interval` assumptions. -/
def Problem.paramBox (P : Problem n m k g) : List Iv :=
  (List.finRange k).map fun l => some (P.params l)

theorem Problem.inBox_paramBox {P : Problem n m k g} {p : Fin k → ℝ} (hp : P.ParamsOk p) :
    InBox P.paramBox p := by
  intro l
  by_cases hl : l < k
  · have : P.paramBox.getD l none = some (P.params ⟨l, hl⟩) := by
      simp [Problem.paramBox, List.getD_eq_getElem?_getD, hl]
    rw [this]
    simpa [get, hl] using hp ⟨l, hl⟩
  · have : P.paramBox.getD l none = none := by
      simp [Problem.paramBox, List.getD_eq_getElem?_getD, hl]
    rw [this]; trivial

/-- **Domain along a trajectory.** If the state stays in a box on which the model passes the
domain check, the claim's domain condition holds at every `t ∈ [0, T]`. -/
theorem Problem.dom_along (P : Problem n m k g) {bx : List Iv}
    (h : P.model.domOk bx P.paramBox = true) {p : Fin k → ℝ} (hp : P.ParamsOk p)
    {x : ℝ → Fin n → ℝ} {w : ℝ → Fin m → ℝ} {T : ℝ}
    (hbox : ∀ t ∈ Icc 0 T, InBox bx (x t)) :
    ∀ t ∈ Icc 0 T, P.model.Dom p (x t) (w t) := fun t ht =>
  ODE.dom_of_domOk h (hbox t ht) (Problem.inBox_paramBox hp) (w t)

/-! ### Boxes from a storage level -/

namespace Storage

/-- Per-coordinate bounds on `{V ≤ c}`: coordinate `i` either has a `LinBound` witness or is
left unbounded. -/
structure BoxCert (S : Storage n) (c : ℚ) where
  cert : (i : Fin n) → Option (Σ b : ℚ, S.LinBound c (Pi.single i 1) b)

/-- The certified box. -/
def BoxCert.box {S : Storage n} {c : ℚ} (C : S.BoxCert c) : List Iv :=
  (List.finRange n).map fun i =>
    (C.cert i).map fun B => (B.2.q ⬝ᵥ S.z - B.1, B.2.q ⬝ᵥ S.z + B.1)

theorem BoxCert.inBox {S : Storage n} {c : ℚ} (C : S.BoxCert c) {x : Fin n → ℝ}
    (hx : S.V x ≤ c) : InBox C.box x := by
  intro i
  by_cases hi : i < n
  · have hget : C.box.getD i none = (C.cert ⟨i, hi⟩).map fun B =>
        (B.2.q ⬝ᵥ S.z - B.1, B.2.q ⬝ᵥ S.z + B.1) := by
      have hl : i < (List.finRange n).length := by simp [hi]
      have he : (List.finRange n)[i]'hl = ⟨i, hi⟩ := by simp
      simp only [BoxCert.box, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
      rw [he]
    rw [hget]
    rcases hc : C.cert ⟨i, hi⟩ with _ | ⟨b, B⟩
    · trivial
    · simp only [Option.map_some]
      have := B.coord_mem hx
      rw [Iv.mem_some]
      simpa only [get, hi, dif_pos] using this
  · have hget : C.box.getD i none = none := by
      simp [BoxCert.box, List.getD_eq_getElem?_getD, hi]
    rw [hget]; trivial

end Storage

end Dynacert.Sem
