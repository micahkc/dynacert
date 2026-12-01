-- STATEMENTS PUBLISHED
import Dynacert.Sem.Storage
import Dynacert.Sem.Spec
import Dynacert.Sector.Cert

/-!
# R2 library: output bounds on a storage sublevel

On `{V ≤ c}` with `V(x) = (L x - z)ᵀ P (L x - z)`, a linear output `vᵀ x` lies within `b` of
the centre value `qᵀ z`, where `v = Lᵀ q`. The checkable witness (`Storage.LinBound`) is the
vector `q` (checked: `Lᵀ q = v`) and DynaCert 1's dominance witness for

  `b² P - c q qᵀ ⪰ 0`   (`Sector.LinearBoxDom`),

which is the Schur complement of `[[P, q], [qᵀ, b²/c]] ⪰ 0`.

Guarantee expressions that are linear in the states (`Expr.lin`, e.g. `plant.x - ref.y[1]`
after substitution, `e_x`, `2 * qx`) then meet their bounds through `LinBound.holds`, whose
side condition `LinOk` is a rational inequality.
-/

namespace Dynacert.Sem

open Matrix Set Dynacert

variable {n m k : ℕ}

/-! ### Linear expressions -/

namespace Expr

/-- The coefficients `(v, d)` of an expression that is affine in the states,
`e = Σ vᵢ xᵢ + d`, or `none`. Handles constants, states, `+`, `-`, negation, products with a
constant and division by a constant. Parameters and inputs give `none`. -/
def lin (n : ℕ) : Expr → Option ((Fin n → ℚ) × ℚ)
  | const q => some (0, q)
  | state i => if h : i < n then some (Pi.single ⟨i, h⟩ 1, 0) else some (0, 0)
  | add a b => match lin n a, lin n b with
    | some (u, c), some (v, d) => some (u + v, c + d)
    | _, _ => none
  | sub a b => match lin n a, lin n b with
    | some (u, c), some (v, d) => some (u - v, c - d)
    | _, _ => none
  | neg a => match lin n a with
    | some (u, c) => some (-u, -c)
    | none => none
  | mul (const q) b => match lin n b with
    | some (u, c) => some (q • u, q * c)
    | none => none
  | mul a (const q) => match lin n a with
    | some (u, c) => some (q • u, c * q)
    | none => none
  | div a (const q) => match lin n a with
    | some (u, c) => some (q⁻¹ • u, c / q)
    | none => none
  | _ => none

theorem sum_single_mul (j : Fin n) (x : Fin n → ℝ) :
    ∑ i, (((Pi.single j (1 : ℚ) : Fin n → ℚ) i : ℚ) : ℝ) * x i = x j := by
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

set_option linter.flexible false in
theorem eval_of_lin_aux (e : Expr) (p : Fin k → ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    ∀ {v : Fin n → ℚ} {d : ℚ}, e.lin n = some (v, d) →
    e.eval p x w = ∑ i, (v i : ℝ) * x i + d := by
  fun_induction lin n e <;> intro v d h <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try obtain ⟨rfl, rfl⟩ := h) <;> simp_all [eval, get]
  all_goals first
    | ring1
    | exact (sum_single_mul _ x).symm
    | (simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring1)
    | (simp only [mul_assoc, ← Finset.mul_sum]; ring1)

/-- Soundness of `lin`. -/
theorem eval_of_lin {e : Expr} {v : Fin n → ℚ} {d : ℚ} (h : e.lin n = some (v, d))
    (p : Fin k → ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) :
    e.eval p x w = ∑ i, (v i : ℝ) * x i + d :=
  eval_of_lin_aux e p x w h

end Expr

/-! ### Bounds on a sublevel -/

namespace Storage

variable {S : Storage n}

/-- Witness that `|vᵀ x - qᵀ z| ≤ b` on `{V ≤ c}`: `v = Lᵀ q` and `b² P - c q qᵀ ⪰ 0`. -/
structure LinBound (S : Storage n) (c : ℚ) (v : Fin n → ℚ) (b : ℚ) where
  q : Fin S.r → ℚ
  hv : S.Lᵀ *ᵥ q = v
  dom : Sector.LinearBoxDom S.P c q b

theorem LinBound.dot_coord {c b : ℚ} {v : Fin n → ℚ} (B : S.LinBound c v b) (x : Fin n → ℝ) :
    (fun a => (B.q a : ℝ)) ⬝ᵥ S.coord x = ∑ i, (v i : ℝ) * x i - ((B.q ⬝ᵥ S.z : ℚ) : ℝ) := by
  have hv : ∀ j, (v j : ℝ) = ∑ a, (S.L a j : ℝ) * B.q a := by
    intro j
    have h := congrFun B.hv j
    simp only [mulVec, dotProduct, transpose_apply] at h
    rw [← h]
    push_cast
    rfl
  simp only [dotProduct, Storage.coord_apply, hv, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  push_cast
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- The two-sided bound around the centre value `qᵀ z`. -/
theorem LinBound.abs_sub_le {c b : ℚ} {v : Fin n → ℚ} (B : S.LinBound c v b) {x : Fin n → ℝ}
    (hx : S.V x ≤ c) :
    |∑ i, (v i : ℝ) * x i - ((B.q ⬝ᵥ S.z : ℚ) : ℝ)| ≤ b := by
  rw [← B.dot_coord]
  exact B.dom.abs_le hx

theorem LinBound.le {c b : ℚ} {v : Fin n → ℚ} (B : S.LinBound c v b) {x : Fin n → ℝ}
    (hx : S.V x ≤ c) :
    ∑ i, (v i : ℝ) * x i ≤ ((B.q ⬝ᵥ S.z + b : ℚ) : ℝ) := by
  have := (abs_le.mp (B.abs_sub_le hx)).2
  push_cast at this ⊢
  linarith

theorem LinBound.ge {c b : ℚ} {v : Fin n → ℚ} (B : S.LinBound c v b) {x : Fin n → ℝ}
    (hx : S.V x ≤ c) :
    ((B.q ⬝ᵥ S.z - b : ℚ) : ℝ) ≤ ∑ i, (v i : ℝ) * x i := by
  have := (abs_le.mp (B.abs_sub_le hx)).1
  push_cast at this ⊢
  linarith

/-- A state coordinate lies in `[qᵀ z - b, qᵀ z + b]`. -/
theorem LinBound.coord_mem {c b : ℚ} {i : Fin n} (B : S.LinBound c (Pi.single i 1) b)
    {x : Fin n → ℝ} (hx : S.V x ≤ c) :
    ((B.q ⬝ᵥ S.z - b : ℚ) : ℝ) ≤ x i ∧ x i ≤ ((B.q ⬝ᵥ S.z + b : ℚ) : ℝ) := by
  have h1 := B.ge hx
  have h2 := B.le hx
  rw [Expr.sum_single_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- The rational side condition for a guarantee of form `κ` with limit `L`, given the
half-width `b` and the centre `o` of the certified interval of the output. -/
def LinOk : Kind → ℚ → ℚ → ℚ → Prop
  | .bound, b, o, L => b + |o| ≤ L
  | .upper, b, o, L => b + o ≤ L
  | .lower, b, o, L => L ≤ o - b

instance (κ : Kind) (b o L : ℚ) : Decidable (LinOk κ b o L) := by
  cases κ <;> unfold LinOk <;> infer_instance

/-- **Guarantee from a storage level.** A guarantee expression affine in the states
(`e.lin n = some (v, d)`) meets limit `L` in form `κ` on `{V ≤ c}`. -/
theorem LinBound.holds {c b d L : ℚ} {v : Fin n → ℚ} (B : S.LinBound c v b) {e : Expr}
    (he : e.lin n = some (v, d)) {κ : Kind} (hok : LinOk κ b (B.q ⬝ᵥ S.z + d) L)
    (p : Fin k → ℝ) {x : Fin n → ℝ} (w : Fin m → ℝ) (hx : S.V x ≤ c) :
    κ.Holds L (e.eval p x w) := by
  rw [Expr.eval_of_lin he p x w]
  have h := abs_le.mp (B.abs_sub_le hx)
  set y := ∑ i, (v i : ℝ) * x i
  set o : ℚ := B.q ⬝ᵥ S.z
  cases κ <;> simp only [LinOk] at hok <;> simp only [Kind.Holds]
  · have hok' : (b : ℝ) + |(o : ℝ) + d| ≤ L := by exact_mod_cast hok
    have : |y + d| ≤ |y - o| + |(o : ℝ) + d| := by
      rw [show y + d = (y - o) + (o + d) by ring]; exact abs_add_le _ _
    have := B.abs_sub_le hx
    linarith
  · have hok' : (b : ℝ) + ((o : ℝ) + d) ≤ L := by exact_mod_cast hok
    linarith [h.2]
  · have hok' : (L : ℝ) ≤ (o : ℝ) + d - b := by exact_mod_cast hok
    linarith [h.1]

end Storage

end Dynacert.Sem
