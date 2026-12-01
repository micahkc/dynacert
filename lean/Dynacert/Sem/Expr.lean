import Mathlib

/-!
# R3: the expression tree (deep embedding)

rumoca's DynaCert target emits every right-hand side and every guarantee expression as an
`Expr`. Algebraic variables are substituted before emission (decisions, 2026-11-18), so an
`Expr` mentions only states `x i`, inputs `w j` and parameters `p k`, by index.

Indices are natural numbers; an out-of-range index reads as `0` (`Expr.eval` uses `get`). The
claim generator only emits in-range indices, and `Expr.WF n m k` states that.

`Expr.Dom` is the domain of the partial operations: `√a` needs `0 < a` and `a / b` needs
`b ≠ 0`. The claim states that solutions stay in the domain (strictly, for `√`), so a
certificate has to prove that trajectories never reach its edge.

This file is part of the trusted claim: read it to know what a generated `Spec.lean` means.
-/

namespace Dynacert.Sem

/-- Arithmetic expressions over states, inputs and parameters. -/
inductive Expr where
  | const : ℚ → Expr
  | state : ℕ → Expr
  | input : ℕ → Expr
  | param : ℕ → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | neg : Expr → Expr
  | pow : Expr → ℕ → Expr
  | sqrt : Expr → Expr
  | sin : Expr → Expr
  | cos : Expr → Expr
  | exp : Expr → Expr
  deriving Repr, DecidableEq, Inhabited

/-- Read entry `i` of a vector, `0` out of range. -/
def get {n : ℕ} (v : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then v ⟨i, h⟩ else 0

namespace Expr

variable {n m k : ℕ}

/-- The value of an expression at parameters `p`, state `x` and input `w`. Total: `√` of a
negative number is `0` and division by `0` is `0`, as in Mathlib; `Dom` rules both out. -/
noncomputable def eval (p : Fin k → ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) : Expr → ℝ
  | const q => q
  | state i => get x i
  | input j => get w j
  | param l => get p l
  | add a b => eval p x w a + eval p x w b
  | sub a b => eval p x w a - eval p x w b
  | mul a b => eval p x w a * eval p x w b
  | div a b => eval p x w a / eval p x w b
  | neg a => -eval p x w a
  | pow a e => eval p x w a ^ e
  | sqrt a => Real.sqrt (eval p x w a)
  | sin a => Real.sin (eval p x w a)
  | cos a => Real.cos (eval p x w a)
  | exp a => Real.exp (eval p x w a)

/-- The domain: every `√` argument is positive and every divisor nonzero. -/
def Dom (p : Fin k → ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) : Expr → Prop
  | const _ | state _ | input _ | param _ => True
  | add a b | sub a b | mul a b => Dom p x w a ∧ Dom p x w b
  | div a b => Dom p x w a ∧ Dom p x w b ∧ eval p x w b ≠ 0
  | neg a | pow a _ | sin a | cos a | exp a => Dom p x w a
  | sqrt a => Dom p x w a ∧ 0 < eval p x w a

/-- Every index is in range for `n` states, `m` inputs and `k` parameters. -/
def WF (n m k : ℕ) : Expr → Prop
  | const _ => True
  | state i => i < n
  | input j => j < m
  | param l => l < k
  | add a b | sub a b | mul a b | div a b => WF n m k a ∧ WF n m k b
  | neg a | pow a _ | sqrt a | sin a | cos a | exp a => WF n m k a

/-- The expression does not mention inputs. Domains must be input-free, so they can be
required at every instant (inputs are only bounded almost everywhere). Guarantees must be
input-free too, except that they may mention a `Reference` signal's lower derivatives, which are
continuous by the `Reference` assumption; the claim generator enforces that rule. -/
def NoInput : Expr → Prop
  | input _ => False
  | const _ | state _ | param _ => True
  | add a b | sub a b | mul a b | div a b => NoInput a ∧ NoInput b
  | neg a | pow a _ | sqrt a | sin a | cos a | exp a => NoInput a

/-- Decision procedure for `WF` (structural, so `decide` evaluates it). -/
def wf? (n m k : ℕ) : Expr → Bool
  | const _ => true
  | state i => decide (i < n)
  | input j => decide (j < m)
  | param l => decide (l < k)
  | add a b | sub a b | mul a b | div a b => wf? n m k a && wf? n m k b
  | neg a | pow a _ | sqrt a | sin a | cos a | exp a => wf? n m k a

theorem wf?_iff (e : Expr) : wf? n m k e = true ↔ WF n m k e := by
  induction e <;> simp_all [wf?, WF]

instance : DecidablePred (WF n m k) := fun e => decidable_of_iff _ (wf?_iff e)

/-- Decision procedure for `NoInput`. -/
def noInput? : Expr → Bool
  | input _ => false
  | const _ | state _ | param _ => true
  | add a b | sub a b | mul a b | div a b => noInput? a && noInput? b
  | neg a | pow a _ | sqrt a | sin a | cos a | exp a => noInput? a

theorem noInput?_iff (e : Expr) : noInput? e = true ↔ NoInput e := by
  induction e <;> simp_all [noInput?, NoInput]

instance : DecidablePred NoInput := fun e => decidable_of_iff _ (noInput?_iff e)

end Expr

end Dynacert.Sem
