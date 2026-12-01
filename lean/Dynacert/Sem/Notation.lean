import Dynacert.Sem.Expr

/-!
# Readable `Expr` terms: `sem% e`

`sem% e` writes an `Expr` (lean/Dynacert/Sem/Expr.lean) as arithmetic. Each rule below turns
one piece of syntax into one constructor; nothing else happens:

| written | is |
|---|---|
| `a + b`, `a - b`, `a * b`, `a / b` | `.add a b`, `.sub a b`, `.mul a b`, `.div a b` |
| `-a` | `.neg a` |
| `a ^ n` (`n` a numeral) | `.pow a n` |
| `√a`, `sqrt(a)` | `.sqrt a` |
| `sin(a)`, `cos(a)`, `exp(a)` | `.sin a`, `.cos a`, `.exp a` |
| `2`, `0.12` | `.const 2`, `.const 0.12` (the ℚ literal, as written) |
| `(a)` | `a` |
| `⟪t⟫` | the term `t` itself (e.g. `⟪.const (1/3 : ℚ)⟫`) |
| an identifier `x` | `x` |

Precedence and associativity are the usual ones: `^` > unary `-` > `*`, `/` > `+`, `-`, all
binary operators left-associative (`a - b - c` is `(a - b) - c`).

Identifiers name `Expr` abbreviations. A generated Spec.lean declares them in a namespace
ending in `.Vars` (`abbrev x : Expr := .state 0`, `abbrev F : Expr := sem% -(kp * x) - kd * v`),
and `sem%` unfolds exactly those abbreviations after elaborating. So `sem% (F + d) / m`
elaborates to the plain constructor term, the same term as writing the constructors out.
-/

namespace Dynacert.Sem

open Lean Elab Term Meta

declare_syntax_cat semx

syntax num : semx
syntax scientific : semx
syntax ident : semx
syntax "(" semx ")" : semx
syntax "⟪" term "⟫" : semx
syntax:65 semx:65 " + " semx:66 : semx
syntax:65 semx:65 " - " semx:66 : semx
syntax:70 semx:70 " * " semx:71 : semx
syntax:70 semx:70 " / " semx:71 : semx
syntax:75 "-" semx:75 : semx
syntax:80 semx:81 " ^ " num : semx
syntax:max "√" semx:max : semx
syntax:max ident noWs "(" semx ")" : semx

/-- The constructor term of `e`, before unfolding the `.Vars` abbreviations (see `sem%`). -/
syntax "sem_raw% " semx : term

macro_rules
  | `(sem_raw% $n:num) => `(Dynacert.Sem.Expr.const $n)
  | `(sem_raw% $s:scientific) => `(Dynacert.Sem.Expr.const $s)
  | `(sem_raw% $x:ident) => `($x)
  | `(sem_raw% ($a)) => `(sem_raw% $a)
  | `(sem_raw% ⟪$t⟫) => `($t)
  | `(sem_raw% $a + $b) => `(Dynacert.Sem.Expr.add (sem_raw% $a) (sem_raw% $b))
  | `(sem_raw% $a - $b) => `(Dynacert.Sem.Expr.sub (sem_raw% $a) (sem_raw% $b))
  | `(sem_raw% $a * $b) => `(Dynacert.Sem.Expr.mul (sem_raw% $a) (sem_raw% $b))
  | `(sem_raw% $a / $b) => `(Dynacert.Sem.Expr.div (sem_raw% $a) (sem_raw% $b))
  | `(sem_raw% -$a) => `(Dynacert.Sem.Expr.neg (sem_raw% $a))
  | `(sem_raw% $a ^ $n) => `(Dynacert.Sem.Expr.pow (sem_raw% $a) $n)
  | `(sem_raw% √$a) => `(Dynacert.Sem.Expr.sqrt (sem_raw% $a))
  | `(sem_raw% $f:ident($a)) => match f.getId with
    | `sqrt => `(Dynacert.Sem.Expr.sqrt (sem_raw% $a))
    | `sin => `(Dynacert.Sem.Expr.sin (sem_raw% $a))
    | `cos => `(Dynacert.Sem.Expr.cos (sem_raw% $a))
    | `exp => `(Dynacert.Sem.Expr.exp (sem_raw% $a))
    | _ => Macro.throwError s!"sem%: unknown function {f.getId} (sqrt, sin, cos, exp)"

/-- A readable variable: a constant in a namespace whose last component is `Vars`. -/
def isSemVar (n : Name) : Bool :=
  match n.getPrefix with
  | .str _ "Vars" => true
  | _ => false

/-- `sem% e`: the `Expr` written as arithmetic (table above), with the `.Vars` abbreviations
unfolded, so the result is a plain constructor term. -/
elab "sem% " e:semx : term => do
  let t ← elabTermEnsuringType (← `(sem_raw% $e)) (mkConst ``Dynacert.Sem.Expr)
  synthesizeSyntheticMVarsNoPostponing
  deltaExpand (← instantiateMVars t) isSemVar

end Dynacert.Sem
