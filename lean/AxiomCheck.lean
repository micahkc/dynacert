import Dynacert
import Rumoca.Prelude

/-!
# Axiom audit of the library

Collects the axioms behind every declaration in the `Dynacert` and `Rumoca` modules and fails
unless they are among `propext`, `Classical.choice`, `Quot.sound` (the trust policy). This also
rules out `sorryAx` (any `sorry`) and `Lean.ofReduceBool` (any `native_decide`).

Run: `scripts/lean-capped.sh lake env lean AxiomCheck.lean` from `lean/` (scripts/ci.sh does).
-/

open Lean Elab Command

private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def inLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    (`Dynacert).isPrefixOf m || (`Rumoca).isPrefixOf m
  | none => false

#eval show CommandElabM Unit from do
  let env ← getEnv
  let decls : Array Name := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    if inLibrary env n && !n.isInternal then acc.push n else acc
  -- one shared traversal for the whole library
  let (_, st) := ((decls.forM CollectAxioms.collect).run env).run {}
  let bad := st.axioms.filter (· ∉ allowedAxioms)
  if bad.isEmpty then
    logInfo m!"axiom check: {decls.size} library declarations; axioms used: {Array.toList st.axioms}"
  else
    -- attribute each offending axiom to the declarations that use it
    let mut offenders : Array Name := #[]
    for d in decls do
      let ax ← liftCoreM (collectAxioms d)
      if ax.any (· ∈ bad) then offenders := offenders.push d
    throwError m!"axiom check FAILED: forbidden axioms {Array.toList bad} used by {Array.toList offenders}"
