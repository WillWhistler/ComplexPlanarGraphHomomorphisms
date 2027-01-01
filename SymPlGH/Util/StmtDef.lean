module

public import Lean

/-!
# Definitions with their proofs kept in the value

`stmt_def n : t := v` adds the definition `n : t := v` with the proofs inside `v` kept in its value, so that the kernel
checks the value once rather than each nested proof over the whole binder list.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Command Term Meta in
/-- `stmt_def n : t := v`: the definition `n : t := v`, added with the proofs inside `v` kept in its value, so that the
kernel checks the value once rather than each nested proof over the whole binder list. -/
elab doc:docComment "stmt_def " n:ident " : " t:term " := " v:term : command => do
  let declName := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let ty ← elabType t
    let val ← elabTermEnsuringType v ty
    synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    let val ← instantiateMVars val
    if ty.hasMVar || val.hasMVar then throwError "stmt_def: unassigned metavariables"
    let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) val + 1)
    addDecl (Declaration.defnDecl (mkDefinitionValEx declName [] ty val hints .safe [declName])) (forceExpose := true)
    addDocStringCore declName (← getDocStringText doc)

end SymPlGH
