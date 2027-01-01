module

public import Lean

/-!
# Hypotheses from applications checked by the kernel

`note_app y := f a₁ … aₙ` adds the hypothesis `y` with value `f a₁ … aₙ`, `f` and the `aᵢ` elaborated alone and the
type read off the type of `f`; the kernel checks the application.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta Elab Tactic in
/-- `note_app y := f a₁ … aₙ` adds the hypothesis `y` with value `f a₁ … aₙ`: `f` and each `aᵢ` are elaborated alone
(a local hypothesis is taken as it is), the `aᵢ` fill the next binders of `f` in order whatever their binder kind,
the type is read off from the type of `f` by instantiating those binders, and the kernel checks the application. -/
elab "note_app " y:ident " := " f:term:max xs:(ppSpace colGt term:max)* : tactic => withMainContext do
  let elabAlone (a : Syntax) : TacticM Expr := do
    if a.isIdent then
      if let some d := (← getLCtx).findFromUserName? a.getId then return d.toExpr
    let e ← instantiateMVars (← elabTerm a none)
    if e.hasExprMVar then throwErrorAt a "note_app: this argument has unassigned metavariables"
    return e
  let f ← elabAlone f
  let mut e := f
  let mut t ← inferType f
  for x in xs do
    let v ← elabAlone x
    t ← whnf t
    match t with
    | .forallE _ _ b _ =>
      e := mkApp e v
      t := b.instantiate1 v
    | _ => throwErrorAt x "note_app: too many arguments"
  let (_, g) ← (← getMainGoal).note y.getId e t
  replaceMainGoal [g]

end SymPlGH
