module

public import Lean

/-!
# Rewriting by an equation over local data, checked by the kernel

`rw_shared h` rewrites the goal with `h : a = b` at every subterm equal to `a` (as an expression), or, if there is
none, at the first subterm with the head and arity of `a` and its copies, the kernel checking that this subterm is
`a`. The occurrences are replaced through `Expr.replace`, which keeps the sharing of the goal, and the proof
`Eq.mpr (congrArg motive h) ?new` is built directly; the kernel checks it once, when the declaration is added.
Use it when the left side `a` is an application of a local function to locals (for example an action `A C hs … L`
given by a hypothesis `hA : ∀ …, A … = …`) and the goal is a large term with much sharing, where `rw` (whose
abstraction does not keep the sharing) is slow. The rewritten goal is not closed by `rfl`.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta Elab Tactic

/-- `rw_shared h`: rewrite the goal with `h : a = b` at every subterm equal to `a` (else at the first subterm with
the head and arity of `a`), keeping the sharing of the goal; the kernel checks the resulting proof. -/
syntax (name := rwShared) "rw_shared " term : tactic

/-- Rewrite the goal with an equation over local data, checked by the kernel. -/
@[tactic rwShared, inherit_doc rwShared]
def evalRwShared : Tactic := fun stx => withMainContext do
  let e ← instantiateMVars (← elabTerm stx[1] none)
  let ty ← instantiateMVars (← inferType e)
  let some (α, a, b) := ty.eq? | throwError "rw_shared: not an equation"
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let hd := a.getAppFn
  let n := a.getAppNumArgs
  let u ← getLevel α
  let sameHead := fun (y : Expr) => y.getAppFn == hd && y.getAppNumArgs == n
  let occ ← match tgt.find? (fun y => sameHead y && y == a) with
    | some o => pure o
    | none => match tgt.find? sameHead with
      | some o => pure o
      | none => throwError "rw_shared: pattern not found"
  let isA := fun (y : Expr) => sameHead y && y == occ
  let (motive, newTgt) ← withLocalDeclD `x α fun x => do
    let body := tgt.replace fun y => if isA y then some x else none
    return (← mkLambdaFVars #[x] body, body.replaceFVar x b)
  let ng ← mkFreshExprSyntheticOpaqueMVar newTgt
  let hc := mkApp6 (mkConst ``congrArg [u, Level.succ Level.zero]) α (mkSort Level.zero) a b motive e
  g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) tgt newTgt hc ng)
  replaceMainGoal [ng.mvarId!]

end SymPlGH
