module

public import Lean

/-!
# Applications checked by the kernel

`app_unchecked% f a₁ … aₙ` is the application of `f` to `a₁ … aₙ`, all given explicitly (implicit and instance
arguments included, in order), with its type read off the type of `f`. An argument `_` is determined by unification
with the types of the later arguments whose binders mention it; otherwise the elaborator does not compare the types of
the arguments with the binder types of `f`: when the two agree only after deep unfolding (data spelled through two
families of definitions with their proofs abstracted separately), that comparison is left to the kernel, which checks it
once when the declaration is added. A local name among the arguments stands for the local itself, without implicit
arguments inserted. If the types do not agree, the declaration is rejected by the kernel.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Term Meta

/-- `app_unchecked% f a₁ … aₙ`: the application `f a₁ … aₙ` with all arguments explicit, its type read off the type of
`f`, the agreement of the argument types being left to the kernel. -/
syntax (name := appUnchecked) "app_unchecked% " term:max (ppSpace colGt term:max)* : term

/-- Elaborate an application whose argument types are checked by the kernel rather than by the
    elaborator. -/
@[term_elab appUnchecked, inherit_doc appUnchecked]
def elabAppUnchecked : TermElab := fun stx _ => do
  let fe ← elabTerm stx[1] none
  let mut ty ← inferType fe
  let mut as : Array Expr := #[]
  let mut holes : Array MVarId := #[]
  for a in stx[2].getArgs do
    ty ← whnf ty
    let .forallE _ d b _ := ty | throwError "app_unchecked%: too many arguments"
    let e ← match a with
      | `(_) => do
        let m ← mkFreshExprMVar d
        holes := holes.push m.mvarId!
        pure m
      | `($x:ident) =>
        match (← getLCtx).findFromUserName? x.getId with
        | some l => pure l.toExpr
        | none => elabTerm a none
      | _ => do
        let e ← elabTerm a none
        synthesizeSyntheticMVarsNoPostponing
        let e ← instantiateMVars e
        if e.hasExprMVar then throwErrorAt a "app_unchecked%: this argument is not determined by itself"
        pure e
    let d ← instantiateMVars d
    if (d.find? fun x => x.isMVar && holes.contains x.mvarId!).isSome then
      unless ← isDefEq d (← inferType e) do
        throwErrorAt a "app_unchecked%: this argument does not fit a binder with a hole"
    as := as.push e
    ty := b.instantiate1 e
  let e ← instantiateMVars (mkAppN fe as)
  if e.hasExprMVar then throwError "app_unchecked%: a hole was not determined"
  mkExpectedTypeHint e (← instantiateMVars ty)

end SymPlGH
