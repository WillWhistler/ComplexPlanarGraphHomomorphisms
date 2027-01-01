module

public import Lean

/-!
# Structures built from fields elaborated alone

`kctor% T a₁ … aₙ` is the structure `T` built from the fields `aᵢ`, each elaborated alone, with the type `T`; the
kernel checks the fields against their types. Surplus fields at the last field of a structure fill a nested constructor
of the type of that field.
-/

@[expose] public meta section

namespace SymPlGH

namespace CtorTerms

open Lean Meta Elab Term in
/-- The constructor of the structure `ty` (after unfolding) applied to the parameters read off from `ty` and to the
arguments `xs`, each elaborated by `alone`; surplus arguments at the last field fill a nested constructor of the type
of that field. -/
partial def ctorBuild (alone : Syntax → TermElabM Lean.Expr) (ty : Lean.Expr) (xs : List Syntax) :
    TermElabM Lean.Expr := do
  let ty' ← whnf ty
  let .const n us := ty'.getAppFn | throwError "kctor%: not a structure: {ty'}"
  let some (.inductInfo ii) := (← getEnv).find? n | throwError "kctor%: not an inductive: {n}"
  let [c] := ii.ctors | throwError "kctor%: not a structure: {n}"
  let mut e := mkAppN (mkConst c us) ty'.getAppArgs
  let mut t ← inferType e
  let mut rest := xs
  while !rest.isEmpty do
    t ← whnf t
    match t with
    | .forallE _ d b _ =>
      let nested := rest.length > 1 && !(← whnf (b.instantiate1 (mkConst ``Unit))).isForall
      let v ← if nested then ctorBuild alone d rest else alone rest.head!
      e := mkApp e v
      t := b.instantiate1 v
      rest := if nested then [] else rest.tail!
    | _ => throwError "kctor%: too many arguments"
  if (← whnf t).isForall then throwError "kctor%: too few arguments for {n}"
  return e

open Lean Meta Elab Term in
/-- An argument elaborated alone, with no expected type and no metavariables left. -/
def elabAloneClosed (a : Syntax) : TermElabM Lean.Expr := do
  let e ← elabTerm a none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasExprMVar then throwErrorAt a "kctor%: this argument has unassigned metavariables"
  return e

end CtorTerms

open Lean Meta Elab Term in
/-- `kctor% T a₁ … aₙ`: the structure `T` built from the fields `aᵢ`, each elaborated alone (the trailing fields fill
the tail), with the type `T`; the kernel checks the fields against their types. -/
elab "kctor% " T:term:max xs:(ppSpace colGt term:max)* : term => do
  let ty ← elabType T
  synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  mkExpectedTypeHint (← CtorTerms.ctorBuild CtorTerms.elabAloneClosed ty (xs.toList.map (·.raw))) ty

end SymPlGH
