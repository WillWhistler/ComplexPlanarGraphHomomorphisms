module

public import Lean

/-!
# Nested existentials and conjunctions checked by the kernel

`kex% a₁ … aₙ` proves an expected type of nested existentials and conjunctions `∃ x₁, … ∧ …` from its witnesses and
proofs `a₁ … aₙ`, in order. Each part is elaborated alone, with no expected type (or at its expected type, if it cannot
be elaborated alone), and is put into the constructors directly: the elaborator does not compare the type of a part
with the type it fills. When the two agree only after deep unfolding (data spelled through two families of definitions
with their proofs abstracted separately), that comparison is left to the kernel, which checks it once when the
declaration is added. `kcast% e` gives `e`, elaborated alone, the expected type, the kernel checking the agreement.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Term Meta

/-- `kex% a₁ … aₙ`: the witnesses and proofs `a₁ … aₙ` of the expected nested existentials and conjunctions, each
elaborated alone (or at its type, if it cannot be); the kernel checks the parts against the expected type. -/
syntax (name := kernelExists) "kex% " (ppSpace colGt term:max)* : term

/-- An argument elaborated alone, with no expected type and no metavariables left; otherwise at the type `d`. -/
def elabPartAlone (a : Syntax) (d : Expr) : TermElabM Expr := do
  let st ← saveState
  try
    let e ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar then throwErrorAt a "kex%: metavariables"
    pure e
  catch _ =>
    st.restore
    let e ← elabTermEnsuringType a d
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

/-- The proof of the nested existentials and conjunctions `ty` from the parts `xs`. -/
partial def kexBuild (ty : Expr) : List Syntax → TermElabM Expr
  | [] => throwError "kex%: no arguments"
  | [x] => elabPartAlone x ty
  | x :: rest => do
    let ty ← whnf (← instantiateMVars ty)
    match ty.getAppFn, ty.getAppArgs with
    | .const ``Exists us, #[α, p] =>
      let v ← elabPartAlone x α
      let h ← kexBuild (p.beta #[v]) rest
      return mkApp4 (mkConst ``Exists.intro us) α p v h
    | .const ``And _, #[a, b] =>
      let v ← elabPartAlone x a
      let h ← kexBuild b rest
      return mkApp4 (mkConst ``And.intro) a b v h
    | _, _ => throwErrorAt x "kex%: not an existential or a conjunction: {ty}"

/-- `kex%`: build a nested existential or conjunction for the expected type, leaving the check to
    the kernel. -/
@[term_elab kernelExists, inherit_doc kernelExists]
def elabKernelExists : TermElab := fun stx expectedType? => do
  tryPostponeIfNoneOrMVar expectedType?
  let some ty := expectedType? | throwError "kex%: no expected type"
  kexBuild ty (stx[1].getArgs.toList)

/-- `kcast% e`: `e` elaborated alone, given the expected type; the kernel checks `e` against it. -/
syntax (name := kernelCast) "kcast% " term:max : term

/-- `kcast%`: cast a term to the expected type, leaving the definitional check to the kernel. -/
@[term_elab kernelCast, inherit_doc kernelCast]
def elabKernelCast : TermElab := fun stx expectedType? => do
  tryPostponeIfNoneOrMVar expectedType?
  let some ty := expectedType? | throwError "kcast%: no expected type"
  let v ← elabTerm stx[1] none
  synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  let ty ← instantiateMVars ty
  if ty.hasExprMVar then throwErrorAt stx[1] "kcast%: the expected type has metavariables"
  mkExpectedTypeHint v ty

end SymPlGH
