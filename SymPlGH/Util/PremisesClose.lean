module

public import Lean

/-!
# Lemmas over premises with piece types, applied with the kernel checking the agreement

`premises_close% L h₁ … hₙ` applies a lemma `L` whose last explicit binders are premises `B`, piece types `hP : …` of
`B`, and hypotheses `h₁ … hₙ` about `B` and `hP`. The premises `B` and the piece types `hP` are read off as the last two
arguments of the type of the first `hᵢ` whose type ends in a proof; the implicit arguments of `L` are fixed by unifying
the type of the premises binder with the type of `B`. The arguments are put in place without comparing their types with
the binder types: the piece types are a proof, which unification never assigns, and the hypotheses may state the same
facts through differently abstracted proofs. The application is meant to be used under `kernel_exact`, so that the
kernel checks it once when the declaration is added.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Term Meta

/-- `premises_close% L h₁ … hₙ`: `L B hP h₁ … hₙ`, with `B` and `hP` the last two arguments of the type of the first
`hᵢ` whose type ends in a proof and the implicit arguments of `L` fixed by the type of `B`; the agreement of the
argument types with the binder types is left to the kernel. -/
syntax (name := premisesClose) "premises_close% " ident (ppSpace colGt term:max)* : term

/-- Apply a lemma over premises with piece types, the agreement of the premises being checked by
    the kernel. -/
@[term_elab premisesClose, inherit_doc premisesClose]
def elabPremisesClose : TermElab := fun stx _ => do
  let es ← stx[2].getArgs.mapM fun h => do
    let e ← elabTerm h none
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let mut found : Option (Expr × Expr) := none
  for e in es do
    if found.isNone then
      let args := (← instantiateMVars (← inferType e)).getAppArgs
      if args.size ≥ 2 then
        if ← isProof args.back! then found := some (args[args.size - 2]!, args.back!)
  let some (B, hP) := found | throwError "premises_close%: no hypothesis about premises with piece types"
  let f ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload stx[1])
  let (ms, _, _) ← forallMetaTelescope (← inferType f)
  unless ms.size ≥ es.size + 2 do throwError "premises_close%: too many arguments"
  let k := ms.size - es.size - 2
  unless ← isDefEq (← inferType ms[k]!) (← inferType B) do
    throwError "premises_close%: the premises do not fit the lemma"
  ms[k]!.mvarId!.assign B
  ms[k+1]!.mvarId!.assign hP
  for i in [:es.size] do ms[k+2+i]!.mvarId!.assign es[i]!
  let r ← instantiateMVars (mkAppN f ms)
  if r.hasExprMVar then throwError "premises_close%: unassigned metavariables"
  return r

end SymPlGH
