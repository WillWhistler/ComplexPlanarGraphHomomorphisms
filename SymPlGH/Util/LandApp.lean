module

public import Lean

/-!
# Applications for the landing statements of the host of the cell

Four term elaborators for proofs over the inputs of the host of the cell (`RNatCell.CellBentInputs`):
* `bic_of% h`: the inputs occurring in the type of `h`, read off that type and not elaborated again;
* `rest_field% r`: the centre copy field of a rest `r : RNatCell.CellBentRest … hF`, read off the type of `r`;
* `land_app% f a₁ … aₙ`: `f` applied to the `aᵢ` in binder order, each elaborated alone (or at its binder type), with
  the classical decision procedure at every instance binder `DecidableEq`; the kernel checks the application;
* `ksubst% h x`: for `h : a = b` with `b` a local, the transport of `x` along `h` at the expected type.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta Elab Term in
/-- `bic_of% h`: the inputs of the host of the cell (`RNatCell.CellBentInputs`, as the notation `BIC` builds them)
occurring in the type of `h`. -/
elab "bic_of% " h:term:max : term => do
  let e ← elabTerm h none
  let t ← instantiateMVars (← inferType e)
  let some b := t.find? fun x => x.isAppOfArity `id 2 &&
      (x.getArg! 0).isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentInputs
    | throwError "bic_of%: no inputs of the host in the type of the hypothesis"
  return b

open Lean Meta Elab Term in
/-- `rest_field% r`: the centre copy field `hF` of the rest `r : RNatCell.CellBentRest … hF`, read off from its type. -/
elab "rest_field% " r:term:max : term => do
  let e ← elabTermAndSynthesize r none
  let ty := (← instantiateMVars (← inferType e)).consumeMData
  unless ty.isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentRest do
    throwError "rest_field%: not the rest of a bent cell"
  return ty.appArg!

open Lean Elab Term Meta in
/-- `land_app% f a₁ … aₙ`: `f` applied to the supplied arguments in binder order, each elaborated alone (or at the type
of its binder, if it cannot be). At an instance binder `DecidableEq α` (a vacuum index type `α : Type`) the classical
decision procedure is inserted; the term supplied at the binder `hH` is elaborated at its type. The application as a
whole is checked by the kernel. -/
elab "land_app% " f:term:max xs:(ppSpace colGt term:max)* : term => do
  let mut e ← elabTermAndSynthesize f none
  let mut t ← instantiateMVars (← inferType e)
  for x in xs do
    repeat
      let .forallE n d b bi := t.consumeMData | throwErrorAt x "land_app%: too many arguments"
      let v ← if bi.isInstImplicit then do
          unless d.consumeMData.isAppOfArity ``DecidableEq 1 do
            throwErrorAt x "expected a vacuum DecidableEq"
          let α := d.consumeMData.appArg!
          pure (mkApp (mkConst ``Classical.typeDecidableEq [.succ .zero]) α)
        else if n == `hH then elabTermAndSynthesize x (some d)
        else do
          let st ← saveState
          try
            let v ← instantiateMVars (← elabTermAndSynthesize x none)
            if v.hasMVar then throwErrorAt x "land_app%: metavariables"
            pure v
          catch _ =>
            st.restore
            elabTermAndSynthesize x (some d)
      let v ← instantiateMVars v
      if v.hasMVar || v.hasSorry then throwErrorAt x "incomplete argument at {n}"
      e := mkApp e v
      t := b.instantiate1 v
      if !bi.isInstImplicit then break
  return ShareCommon.shareCommon' e

open Lean Meta Elab Term in
/-- `ksubst% h x`: for `h : a = b` with `b` a local and `x` elaborated at the expected type with `a` in place of `b`,
the transport `Eq.ndrec x h` at the expected type; its motive is read off the expected type and checked by the kernel
only. -/
elab "ksubst% " h:term:max x:term:max : term <= ty => do
  let hE ← elabTerm h none
  synthesizeSyntheticMVarsNoPostponing
  let hT ← instantiateMVars (← whnfR (← inferType hE))
  let some (α, a, b) := hT.eq? | throwError "ksubst%: not an equation"
  unless b.isFVar do throwError "ksubst%: the right side is not a local"
  let goal ← instantiateMVars ty
  let motive := Lean.mkLambda `y .default α (goal.abstract #[b])
  let xE ← elabTermEnsuringType x (goal.replaceFVar b a)
  synthesizeSyntheticMVarsNoPostponing
  let xE ← instantiateMVars xE
  let u ← getLevel α
  let v ← getLevel goal
  return mkAppN (mkConst ``Eq.ndrec [v, u]) #[α, a, motive, xE, b, hE]

end SymPlGH
