module

public import Lean

/-!
# Naming the inputs of the host of the cell

Tactics and term elaborators that find the inputs of the host of the cell inside a goal or the type of a hypothesis
and name them, so that a statement over those inputs is not elaborated, or unified, a second time:
* `bix_let B` / `bix_def B`: the inputs `RNatCell.bentInputsOf …` of the goal as a local definition `B`, abstracted
  in the goal (`bix_let`) or not (`bix_def`);
* `bix_of% h`: the inputs `RNatCell.bentInputsOf …` occurring in the type of `h`;
* `bic_let B`: the inputs `id (RNatCell.CellBentInputs …) b` of the goal (as the notation `BIC` builds them) as a
  local definition `B`, abstracted in the goal;
* `atInputs% f h a₁ … aₙ`: `f` at the arguments of the data of the inputs in the type of `h`, then at `h` and the `aᵢ`.

The constants are named in full, so that this module imports only `Lean`; the companions `bic_of%`, `rest_field%`,
`land_app%` and `ksubst%` are in `SymPlGH.Util.LandApp`.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Meta Elab Tactic in
/-- `bix_let B`: the first closed subterm `RNatCell.bentInputsOf …` of the goal bound by `let B := …` in the goal,
its occurrences replaced by `B`, and `B` introduced as a local definition. -/
elab "bix_let " n:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some a := ty.find? (fun e =>
        e.isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.bentInputsOf && !e.hasLooseBVars)
      | throwError "bix_let: no inputs `RNatCell.bentInputsOf …` in the goal"
    let b ← kabstract ty a
    let g' ← g.replaceTargetDefEq (mkLet n.getId (← inferType a) a b)
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']

open Lean Meta Elab Tactic in
/-- `bix_def B`: the first closed subterm `RNatCell.bentInputsOf …` of the goal as a local definition `B`; the goal
is left as it is. -/
elab "bix_def " n:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some a := ty.find? (fun e =>
        e.isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.bentInputsOf && !e.hasLooseBVars)
      | throwError "bix_def: no inputs `RNatCell.bentInputsOf …` in the goal"
    let g' ← g.define n.getId (← inferType a) a
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']

open Lean Meta Elab Term in
/-- `bix_of% h`: the first subterm `RNatCell.bentInputsOf …` of the type of `h`, read off that type and not
elaborated again. -/
elab "bix_of% " h:term:max : term => do
  let e ← elabTerm h none
  let t ← instantiateMVars (← inferType e)
  let some b := t.find? fun x => x.isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.bentInputsOf && !x.hasLooseBVars
    | throwError "bix_of%: no inputs `RNatCell.bentInputsOf …` in {t}"
  return b

open Lean Meta Elab Tactic in
/-- `bic_let B`: the first closed subterm `id (RNatCell.CellBentInputs …) b` of the goal bound by `let B := …` in the
goal, its occurrences replaced by `B`, and `B` introduced as a local definition. -/
elab "bic_let " n:ident : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some a := ty.find? (fun x => x.isAppOfArity `id 2 && !x.hasLooseBVars &&
        (x.getArg! 0).isAppOf `SymPlGH.Evaluation.Odd.Record.RNatCell.CellBentInputs)
      | throwError "bic_let: no inputs of the host of the cell in the goal"
    let b ← kabstract ty a
    let g' ← g.replaceTargetDefEq (mkLet n.getId (← inferType a) a b)
    let (_, g'') ← g'.intro1P
    replaceMainGoal [g'']

open Lean Meta Elab Term in
/-- `atInputs% f h a₁ … aₙ`: for `h` whose type contains the data `CellBentInputs.data x₁ … xₖ` of inputs of the host
of the cell, the constant `f` applied to `x₁ … xₖ`, then to `h`, then to the `aᵢ` (each elaborated alone and
complete). The kernel checks the application. -/
elab "atInputs% " f:ident h:term:max xs:(ppSpace colGt term:max)* : term => do
  let e ← elabTerm h none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t ← instantiateMVars (← inferType e)
  let isData : Lean.Expr → Bool := fun x =>
    match x.getAppFn.constName? with
    | some n => n.toString.endsWith "CellBentInputs.data"
    | none => false
  let some x := t.find? isData | throwErrorAt h "atInputs%: no inputs in the type"
  let c ← resolveGlobalConstNoOverload f
  let mut r := mkApp (mkAppN (mkConst c) x.getAppArgs) e
  for a in xs do
    let v ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasExprMVar then throwErrorAt a "atInputs%: this argument has unassigned metavariables"
    r := mkApp r v
  return r

end SymPlGH
