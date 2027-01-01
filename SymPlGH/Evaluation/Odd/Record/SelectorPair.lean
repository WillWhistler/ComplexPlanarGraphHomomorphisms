module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartSelector

/-!
# Pairing the pinned factor law with the centre selector law

The selector form of the factor laws of a slot piece is the conjunction of the pinned comparison-code law and the
existence of a left multiplier through which the centre acts and whose extension commutes with the chart. Given the
pinned law and the centre selector law at the same inputs, `pair_selector_laws` builds the conjunction, reading the
chart and its equivalence from the conclusion (`chartCommL_of_pass`, `chartCommR_of_kronComm`,
`wordMatChart_comm_leftSpan`); the kernel checks the term.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record
open Lean Elab Tactic Meta
open RecordDatum RecordDatum.WholeLifts

meta def lawBodyAt (h : Lean.Expr) (xs : Array Lean.Expr) : MetaM Lean.Expr := do
  let ty := (← inferType h).consumeMData
  let some n := ty.constName? | throwError "expected a law"
  let d ← getConstInfoDefn n
  let mut e := d.value
  for x in xs do
    e := e.consumeMData.headBeta.consumeMData
    unless e.isForall do throwError "laws have different numbers of inputs"
    e := e.bindingBody!.instantiate1 x
  return e.consumeMData.headBeta.consumeMData

meta def chartProofAt (chart A hAs evidence extra : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let chart := chart.consumeMData
  let left := chart.isAppOf ``ChartCommL
  unless left || chart.isAppOf ``ChartCommR do throwError "expected left or right chart commutation"
  let args := chart.getAppArgs
  let W := args[args.size - (if left then 4 else 3)]!.consumeMData
  unless W.isAppOf ``wordMatChart do throwError "expected the word matrix chart"
  let hW := mkApp2 (mkAppN (mkConst ``wordMatChart_comm_leftSpan) W.getAppArgs) A hAs
  let e := args[args.size - 2]!
  let deHV ← synthInstance (← mkAppM ``DecidableEq #[args[4]!])
  if left then
    let_expr And a b := extra | throwError "expected the selector and its passage equation"
    let hsel := mkApp3 (mkConst ``And.left) a b evidence
    let hpass := mkApp3 (mkConst ``And.right) a b evidence
    let P := args[args.size - 3]!
    return (hsel, mkAppN (mkConst ``chartCommL_of_pass)
      (args[:10].toArray ++ #[deHV, W, P, e, A, hpass, hW]))
  else
    let ftY ← synthInstance (← mkAppM ``Fintype #[args[2]!])
    let deV ← synthInstance (← mkAppM ``DecidableEq #[args[3]!])
    return (evidence, mkAppN (mkConst ``chartCommR_of_kronComm)
      (args[:5].toArray ++ #[ftY, args[5]!, args[6]!, deV, args[7]!, deHV, W, e, A, hW]))

/-- Pair the factor and selector laws under their identical list of inputs. The chart and equivalence
are read from the conclusion so that no expansion of the member data is needed to infer them. -/
elab "pair_selector_laws " l:ident r:ident : tactic => withMainContext do
  let g ← getMainGoal
  let expected := (← instantiateMVars (← g.getType)).consumeMData
  let left := (← getLocalDeclFromUserName l.getId).toExpr
  let right := (← getLocalDeclFromUserName r.getId).toExpr
  let some n := expected.constName? | throwError "expected a law constant"
  let info ← getConstInfoDefn n
  forallTelescopeReducing info.value fun xs body => do
    let_expr And p q := body | throwError "expected the two factor laws"
    let_expr Exists α dst := q | throwError "expected a selector witness in the goal"
    let srcTy ← lawBodyAt right xs
    let_expr Exists β src := srcTy | throwError "expected a selector witness in the input"
    let hs := mkAppN right xs
    let us := srcTy.getAppFn.constLevels!
    let A := mkApp3 (mkConst ``Exists.choose us) β src hs
    let spec := mkApp3 (mkConst ``Exists.choose_spec us) β src hs
    let_expr And ha extra := (mkApp src A).headBeta | throwError "expected a span condition"
    let_expr And sel chart := (mkApp dst A).headBeta | throwError "expected the chart condition"
    let a := mkApp3 (mkConst ``And.left) ha extra spec
    let b := mkApp3 (mkConst ``And.right) ha extra spec
    let (hsel, comm) ← chartProofAt chart A a b extra
    let pair := mkApp4 (mkConst ``And.intro) sel chart hsel comm
    let hex := mkApp4 (mkConst ``Exists.intro us) α dst A pair
    let pr := mkApp4 (mkConst ``And.intro) p q (mkAppN left xs) hex
    g.assign (ShareCommon.shareCommon' (← mkLambdaFVars xs pr))
    replaceMainGoal []

end SymPlGH.Evaluation.Odd.Record
