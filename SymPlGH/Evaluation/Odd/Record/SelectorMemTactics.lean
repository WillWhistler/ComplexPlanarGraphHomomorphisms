module

public import SymPlGH.Evaluation.Odd.Record.Piece.PieceChartSelector
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings

/-!
# Tactics for the selector form of the slot factor laws

The commutation of a slot piece with the turned action from the selector form of its factor laws, left and right:
`finish_member` assembles `pieceLeft_comm_of_selector` or `pieceRight_comm_of_selector` from the ten parts of the
selector calculation, reading the side off the chart commutation; `place_move% h` is the place moved by an equality
of places `h`.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record

open Lean Elab Meta Term in
elab "place_move% " h:ident : term => do
  let f := (← getLocalDeclFromUserName h.getId).toExpr
  let ty ← whnf (← inferType f)
  let some (_,_,r) := ty.eq? | throwError "expected an equality of places"
  let a := r.consumeMData.getAppArgs
  unless a.size >= 2 do throwError "expected a place"
  return a[a.size - 2]!

open Lean Meta Elab Tactic in
meta def selSides (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let some (_, a, b) := (← whnf (← inferType e)).consumeMData.eq? | throwError "expected equality for {e}"
  return (a.consumeMData, b.consumeMData)

open Lean Meta Elab Tactic in
elab "finish_member " xs:ident,* : tactic => withMainContext do
  let g ← getMainGoal
  let #[hU, hcen, e, hTheta, hrd, hfac, hsel, hF1, A, hA] ← xs.getElems.mapM (fun x => do
      return (← getLocalDeclFromUserName x.getId).toExpr)
    | throwError "expected ten parts of the selector calculation"
  let (val, kron) ← selSides hU
  let #[L,R,laws,u,v,phi] := val.getAppArgs | throwError "expected unitValC"
  let U := kron.appArg!
  let hphi := mkAppN (mkConst ``RecordDatum.RecordVacua.FusedLetters.obimod_pieceφ) phi.getAppArgs
  let (r,_) ← selSides hrd
  let theta := r.appArg!
  let (f,x) ← selSides hfac
  let X₁ := x.appFn!.appArg!
  let X₂ := x.appArg!
  let hfx ← mkEqTrans (← mkCongrArg f.appFn! hrd) hfac
  let ct := (← inferType hF1).consumeMData.headBeta.consumeMData
  let ct ← if ct.isAppOf ``RecordDatum.ChartCommL || ct.isAppOf ``RecordDatum.ChartCommR then pure ct else
    withTransparency .reducible do whnf ct
  let left := ct.isAppOf ``RecordDatum.ChartCommL
  unless left || ct.isAppOf ``RecordDatum.ChartCommR do
    throwError "expected chart commutation, got {ct.getAppFn} {ct.getAppNumArgs}"
  let a := ct.getAppArgs
  let chart := a[a.size - (if left then 4 else 3)]!.consumeMData
  let equiv := a[a.size - 2]!.consumeMData
  let W := chart.appArg!
  let h := if left then equiv.appFn!.appArg! else equiv.appArg!
  let nm := if left then ``RecordDatum.pieceLeft_comm_of_selector else ``RecordDatum.pieceRight_comm_of_selector
  let p := mkAppN (mkConst nm) #[L, R, laws, h, u, v, phi, hphi, e, hcen, theta, hTheta,
    U, hU, W, X₁, X₂, A, hfx, hsel, hF1, hA]
  g.assign (ShareCommon.shareCommon' p)
  replaceMainGoal []

end SymPlGH.Evaluation.Odd.Record
