module

public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
public import SymPlGH.Problem.White.WhiteBigonSweptLiveRegion
public import SymPlGH.Problem.Ordered.OrderedEdgeCuts
public import Mathlib.Data.Finset.Sort
public import SymPlGH.Problem.Swept.SweptSubdivisionIncidences
public import SymPlGH.Problem.AlignedMapMeasuredCuts
public import SymPlGH.Source.Numeric.NumericSweptContactInsert
public import SymPlGH.Source.Map.MapSweptContactInsert
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveContinuation
/-!
# Install the measured old-wire contact at its issued gate

The numbered edit uses the actual original dart. The two issued
numbers face the preceding and following interval at the measured
position. The gate fixture stays on the original live trace.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval Kasteleyn
open SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} {W : Plane ≃ₜ Plane}
  (M : old.SweptWindowSubdivision gates W)

variable {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G)

/-- Read the exact original source dart and the gate's emitted
segment address for this selected contact. -/
def issuedRequest (gateNumber : B ↪ ℕ) (a : M.cuts.Cut) : NumericSweptContact :=
  ((align.rotationDartNumber (a.1,true)).val,
    (gateNumber (M.gate a),(M.coupon a).val.val.2.2.val))

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

namespace SymPlGH.Source.MapCode

open Set PlanarHom PlanarHom.MultiGraph Kasteleyn SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
