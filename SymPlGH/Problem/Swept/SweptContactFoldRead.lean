module

public import SymPlGH.Problem.Swept.SweptMeasuredContactInsert
public import SymPlGH.Source.Numeric.NumericSweptContactFoldProgram
public import SymPlGH.Source.Numeric.NumericSweptContactBook
/-!
# The paid contact fold uses the original measured wire rows

Each row names an original forward flag and its gate contacts in
increasing original wire parameter. The original mate identifies
the far end throughout the fold.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval Kasteleyn
open SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.MapCode
open scoped BigOperators

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} {W : Plane ≃ₜ Plane}
  (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (gateNumber : B ↪ ℕ)

/-- Number the complete contact row on this original directed edge. -/
def numericWireRow (e : E) : NumericSweptWireContactRow :=
  ((align.rotationDartNumber (e,true)).val,
    List.ofFn fun i : Fin (M.cuts.count e) => (M.issuedRequest align gateNumber ⟨e,i⟩).2)

variable (edges : Fin (Fintype.card E) ≃ E)

/-- Print all original wire rows in the given original edge numbering. -/
def numericWireRows : List NumericSweptWireContactRow :=
  List.ofFn (fun i => M.numericWireRow align gateNumber (edges i))

private def originalTarget (row : NumericSweptWireContactRow) : ℕ :=
  (numericSuccessorTable code.pairing)[row.1]?.getD 0

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
