module

public import SymPlGH.Problem.Swept.SweptContactFoldRead
public import SymPlGH.Problem.Ordered.OrderedCutDartNumbers
public import SymPlGH.Problem.Numbered.NumberedRotationAlignment

/-!
# Complete numeric rows of the measured cut graph

The paid edits give the actual mate and rotation permutations of
every subdivided piece. The same numbering reads the original
gate address at each new vertex.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlanarityLRRealization
open SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} {W : Plane ≃ₜ Plane}
  (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)

/-- The paid flag address of each literal directed piece. -/
def cutDartNumber : Dart M.cuts.Piece ≃ Fin (code.dartCount+2*Nat.card M.cuts.Cut) :=
  M.cuts.numberedDart edges align.rotationDartNumber

variable [DecidableEq (Dart E)] [DecidableEq (Dart M.cuts.Piece)]

/-- The numbered map of the same measured cut graph. Its rows are
the inherited cyclic orders on original sites and the actual
two-arm rows on contacts. -/
def numberedCutMap : MapCode :=
  EdgeOccurrenceAlignment.numberedRotationMap
    (M.cuts.inheritedRows align.rotationRows) (M.cutDartNumber align edges)

/-- The cut map adds two darts per cut. -/
@[simp] theorem numberedCutMap_dartCount :
    (M.numberedCutMap align edges).dartCount = code.dartCount+2*Nat.card M.cuts.Cut := rfl

/-- The cut map is well formed. -/
theorem numberedCutMap_wellFormed : (M.numberedCutMap align edges).WellFormed :=
  EdgeOccurrenceAlignment.numberedRotationMap_wellFormed _ _

variable [Finite V] in
/-- The paid map identifies the literal graph's ordered
occurrences and vertex incidences, including isolated old sites. -/
def numberedCutAlignment :
    EdgeOccurrenceAlignment (M.numberedCutMap align edges) (M.numberedCutMap_wellFormed align edges)
      (M.cuts.graph G) := by
  letI : Fintype V := Fintype.ofFinite V
  exact EdgeOccurrenceAlignment.ofNumberedRotationRows
    (M.cuts.inheritedRows align.rotationRows) (M.cutDartNumber align edges)

variable [Finite V] in
/-- The numbered cut alignment has the cut dart numbering. -/
@[simp] theorem numberedCutAlignment_dartNumber :
    (M.numberedCutAlignment align edges).rotationDartNumber = M.cutDartNumber align edges := by
  let _ : Fintype V := Fintype.ofFinite V
  exact EdgeOccurrenceAlignment.ofNumberedRotationRows_rotationDartNumber _ _

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
