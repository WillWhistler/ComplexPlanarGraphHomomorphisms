module

public import SymPlGH.Problem.PairedMeasuredCapReversal
public import SymPlGH.Problem.OrientedRibbonCharts

/-!
# Traversals at the two original strip ends

Positive owner rims traverse the two caps in opposite transverse
directions. Thus the rail entered at the first tail tip arrives at
the last head tip of the incoming cap.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable {C : ∀ v, ExactDrawingVertexDisk D v (U v)}

/-- The same opposition holds if one common orientation convention
was chosen for the physical component. Only the two chart signs
of the selected original strip are compared. -/
theorem measuredCap_reverses_at_mate_of_sameSign
    (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (row : ∀ v, NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))
    (e : E) (atSource : Bool)
    (same : planeSign (C (G.dartPair (e,!atSource)).1).chart =
      planeSign (C (G.dartPair (e,atSource)).1).chart) :
    (row (G.dartPair (e,!atSource)).1).reverseCap ⟨(e,!atSource),rfl⟩ =
      !(row (G.dartPair (e,atSource)).1).reverseCap ⟨(e,atSource),rfl⟩ := by
  let a := (row (G.dartPair (e,atSource)).1).reverseCap ⟨(e,atSource),rfl⟩
  let b := (row (G.dartPair (e,!atSource)).1).reverseCap ⟨(e,!atSource),rfl⟩
  have tail := ExactDrawingEdgeStrip.measuredCap_sign S (e := e) atSource (row _)
  have head := ExactDrawingEdgeStrip.measuredCap_sign S (e := e) (!atSource) (row _)
  dsimp only at tail head
  rw [planeSign_roundDiskChart] at tail head
  rw [same] at head
  have balance : coordinateSign (!atSource) * coordinateSign a =
      coordinateSign (!(!atSource)) * coordinateSign b := tail.symm.trans head
  have opposite : ∀ s a b : Bool, coordinateSign (!s) * coordinateSign a =
      coordinateSign (!(!s)) * coordinateSign b → b = !a := by decide
  exact opposite atSource a b balance

end PlanarHom.MultiGraph.PlaneDrawing
