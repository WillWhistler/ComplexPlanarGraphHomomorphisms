module

public import SymPlGH.Problem.Measured.MeasuredCapReversalSign

/-!
# One reflection bit per old edge compares both measured caps

The absolute raw direction uses opposite source and target
conventions. For the two drawings that common convention cancels,
so the relative reversal depends only on the two strip signs.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Kasteleyn unitInterval PlaneOrientation CirclePoleChart

private theorem decide_of_coordinateSign_product (side reverse : Bool) :
    decide (coordinateSign side * coordinateSign reverse ≠ coordinateSign side) = reverse := by
  cases side <;> cases reverse <;> decide

variable {V E : Type} {G : MultiGraph V E}

namespace ExactDrawingEdgeStrip

variable {D : PlaneDrawing G} {U : V → Set Plane}
variable {C : ∀ v, ExactDrawingVertexDisk D v (U v)} {R : E → Set Plane}

/-- With a positive vertex traversal the measured reversal bit is
the strip sign compared to the named longitudinal convention. -/
theorem measuredCap_reverseCap_eq (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (e : E) (atSource : Bool)
    (row : NumberedRimCapMeasure (C (G.dartPair (e,atSource)).1).chart
      (outgoingRibbonCap S (G.dartPair (e,atSource)).1))
    (positive : planeSign (roundDiskChart (C (G.dartPair (e,atSource)).1).chart) = 1) :
    row.reverseCap ⟨(e,atSource),rfl⟩ = decide (planeSign (S e).chart ≠ coordinateSign (!atSource)) := by
  have sign := measuredCap_sign (e := e) S atSource row
  rw [positive,mul_one] at sign
  rw [sign,decide_of_coordinateSign_product]

end ExactDrawingEdgeStrip

variable {D₀ D₁ : PlaneDrawing G} {U₀ U₁ : V → Set Plane} {R₀ R₁ : E → Set Plane}
variable {C₀ : ∀ v, ExactDrawingVertexDisk D₀ v (U₀ v)}
variable {C₁ : ∀ v, ExactDrawingVertexDisk D₁ v (U₁ v)}

end PlanarHom.MultiGraph.PlaneDrawing
