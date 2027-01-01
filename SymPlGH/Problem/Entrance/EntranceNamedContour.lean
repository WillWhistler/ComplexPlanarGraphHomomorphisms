module

public import SymPlGH.Problem.Entrance.EntranceNativePieces

/-!
# Read the named old and new pins on a completed comparison

The completed rectangle reads the two bank inputs in reverse order
along its contour. Its remaining pins are exactly the original fine
lanes at the same measured midpoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.MarkedRectangularOperator

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D) (e : E)
  (row : NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ) {n : ℕ} (arity : n = width (e,true)+width (e,false))

/-- No bank rail occurs in the output word. Each output slot names a
fine lane on its original directed strip. -/
def entranceComparisonOutputLane (i : Fin n) : EntranceFineLane width :=
  match finSumFinEquiv.symm (Fin.cast arity i) with
  | .inl j => ⟨(e,true),ribbonCapLane (row.reverseCap (comparisonArm G e true)) j⟩
  | .inr j => ⟨(e,false),ribbonCapLane (row.reverseCap (comparisonArm G e false)) j⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster
