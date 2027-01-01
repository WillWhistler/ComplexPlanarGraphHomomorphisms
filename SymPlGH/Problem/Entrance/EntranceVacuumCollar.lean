module

public import SymPlGH.Problem.CompletedEntrancePlacedComparison
public import SymPlGH.Problem.ClosedDiskCollarArcs
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Two clear collars on the original comparison plate

Each vacuum has its own closed rim interval. A uniform positive
radial extension of each interval misses the fixed finite outside
strips. The intervals and their radial extensions are disjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval Metric

/-- One logical vacuum port uses its original reversed position
within the four-slot contour of the completed owner. -/
def completedVacuumSlot (right : Bool) (i : Fin 2) : Fin 4 :=
  if right then (Fin.castAdd 2 i).rev else (Fin.natAdd 2 i).rev

variable {lo hi : unitInterval} (gap : lo < hi)

/-- The vacuum times are ordered. -/
theorem completedVacuumTimes_lt (right : Bool) :
    completedInputTime gap (completedVacuumSlot right 1) <
      completedInputTime gap (completedVacuumSlot right 0) :=
  SharedGap.socketHeight_strictMono _ _ gap (by cases right <;> decide)

variable {V E : Type} [Finite E] {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane} (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
  (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e)))
  (apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip)
  (width : E × Bool → ℕ)

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
