module

public import PlanarHom.PermutationGraphComponents
public import PlanarHom.FinitePermutationCycleWords
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.Ribbon.RibbonStripBoundaryPaths
public import SymPlGH.Problem.RoundRimPieceComparison

/-!
# Draw the labelled successor graph of exposed ribbon arcs

A gap is an exact piece of a subdivided physical vertex circle.
A longitudinal side is on the corresponding physical strip and
misses all vertex disks except at its two named endpoints.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E A : Type} [Fintype A] {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}

/-- The exposed side has the stated height in the original strip. -/
theorem ExactDrawingEdgeStrip.sideArc_mem_closedStrip {e : E} (S : ExactDrawingEdgeStrip C e (R e))
    (upper : Bool) (t : I) : S.sideArc upper t ∈ S.closedStrip := by
  refine ⟨((t : ℝ),if upper then S.width else -S.width),⟨t.prop,?_⟩,rfl⟩
  cases upper
  · exact ⟨le_rfl,neg_le_self S.width_pos.le⟩
  · exact ⟨neg_le_self S.width_pos.le,le_rfl⟩

end PlanarHom.MultiGraph.PlaneDrawing
