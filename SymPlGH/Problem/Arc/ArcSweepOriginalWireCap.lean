module

public import SymPlGH.Problem.Arc.ArcSweepRectangularTangency
public import SymPlGH.Problem.ProperDiskArcIsotopy
public import SymPlGH.Problem.ClosedFaceBoundaryExtension
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered
public import PlanarHom.PlanarNeighborhoods
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Isolate a positive cap on the selected original wire

A compact part of the measured axis has a rectangular
neighbourhood in the original open clearance. Its physical
intersection is exactly the chosen original edge segment,
with both literal endpoints retained.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.ArcSweepFinger

open Set Metric unitInterval

/-- An open neighbourhood of a compact axis contains a whole
positive transverse strip, uniformly up to a chosen width. -/
theorem exists_rectangularStrip_of_openAxis (H : Plane ≃ₜ Plane) (U : Set Plane)
    (openU : IsOpen U) {a b : ℝ} (onAxis : ∀ x ∈ Icc a b, H (x,0) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x y : ℝ), x ∈ Icc a b → |y| ≤ ε → H (x,y) ∈ U := by
  let segment := (fun x : ℝ => ((x,0) : Plane)) '' Icc a b
  let room := H ⁻¹' U
  have compact : IsCompact segment := isCompact_Icc.image (by fun_prop)
  have roomOpen : IsOpen room := openU.preimage H.continuous
  have inside : segment ⊆ room := by
    rintro _ ⟨x,hx,rfl⟩
    exact onAxis x hx
  obtain ⟨ε,pos,fits⟩ := compact.exists_cthickening_subset_open roomOpen inside
  refine ⟨ε,pos,fun x y hx hy => fits ?_⟩
  have witness : (x,0) ∈ segment := ⟨x,hx,rfl⟩
  change (x,y) ∈ cthickening ε segment
  rw [compact.cthickening_eq_biUnion_closedBall pos.le]
  apply mem_iUnion₂_of_mem witness
  change dist ((x,y) : Plane) (x,0) ≤ ε
  rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero]
  exact max_le pos.le hy

end PlanarHom.MultiGraph.ArcSweepFinger

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval ArcSweepFinger

end PlanarHom.MultiGraph.PlaneDrawing
