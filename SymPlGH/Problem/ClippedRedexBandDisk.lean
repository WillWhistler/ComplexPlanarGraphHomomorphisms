module

public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.Measured.MeasuredSidePathCircleClip

/-!
# Fill the band between two clipped original sides

Two short seams on the endpoint circles and the two literal
clipped side arcs bound one disk. The two old vertex centres
are in its exterior when the four arcs stay in the original
occurrence chart's open strip.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval RadialPottsAssemblyGeometry

/-- A connected trace which avoids a disk rim and has a point
outside the closed disk remains entirely in the exterior. -/
theorem IsPreconnected.subset_exterior_of_clearDiskRim {U : Set Plane}
    (conn : IsPreconnected U) (H : Plane ≃ₜ Plane)
    (clear : Disjoint U (frontier (homeomorphicClosedDisk H)))
    {p : Plane} (atU : p ∈ U) (away : p ∉ homeomorphicClosedDisk H) :
    U ⊆ (homeomorphicClosedDisk H)ᶜ := by
  obtain ⟨innerOpen,outerOpen,_,_,separated,cover,_⟩ := homeomorphicClosedDisk_boundarySides H
  have fits : U ⊆ H '' Metric.ball 0 1 ∪ (homeomorphicClosedDisk H)ᶜ := by
    rw [← cover,← homeomorphicClosedDisk_frontier_eq H]
    exact fun _ h off => Set.disjoint_left.mp clear h off
  exact (conn.subset_or_subset innerOpen outerOpen separated fits).resolve_left (fun h =>
    away (Set.image_mono Metric.ball_subset_closedBall (h atU)))

end PlanarHom.MultiGraph
