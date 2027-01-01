module

public import SymPlGH.Problem.RedexDiskSeamArc
public import Mathlib.Topology.GDelta.Basic

/-!
# A common payload disk inside the marked redex

Any finite family of proper old arcs leaves an open window in
the disk. A strictly smaller closed disk in that window is
available for the common interior of both physical diagrams.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric unitInterval

/-- A proper old arc in a closed disk is nowhere dense. A
boundary arc closes it to a Jordan curve in the same plane. -/
theorem properDiskArc_nowhereDense (H : Plane ≃ₜ Plane) {p q : Plane}
    (path : Path p q) (simple : Function.Injective path)
    (pBoundary : p ∈ frontier (homeomorphicClosedDisk H))
    (qBoundary : q ∈ frontier (homeomorphicClosedDisk H))
    (inside : ∀ t : I, Inside t → path t ∈ interior (homeomorphicClosedDisk H)) :
    IsNowhereDense (range path) := by
  have pointsDistinct : p ≠ q := by
    intro same
    exact zero_ne_one (simple (path.source.trans (same.trans path.target.symm)))
  have jordan := homeomorphicClosedDisk_frontier_isJordan H
  obtain ⟨A,_,a,_,cover,_⟩ := jordan.two_arcs
    (show euclideanCoordinates p ∈ euclideanCoordinates '' frontier (homeomorphicClosedDisk H) from ⟨p,pBoundary,rfl⟩)
    (show euclideanCoordinates q ∈ euclideanCoordinates '' frontier (homeomorphicClosedDisk H) from ⟨q,qBoundary,rfl⟩)
    (euclideanCoordinates.injective.ne pointsDistinct)
  let boundary := euclideanCoordinates ⁻¹' A
  have exactImage : euclideanCoordinates '' boundary = A :=
    by rw [image_preimage_eq_inter_range,euclideanCoordinates.surjective.range_eq,inter_univ]
  have onBoundary : boundary ⊆ frontier (homeomorphicClosedDisk H) := by
    intro x on
    have image : euclideanCoordinates x ∈ euclideanCoordinates '' frontier (homeomorphicClosedDisk H) :=
      cover ▸ (show euclideanCoordinates x ∈ A ∪ _ from Or.inl on)
    obtain ⟨v,hit,equal⟩ := image
    exact euclideanCoordinates.injective equal ▸ hit
  have meets : boundary ∩ range path ⊆ ({p,q} : Set Plane) := by
    rintro _ ⟨on,⟨t,rfl⟩⟩
    by_cases initial : t = 0
    · rw [initial,path.source]
      exact Or.inl rfl
    by_cases final : t = 1
    · rw [final,path.target]
      exact Or.inr rfl
    exact ((onBoundary on).2 (inside t (PlaneDrawing.inside_of_ne_endpoints initial final))).elim
  obtain ⟨K,joined⟩ := exists_diskChart_of_twoArcs
    (show Schoenflies.IsArcBetween (euclideanCoordinates '' boundary)
      (euclideanCoordinates p) (euclideanCoordinates q) from exactImage.symm ▸ a)
    (DirectedSimpleCycle.path_isArcBetween path simple) meets
  have closedDisk : IsClosed (homeomorphicClosedDisk K) := (homeomorphicClosedDisk_isCompact K).isClosed
  have nowhere : IsNowhereDense (frontier (homeomorphicClosedDisk K)) :=
    isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier closedDisk)
  apply nowhere.mono
  rw [homeomorphicClosedDisk_frontier_eq K,← joined]
  exact subset_union_right

end PlanarHom.MultiGraph
