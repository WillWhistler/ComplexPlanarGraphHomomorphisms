module

public import SymPlGH.Problem.RedexDiskSeamArc

/-!
# Add a closed patch along a proper crosscut of its disk

The old boundary cuts the patch into an inner and an outer
cell. The closure of the outer cell is a disk. It has exactly
the cut arc in common with the old disk.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set Metric

/-- The two complementary rim arcs have exactly the given pair of endpoints in common. -/
theorem closedDisk_frontier_arcs (H : Plane ≃ₜ Plane) {p q : Plane}
    (hp : p ∈ frontier (homeomorphicClosedDisk H))
    (hq : q ∈ frontier (homeomorphicClosedDisk H)) (apart : p ≠ q) :
    ∃ A B : Set Plane,
      Schoenflies.IsArcBetween (euclideanCoordinates '' A) (euclideanCoordinates p) (euclideanCoordinates q) ∧
      Schoenflies.IsArcBetween (euclideanCoordinates '' B) (euclideanCoordinates p) (euclideanCoordinates q) ∧
      A ∪ B = frontier (homeomorphicClosedDisk H) ∧ A ∩ B = {p,q} := by
  obtain ⟨A',B',arcA,arcB,cover,meet⟩ := (homeomorphicClosedDisk_frontier_isJordan H).two_arcs
    ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩ (euclideanCoordinates.injective.ne apart)
  let A := euclideanCoordinates ⁻¹' A'
  let B := euclideanCoordinates ⁻¹' B'
  have imageA : euclideanCoordinates '' A = A' := image_preimage_eq _ euclideanCoordinates.surjective
  have imageB : euclideanCoordinates '' B = B' := image_preimage_eq _ euclideanCoordinates.surjective
  refine ⟨A,B,imageA.symm ▸ arcA,imageB.symm ▸ arcB,?_,?_⟩
  · apply euclideanCoordinates.injective.image_injective
    rw [image_union,imageA,imageB,cover]
  · apply euclideanCoordinates.injective.image_injective
    rw [image_inter euclideanCoordinates.injective,imageA,imageB,meet,image_pair]

end PlanarHom.MultiGraph
