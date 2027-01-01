module

public import SymPlGH.Problem.RedexDiskSeamArc
public import SymPlGH.Problem.CompactCollarWindow
public import Schoenflies.UnconditionalSchoenflies

/-!
# Extend a named boundary map over a closed face

The prescribed boundary homeomorphism extends to a plane
homeomorphism and carries the bounded closed side onto the
bounded closed side.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set

/-- The given boundary map of two Jordan disk charts extends
over their exact closed disks. -/
theorem exists_ambientFaceMap_of_boundaryHomeomorph (H K : Plane ≃ₜ Plane)
    (mark : frontier (homeomorphicClosedDisk H) ≃ₜ frontier (homeomorphicClosedDisk K)) :
    ∃ F : Plane ≃ₜ Plane,
      F '' homeomorphicClosedDisk H = homeomorphicClosedDisk K ∧
      ∀ p : frontier (homeomorphicClosedDisk H), F p.val = (mark p).val := by
  let toCoords := euclideanCoordinates.toHomeomorph
  let source := frontier (homeomorphicClosedDisk H)
  let target := frontier (homeomorphicClosedDisk K)
  let joint : (euclideanCoordinates '' source) ≃ₜ (euclideanCoordinates '' target) :=
    ((toCoords.image source).symm.trans mark).trans (toCoords.image target)
  obtain ⟨P,extendsBoundary⟩ := Schoenflies.jordan_schoenflies_of_homeomorph Schoenflies.squareExtension_unconditional
    (homeomorphicClosedDisk_frontier_isJordan H) (homeomorphicClosedDisk_frontier_isJordan K) joint
  let F := (toCoords.trans P).trans toCoords.symm
  have boundaryRead (x : source) : F x.val = (mark x).val := by
    have atX := extendsBoundary ((toCoords.image source) x)
    change P (toCoords x.val) = toCoords ((mark x).val) at atX
    exact (congrArg toCoords.symm atX).trans (toCoords.symm_apply_apply _)
  have frontiers : F '' source = target := by
    apply Set.Subset.antisymm
    · rintro _ ⟨p,onFront,rfl⟩
      exact (boundaryRead ⟨p,onFront⟩).symm ▸ (mark ⟨p,onFront⟩).prop
    · intro p onFront
      let y : target := ⟨p,onFront⟩
      exact ⟨(mark.symm y).val,(mark.symm y).prop,(boundaryRead (mark.symm y)).trans
        (congrArg Subtype.val (mark.apply_symm_apply y))⟩
  have shift : homeomorphicClosedDisk (H.trans F) = F '' homeomorphicClosedDisk H := by
    unfold homeomorphicClosedDisk
    rw [Set.image_image]
    rfl
  have rim : frontier (homeomorphicClosedDisk (H.trans F)) = target := by
    rw [shift,← F.image_frontier]
    exact frontiers
  have closedSide (L : Plane ≃ₜ Plane) : frontier (homeomorphicClosedDisk L) ⊆ homeomorphicClosedDisk L :=
    frontier_subset_closure.trans (homeomorphicClosedDisk_isCompact L).isClosed.closure_eq.subset
  have same : homeomorphicClosedDisk (H.trans F) = homeomorphicClosedDisk K :=
    subset_antisymm
      (homeomorphicClosedDisk_subset_of_frontier_subset (H.trans F) K (rim.subset.trans (closedSide K)))
      (homeomorphicClosedDisk_subset_of_frontier_subset K (H.trans F) (rim.symm.subset.trans (closedSide (H.trans F))))
  exact ⟨F,shift.symm.trans same,boundaryRead⟩

end PlanarHom.MultiGraph
