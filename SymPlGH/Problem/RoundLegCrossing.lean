module

public import SymPlGH.Problem.RoundDiskChord

/-!
# The intersection of a straight leg with an original chord

The leg starts inside the disk off the chord and ends at a
separately named boundary port. Opposite determinant signs give
one proper transverse intersection at an exact affine parameter.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Polygonal RadialPottsAssemblyGeometry

/-- Signed area relative to the ordered endpoint line in the round chart. -/
def roundChordSide (H : Plane ≃ₜ Plane) (p q x : Plane) : ℝ :=
  let C := roundDiskChart H
  cross (C.symm q-C.symm p) (C.symm x-C.symm p)

/-- A straight segment from an interior point to a closed-disk
point stays inside at all parameters before the last endpoint. -/
theorem roundDiskChord_inside_of_start (H : Plane ≃ₜ Plane) {u v : Plane}
    (uInside : u ∈ interior (homeomorphicClosedDisk H)) (vWithin : v ∈ homeomorphicClosedDisk H)
    (t : I) (before : t ≠ 1) : roundDiskChord H u v t ∈ interior (homeomorphicClosedDisk H) := by
  let C := roundDiskChart H
  apply (roundDiskChart_mem_interior H).mpr
  change rayLength (C.symm (C (AffineMap.lineMap (C.symm u) (C.symm v) (t : ℝ)))) < 1
  rw [C.symm_apply_apply]
  exact rayLength_lineMap_lt_one ((roundDiskChart_mem_interior H).mp uInside)
    ((roundDiskChart_mem_closedDisk H).mp vWithin) t.prop.1
    (lt_of_le_of_ne t.prop.2 (fun same => before (Subtype.ext same)))

end PlanarHom.MultiGraph
