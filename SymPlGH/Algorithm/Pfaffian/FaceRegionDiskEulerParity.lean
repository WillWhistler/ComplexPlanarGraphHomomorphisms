module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionInteriorVertices

/-!
# Disk Euler identities for face regions

For a face region bounded by a simple cycle on a sphere, the finite
cell count is

  strict interior vertices - internal rows + faces = 1.

For a disconnected map, a region may also contain whole unrelated
components. They change the cell count by an even integer, so the
global boundary theorem uses odd Euler parity. This module records
the identity and its parity form as predicates. The selected-region
parity theorem is proved later using partial-map rotation orbits.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- The Euler cell count is odd. This allows whole unrelated planar
components to be included in a region without changing the parity. -/
def FaceRegionOddEuler (region : Finset (FaceOrbit system)) : Prop :=
  Odd (((faceRegionStrictInteriorVertices system region).card : ℤ) -
    ((faceRegionInternalRows system region).card : ℤ) +
      (region.card : ℤ))

/-- Odd Euler characteristic and even strict interior vertex count
give the odd face-plus-internal-row count used by Kasteleyn signs. -/
theorem odd_faceRegionCard_add_internalRows_of_oddEuler
    (region : Finset (FaceOrbit system))
    (hodd : FaceRegionOddEuler system region)
    (heven : Even
      (faceRegionStrictInteriorVertices system region).card) :
    Odd (region.card +
      (faceRegionInternalRows system region).card) := by
  rcases hodd with ⟨k, hk⟩
  rcases heven with ⟨j, hj⟩
  apply Nat.odd_iff.mpr
  omega

end
end SymPlGH.Algorithm.Pfaffian
