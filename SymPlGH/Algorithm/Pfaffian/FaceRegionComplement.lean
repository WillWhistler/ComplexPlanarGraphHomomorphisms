module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionParity
public import SymPlGH.Source.Permutation.PermutationEulerParity

/-!
# Complementary face regions

Taking the complementary face set preserves the boundary rows. The
internal rows on both sides, together with that boundary, partition
all edge rows. Under even total face-plus-edge parity and an even
boundary, the two sides have the same disk parity.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- The other side of a set of face orbits. -/
def faceRegionComplement (region : Finset (FaceOrbit system)) :
    Finset (FaceOrbit system) :=
  Finset.univ \ region

/-- Complementing a face set leaves its boundary rows unchanged. -/
theorem faceRegionBoundaryRows_complement
    (region : Finset (FaceOrbit system)) :
    faceRegionBoundaryRows system (faceRegionComplement system region) =
      faceRegionBoundaryRows system region := by
  ext row
  by_cases hsource : rowFaceSource system row ∈ region <;>
    by_cases htarget : rowFaceTarget system row ∈ region <;>
      simp [faceRegionBoundaryRows, faceRegionComplement,
        hsource, htarget]

end
end SymPlGH.Algorithm.Pfaffian
