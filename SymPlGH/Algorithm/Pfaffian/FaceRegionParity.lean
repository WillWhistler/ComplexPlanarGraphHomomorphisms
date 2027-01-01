module

public import SymPlGH.Algorithm.Pfaffian.OrientationParityCharacter

/-!
# Summing odd-face equations over a region

The sum of orientation counts over any finite set of faces has one
contribution from each edge internal to the region and one directed
contribution from each edge crossing its boundary. This is the
cochain calculation needed before applying planar cycle separation
and Euler parity; it does not assume that the region is a disk.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- Rows whose two adjacent face orbits lie in a set of faces. -/
def faceRegionInternalRows (region : Finset (FaceOrbit system)) : Finset E :=
  Finset.univ.filter fun row =>
    rowFaceSource system row ∈ region ∧ rowFaceTarget system row ∈ region

/-- Rows with exactly one adjacent face orbit in the region. -/
def faceRegionBoundaryRows (region : Finset (FaceOrbit system)) : Finset E :=
  Finset.univ.filter fun row =>
    (rowFaceSource system row ∈ region) ≠
      (rowFaceTarget system row ∈ region)

/-- The direction bit assigned to a boundary row from the region
side. The bit includes the chosen row reorientation. -/
def faceRegionBoundaryBit (region : Finset (FaceOrbit system))
    (flip : E → ZMod 2) (row : E) : ZMod 2 :=
  if rowFaceSource system row ∈ region then 1 + flip row else flip row

/-- The mod-two count of directed edge contributions at a face-region
boundary. The region-side direction is measured using flag zero. -/
def faceRegionBoundaryParity (region : Finset (FaceOrbit system))
    (flip : E → ZMod 2) : ZMod 2 :=
  ∑ row : E,
    if rowFaceSource system row ∈ region then
      if rowFaceTarget system row ∈ region then 0 else 1 + flip row
    else if rowFaceTarget system row ∈ region then flip row else 0

/-- Boundary parity is the sum of the bits of exactly the rows
crossing the chosen face region. -/
theorem faceRegionBoundaryParity_eq_sum_boundaryRows
    (region : Finset (FaceOrbit system)) (flip : E → ZMod 2) :
    faceRegionBoundaryParity system region flip =
      ∑ row ∈ faceRegionBoundaryRows system region,
        faceRegionBoundaryBit system region flip row := by
  classical
  unfold faceRegionBoundaryParity faceRegionBoundaryRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hsource : rowFaceSource system row ∈ region <;>
    by_cases htarget : rowFaceTarget system row ∈ region <;>
      simp [faceRegionBoundaryBit, hsource, htarget]

/-- Summing face counts over a region leaves its internal rows and
its directed boundary count. Parallel rows and rows incident with
the same face on both sides are handled by the same formula. -/
theorem sum_orientedFaceParity_region
    (region : Finset (FaceOrbit system)) (flip : E → ZMod 2) :
    (∑ face ∈ region, orientedFaceParity system flip face) =
      ((faceRegionInternalRows system region).card : ZMod 2) +
        faceRegionBoundaryParity system region flip := by
  have hsum :
      (∑ face ∈ region, orientedFaceParity system flip face) =
        ∑ row : E,
          ((if rowFaceSource system row ∈ region then 1 + flip row else 0) +
            (if rowFaceTarget system row ∈ region then flip row else 0)) := by
    simp only [orientedFaceParity]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    rw [Finset.sum_add_distrib]
    simp
  rw [hsum]
  have hinternal :
      ((faceRegionInternalRows system region).card : ZMod 2) =
        ∑ row : E,
          if rowFaceSource system row ∈ region ∧
            rowFaceTarget system row ∈ region then (1 : ZMod 2) else 0 := by
    simp [faceRegionInternalRows]
  rw [hinternal]
  unfold faceRegionBoundaryParity
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hsource : rowFaceSource system row ∈ region <;>
    by_cases htarget : rowFaceTarget system row ∈ region <;>
      simp [hsource, htarget, add_assoc, CharTwo.add_self_eq_zero]

/-- If every face in a region has odd oriented count, then the
boundary count equals the parity of faces plus internal rows. -/
theorem faceRegionBoundaryParity_of_oddFaces
    (region : Finset (FaceOrbit system)) (flip : E → ZMod 2)
    (hodd : ∀ face ∈ region, orientedFaceParity system flip face = 1) :
    faceRegionBoundaryParity system region flip =
      ((region.card + (faceRegionInternalRows system region).card : ℕ) : ZMod 2) := by
  have hsum := sum_orientedFaceParity_region system region flip
  have hface :
      (∑ face ∈ region, orientedFaceParity system flip face) =
        (region.card : ZMod 2) := by
    calc
      (∑ face ∈ region, orientedFaceParity system flip face) =
          ∑ face ∈ region, (1 : ZMod 2) := by
        apply Finset.sum_congr rfl
        intro face hmem
        exact hodd face hmem
      _ = (region.card : ZMod 2) := by simp
  rw [hface] at hsum
  have htwo : ((faceRegionInternalRows system region).card : ZMod 2) +
      ((faceRegionInternalRows system region).card : ZMod 2) = 0 :=
    CharTwo.add_self_eq_zero _
  calc
    faceRegionBoundaryParity system region flip =
        ((faceRegionInternalRows system region).card : ZMod 2) +
          (∑ face ∈ region, orientedFaceParity system flip face) := by
      rw [hface, hsum]
      rw [← add_assoc, htwo, zero_add]
    _ = ((region.card + (faceRegionInternalRows system region).card : ℕ) :
          ZMod 2) := by
      rw [hface]
      simp [Nat.cast_add, add_comm]

/-- If the face/internal-edge count of a region is odd, an odd-face
orientation makes its directed boundary parity one. This is the
algebraic Kasteleyn step after the disk Euler and matching argument. -/
theorem faceRegionBoundaryParity_eq_one_of_oddFaces
    (region : Finset (FaceOrbit system)) (flip : E → ZMod 2)
    (hfaces : ∀ face ∈ region, orientedFaceParity system flip face = 1)
    (hregion : Odd (region.card +
      (faceRegionInternalRows system region).card)) :
    faceRegionBoundaryParity system region flip = 1 := by
  rw [faceRegionBoundaryParity_of_oddFaces system region flip hfaces]
  exact ZMod.natCast_eq_one_iff_odd.mpr hregion

end
end SymPlGH.Algorithm.Pfaffian
