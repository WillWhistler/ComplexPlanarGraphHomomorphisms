module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionDirection

/-!
# The endpoint order selected by a face-region boundary dart

On a boundary row, a dart whose incident face lies inside the region
traverses the row in exactly the start/end order chosen by
`faceRegionBoundaryStart` and `faceRegionBoundaryEnd`. This is the
pointwise bridge from a rotation-system dart walk to the ordered edge
walk in the Pfaffian sign criterion.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open scoped Classical

noncomputable section

/-- The region-side flag of a boundary row determines its selected
start and end endpoints. -/
theorem faceRegionBoundaryStartEnd_of_dartSide
    {K : Type} {n e : ℕ}
    (system : PermutationSystem (Fin e × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (edges : Fin e → Edge K n)
    (region : Finset (FaceOrbit system))
    (row : Fin e) (flag : Fin 2)
    (hboundary : row ∈ faceRegionBoundaryRows system region)
    (hside : faceSource system (row, flag) ∈ region) :
    faceRegionBoundaryStart system edges region row =
        (if flag = 0 then (edges row).source else (edges row).target) ∧
      faceRegionBoundaryEnd system edges region row =
        (if flag = 0 then (edges row).target else (edges row).source) := by
  have hneq : (rowFaceSource system row ∈ region) ≠
      (rowFaceTarget system row ∈ region) := by
    simpa only [faceRegionBoundaryRows, Finset.mem_filter,
      Finset.mem_univ, true_and] using hboundary
  fin_cases flag
  · have hsource : rowFaceSource system row ∈ region := hside
    simp [faceRegionBoundaryStart, faceRegionBoundaryEnd, hsource]
  · have htarget : rowFaceTarget system row ∈ region := by
      change faceSource system (row, (1 : Fin 2)) ∈ region at hside
      rwa [faceSource_flag_one system hflag] at hside
    have hsourceNot : rowFaceSource system row ∉ region := by
      intro hsource
      exact hneq (propext ⟨fun _ => htarget, fun _ => hsource⟩)
    simp [faceRegionBoundaryStart, faceRegionBoundaryEnd, hsourceNot]

end
end SymPlGH.Algorithm.Pfaffian
