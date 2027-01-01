module

public import SymPlGH.Algorithm.Pfaffian.FaceRegionParity

/-!
# Boundary directions and edge orientation signs

For each row on a face-region boundary, the region picks one of the
two traversals of that row. Its Pfaffian direction sign is the negative
of the corresponding oriented-face bit sign. The extra minus sign
disappears around a boundary with an even number of rows.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Source
open scoped Classical

noncomputable section

variable {K : Type} {n e : ℕ}
variable (system : PermutationSystem (Fin e × Fin 2))
variable (edges : Fin e → Edge K n)

/-- The initial endpoint of a boundary row when traversed with the
chosen face region on one fixed side. -/
def faceRegionBoundaryStart (region : Finset (FaceOrbit system))
    (row : Fin e) : Fin n :=
  if rowFaceSource system row ∈ region then
    (edges row).source else (edges row).target

/-- The terminal endpoint of the same traversal. -/
def faceRegionBoundaryEnd (region : Finset (FaceOrbit system))
    (row : Fin e) : Fin n :=
  if rowFaceSource system row ∈ region then
    (edges row).target else (edges row).source

/-- One boundary traversal has the opposite sign to its face count
bit. The identity holds for either side of the row and either flip. -/
theorem directionSign_faceRegionBoundary
    (region : Finset (FaceOrbit system))
    (flip : Fin e → ZMod 2) (row : Fin e) :
    directionSign
        (reorientEdges edges (fun row => zmod2FlipBool (flip row)) row)
        (faceRegionBoundaryStart system edges region row)
        (faceRegionBoundaryEnd system edges region row) =
      -paritySign (faceRegionBoundaryBit system region flip row) := by
  cases hbool : zmod2FlipBool (flip row) with
  | false =>
      simp only [reorientEdges, hbool, Bool.false_eq_true, ↓reduceIte]
      have hbit : flip row = 0 := by
        calc
          flip row = boolFlipBit (zmod2FlipBool (flip row)) :=
            (boolFlipBit_zmod2FlipBool _).symm
          _ = 0 := by simp [hbool]
      by_cases hsource : rowFaceSource system row ∈ region <;>
        simp [faceRegionBoundaryStart, faceRegionBoundaryEnd,
          faceRegionBoundaryBit, hsource, hbit,
          directionSign, (edges row).distinct, (edges row).distinct.symm]
  | true =>
      simp only [reorientEdges, hbool, ↓reduceIte]
      have hbit : flip row = 1 := by
        calc
          flip row = boolFlipBit (zmod2FlipBool (flip row)) :=
            (boolFlipBit_zmod2FlipBool _).symm
          _ = 1 := by simp [hbool]
      by_cases hsource : rowFaceSource system row ∈ region <;>
        simp [faceRegionBoundaryStart, faceRegionBoundaryEnd,
          faceRegionBoundaryBit, hsource, hbit,
          directionSign, Edge.reverse, (edges row).distinct,
          (edges row).distinct.symm, CharTwo.add_self_eq_zero]

/-- The product of Pfaffian direction signs around a face-region
boundary is its face-parity sign times one minus sign per row. -/
theorem faceRegionBoundaryDirectionProduct_eq
    (region : Finset (FaceOrbit system))
    (flip : Fin e → ZMod 2) :
    (∏ row ∈ faceRegionBoundaryRows system region,
      directionSign
        (reorientEdges edges (fun row => zmod2FlipBool (flip row)) row)
        (faceRegionBoundaryStart system edges region row)
        (faceRegionBoundaryEnd system edges region row)) =
      (-1 : ℤ) ^ (faceRegionBoundaryRows system region).card *
        paritySign (faceRegionBoundaryParity system region flip) := by
  calc
    (∏ row ∈ faceRegionBoundaryRows system region,
        directionSign
          (reorientEdges edges (fun row => zmod2FlipBool (flip row)) row)
          (faceRegionBoundaryStart system edges region row)
          (faceRegionBoundaryEnd system edges region row)) =
        ∏ row ∈ faceRegionBoundaryRows system region,
          (-1 : ℤ) *
            paritySign (faceRegionBoundaryBit system region flip row) := by
      apply Finset.prod_congr rfl
      intro row _
      simpa only [neg_mul, one_mul] using
        directionSign_faceRegionBoundary system edges region flip row
    _ = (-1 : ℤ) ^ (faceRegionBoundaryRows system region).card *
        paritySign (faceRegionBoundaryParity system region flip) := by
      rw [Finset.prod_mul_distrib]
      rw [faceRegionBoundaryParity_eq_sum_boundaryRows,
        paritySign_finset_sum]
      simp

/-- An even boundary of an odd face region has direction product `-1`.
The region of an alternating cycle and its face/internal-edge parity are
inputs. -/
theorem faceRegionBoundaryDirectionProduct_eq_neg_one
    (region : Finset (FaceOrbit system))
    (flip : Fin e → ZMod 2)
    (heven : Even (faceRegionBoundaryRows system region).card)
    (hfaces : ∀ face ∈ region, orientedFaceParity system flip face = 1)
    (hregion : Odd (region.card +
      (faceRegionInternalRows system region).card)) :
    (∏ row ∈ faceRegionBoundaryRows system region,
      directionSign
        (reorientEdges edges (fun row => zmod2FlipBool (flip row)) row)
        (faceRegionBoundaryStart system edges region row)
        (faceRegionBoundaryEnd system edges region row)) = -1 := by
  rw [faceRegionBoundaryDirectionProduct_eq system edges region flip]
  rw [faceRegionBoundaryParity_eq_one_of_oddFaces
    system region flip hfaces hregion, paritySign_one]
  obtain ⟨k, hk⟩ := heven
  rw [hk]
  simp

end
end SymPlGH.Algorithm.Pfaffian
