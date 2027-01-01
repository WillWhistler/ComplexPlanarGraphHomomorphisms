module

public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Polynomial closure of a matrix monoid

Every entry of a matrix product is a polynomial in the entries of each
factor. Polynomial continuity therefore extends multiplicative closure
from a set of actual matrices to its affine polynomial closure. The
result is a closed submonoid; it is neither a group statement nor an
effective gadget adjunction theorem.
-/

@[expose] public section

namespace SymPlGH

variable {F X : Type*} [CommRing F] [Fintype X] [DecidableEq X]

/-- Ordinary matrix multiplication on flattened affine coordinates. -/
def matrixCoordinateProduct
    (first second : X × X → F) : X × X → F :=
  fun ij => ∑ middle : X,
    first (ij.1, middle) * second (middle, ij.2)

omit [DecidableEq X] in
/-- Matrix multiplication is polynomial in each flattened factor. -/
theorem matrixCoordinateProduct_separatelyPolynomial :
    SeparatelyPolynomial
      (matrixCoordinateProduct (F := F) (X := X)) := by
  constructor
  · intro right
    refine ⟨fun ij => ∑ middle : X,
      MvPolynomial.X (ij.1, middle) *
        MvPolynomial.C (right (middle, ij.2)), ?_⟩
    intro left
    funext ij
    simp [matrixCoordinateProduct, polynomialTupleMap]
  · intro left
    refine ⟨fun ij => ∑ middle : X,
      MvPolynomial.C (left (ij.1, middle)) *
        MvPolynomial.X (middle, ij.2), ?_⟩
    intro right
    funext ij
    simp [matrixCoordinateProduct, polynomialTupleMap]

omit [DecidableEq X] in
/-- Coordinate multiplication agrees with Mathlib matrix
multiplication. -/
theorem matrixCoordinates_mul
    (A B : Matrix X X F) :
    matrixCoordinates (A * B) =
      matrixCoordinateProduct (matrixCoordinates A)
        (matrixCoordinates B) := by
  funext ij
  simp [matrixCoordinates, matrixCoordinateProduct, Matrix.mul_apply]

/-- Polynomial closure of an actual matrix submonoid is closed under
matrix multiplication. -/
theorem matrixPolynomialClosure_mul
    (S : Submonoid (Matrix X X F))
    {A B : Matrix X X F}
    (hA : matrixCoordinates A ∈
      polynomialClosure (matrixCoordinates '' (S : Set (Matrix X X F))))
    (hB : matrixCoordinates B ∈
      polynomialClosure (matrixCoordinates '' (S : Set (Matrix X X F)))) :
    matrixCoordinates (A * B) ∈
      polynomialClosure (matrixCoordinates '' (S : Set (Matrix X X F))) := by
  rw [matrixCoordinates_mul]
  apply polynomialClosure_closed_under
    matrixCoordinateProduct matrixCoordinateProduct_separatelyPolynomial
    (matrixCoordinates '' (S : Set (Matrix X X F)))
  · rintro _ ⟨left, hleft, rfl⟩ _ ⟨right, hright, rfl⟩
    refine ⟨left * right, S.mul_mem hleft hright, ?_⟩
    exact matrixCoordinates_mul left right
  · exact hA
  · exact hB

end SymPlGH
