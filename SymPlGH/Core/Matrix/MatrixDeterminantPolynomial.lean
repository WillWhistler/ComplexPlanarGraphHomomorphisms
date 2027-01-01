module

public import SymPlGH.Core.Matrix.MatrixPolynomialFunctionOrbit

/-!
# Determinant as a matrix-coordinate polynomial

This is the common denominator for finite collections of localized
regular functions on a matrix group.
-/

@[expose] public section

namespace SymPlGH

variable {K X : Type*} [Field K] [Fintype X] [DecidableEq X]

/-- The determinant of the generic matrix. -/
noncomputable def matrixDeterminantPolynomial :
    MvPolynomial (X × X) K :=
  Matrix.det ((fun i j => MvPolynomial.X (i, j)) :
    Matrix X X (MvPolynomial (X × X) K))

/-- The determinant polynomial evaluated at the coordinates of a matrix is its determinant. -/
theorem eval_matrixDeterminantPolynomial (A : Matrix X X K) :
    MvPolynomial.eval (matrixCoordinates A)
      (matrixDeterminantPolynomial (X := X) (K := K)) = A.det := by
  let generic : Matrix X X (MvPolynomial (X × X) K) :=
    fun i j => MvPolynomial.X (i, j)
  change (MvPolynomial.eval (matrixCoordinates A)) generic.det = A.det
  rw [RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval (matrixCoordinates A)
      (MvPolynomial.X (i, j)) = A i j
  simp [matrixCoordinates]

/-- The determinant polynomial does not vanish at an invertible matrix. -/
theorem eval_matrixDeterminantPolynomial_ne_zero
    (u : (Matrix X X K)ˣ) :
    MvPolynomial.eval (matrixCoordinates (u : Matrix X X K))
      (matrixDeterminantPolynomial (X := X) (K := K)) ≠ 0 := by
  rw [eval_matrixDeterminantPolynomial]
  exact Matrix.det_ne_zero_of_right_inverse
    (show (u : Matrix X X K) *
        ((u⁻¹ : (Matrix X X K)ˣ) : Matrix X X K) = 1 by
      exact u.mul_inv)

end SymPlGH
