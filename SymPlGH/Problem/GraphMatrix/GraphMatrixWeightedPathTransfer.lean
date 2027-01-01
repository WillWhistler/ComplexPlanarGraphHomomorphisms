module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafUnpinnedWeightedFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareSemantics
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafValue
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Weighted path transfer matrices

A chain of `n` nonsingular edge blocks `B` has `n - 1` internal
junctions with weight `E`. The transfer matrix below also gives a
well-defined length-zero term. This is the matrix recurrence used in
positive-length path interpolation.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators Matrix

/-- The edge table of `n + 1` blocks with `n` weighted junctions. -/
def weightedPathBlockMatrix {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (E : Fin d → R)
    (n : ℕ) : Matrix (Fin d) (Fin d) R :=
  B * (Matrix.diagonal E * B) ^ n

/-- The block matrix of length zero is `B`. -/
@[simp] theorem weightedPathBlockMatrix_zero
    {R : Type*} [CommSemiring R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (E : Fin d → R) :
    weightedPathBlockMatrix B E 0 = B := by
  simp [weightedPathBlockMatrix]

/-- Formal length-zero edge table, followed by the positive-length
path tables. The inverse diagonal exists as a matrix inverse even when
some entries of `E` vanish; the path interpretation assumes nonzero
weights. -/
noncomputable def virtualWeightedPathMatrix
    {R : Type*} [Field R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (E : Fin d → R)
    (n : ℕ) : Matrix (Fin d) (Fin d) R :=
  (Matrix.diagonal E)⁻¹ * (Matrix.diagonal E * B) ^ n

/-- The virtual weighted path matrix of length `0` is the inverse of the diagonal matrix of `E`. -/
@[simp] theorem virtualWeightedPathMatrix_zero
    {R : Type*} [Field R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (E : Fin d → R) :
    virtualWeightedPathMatrix B E 0 = (Matrix.diagonal E)⁻¹ := by
  simp [virtualWeightedPathMatrix]

end SymPlGH.Problem.GraphMatrix
