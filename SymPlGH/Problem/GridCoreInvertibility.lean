module

public import SymPlGH.Problem.SplitPoweredTables
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SymPlGH.Problem.TwoSorted.TwoSortedHadamardExactField
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinMeasure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Invertibility of the Hadamard and Ising core

The reciprocal transpose supplies the exact inverse of the Hadamard
factor. The tensor product of the two inverses gives invertibility
after independent shore relabellings and nonzero diagonal gauges.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- The complex Hadamard condition gives an inverse over the exact
coefficient field via entrywise reciprocals. -/
theorem exactHadamardMatrix_isUnit
    {C K : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    [Field K] [CharZero K]
    (A : Matrix C C K) (embedding : K →+* ℂ)
    (hadamard : Matrix.IsHadamard (fun i j => embedding (A i j))) :
    IsUnit A := by
  let card : K := Fintype.card C
  have card_ne_zero : card ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let adjoint : Matrix C C K := fun i j => (A j i)⁻¹
  have product : A * adjoint = card • (1 : Matrix C C K) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simpa [adjoint, card, scaledEqualityConnector, mul_ite] using
      exact_inverse_row_orthogonality_of_hadamard A embedding hadamard i j
  let inverse : Matrix C C K := card⁻¹ • adjoint
  have rightInv : A * inverse = 1 := by
    change A * (card⁻¹ • adjoint) = 1
    rw [Matrix.mul_smul, product, smul_smul, inv_mul_cancel₀ card_ne_zero, one_smul]
  exact ⟨⟨A, inverse, rightInv,
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl C)).mp rightInv⟩, rfl⟩

end SymPlGH.TwoSorted
