module

public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# Tensor products of column vectors

A column vector uses a singleton input. These identities
express its tensor product and unit insertions without
leaving the ambient matrix coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {I J A B : Type*}

/-- The tensor product of two column vectors, with a single
scalar input. -/
def columnTensor (x : Matrix I Unit ℂ) (y : Matrix J Unit ℂ) : Matrix (I × J) Unit ℂ :=
  Matrix.of (fun ij _ => x ij.1 () * y ij.2 ())

/-- The tensor product of two column vectors has entries the products of their entries. -/
@[simp]
theorem columnTensor_apply (x : Matrix I Unit ℂ) (y : Matrix J Unit ℂ)
    (i : I) (j : J) (u : Unit) :
    columnTensor x y (i, j) u = x i () * y j () := rfl

/-- Rectangular matrix products distribute over a tensor of
two column vectors. -/
theorem kronecker_mul_columnTensor [Fintype I] [Fintype J]
    (M : Matrix A I ℂ) (N : Matrix B J ℂ) (x : Matrix I Unit ℂ) (y : Matrix J Unit ℂ) :
    (M ⊗ₖ N) * columnTensor x y = columnTensor (M * x) (N * y) := by
  ext ⟨i, j⟩ u
  cases u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, columnTensor_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ac_rfl

/-- A tensor of basis columns is the basis column at the pair. -/
theorem columnTensor_single [DecidableEq I] [DecidableEq J] (i : I) (j : J) :
    columnTensor (Matrix.single i () 1) (Matrix.single j () 1) =
      Matrix.single (i, j) () 1 := by
  ext ⟨a, b⟩ u
  cases u
  by_cases h : i = a <;> by_cases k : j = b <;> simp [Matrix.single, h, k]

variable [Fintype I] [DecidableEq I]

/-- Insert a fixed column before the given column. -/
theorem insertLeftUnit_mul_column (η x : Matrix I Unit ℂ) :
    insertLeftUnit η * x = columnTensor η x := by
  ext ⟨i, j⟩ u
  cases u
  simp [insertLeftUnit, Matrix.mul_apply, Matrix.one_apply, mul_ite, ite_mul]

/-- Insert a fixed column after the given column. -/
theorem insertRightUnit_mul_column (η x : Matrix I Unit ℂ) :
    insertRightUnit η * x = columnTensor x η := by
  ext ⟨i, j⟩ u
  cases u
  simp [insertRightUnit, Matrix.mul_apply, Matrix.one_apply, mul_comm]

omit [Fintype I] in
/-- Inserting a left unit commutes with scalar multiplication. -/
theorem insertLeftUnit_smul (η : Matrix I Unit ℂ) (s : ℂ) :
    insertLeftUnit (s • η) = s • insertLeftUnit η := by
  rw [insertLeftUnit, Matrix.smul_kronecker]
  rfl

omit [Fintype I] in
/-- Inserting a right unit commutes with scalar multiplication. -/
theorem insertRightUnit_smul (η : Matrix I Unit ℂ) (s : ℂ) :
    insertRightUnit (s • η) = s • insertRightUnit η := by
  rw [insertRightUnit, Matrix.kronecker_smul]
  rfl

end SymPlGH.CopyPartition
