module

public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Matrix placements acting on columns

The matrix of an outside action reads a triple of columns
as its binary product on the appropriate pair of columns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Kronecker

variable {I J : Type*}

/-- Tensor a varying column with a fixed column on the left. -/
def columnTensorLeftLinear (a : Matrix I Unit ℂ) : Matrix J Unit ℂ →ₗ[ℂ] Matrix (I × J) Unit ℂ where
  toFun := columnTensor a
  map_add' x y := by
    ext ⟨i, j⟩ u
    simp only [columnTensor_apply, Matrix.add_apply, mul_add]
  map_smul' c x := by
    ext ⟨i, j⟩ u
    simp only [RingHom.id_apply, Matrix.smul_apply, columnTensor_apply, smul_eq_mul]
    ring

/-- Tensor a varying column with a fixed column on the right. -/
def columnTensorRightLinear (b : Matrix J Unit ℂ) : Matrix I Unit ℂ →ₗ[ℂ] Matrix (I × J) Unit ℂ where
  toFun a := columnTensor a b
  map_add' x y := by
    ext ⟨i, j⟩ u
    simp only [columnTensor_apply, Matrix.add_apply, add_mul]
  map_smul' c x := by
    ext ⟨i, j⟩ u
    simp only [RingHom.id_apply, Matrix.smul_apply, columnTensor_apply, smul_eq_mul, mul_assoc]

/-- Regroup a column tensor without changing the ordering of the factors. -/
theorem columnTensor_assoc {L : Type*} (a : Matrix I Unit ℂ) (b : Matrix J Unit ℂ) (c : Matrix L Unit ℂ) :
    columnTensor a (columnTensor b c) =
      (columnTensor (columnTensor a b) c).submatrix (Equiv.prodAssoc I J L).symm id := by
  ext ⟨i, j, k⟩ u
  simp [columnTensor_apply, Matrix.submatrix_apply, mul_assoc]

end SymPlGH.CopyPartition
