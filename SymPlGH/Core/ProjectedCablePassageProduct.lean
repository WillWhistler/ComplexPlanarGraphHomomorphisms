module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.SupportedMatrixPassage

/-!
# Successive passages of supported cables

Projecting a passage sums its carrier blocks with the projection
coefficients. The product of two such sums places the tensor
product projection on the successive passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U V Y : Type*} [Fintype U] [Fintype Y] [DecidableEq Y]

/-- The blocks of a projected passage are combinations of the blocks of the passage. -/
theorem passageBlock_projectedMatrixPassage
    (P : Matrix U U ℂ) (c : Matrix (Y × U) (U × Y) ℂ) (i j : U) :
    passageBlock (projectedMatrixPassage P c) i j =
      ∑ s : U, P i s • passageBlock c s j := by
  ext y z
  change (((1 : Matrix Y Y ℂ) ⊗ₖ P) * c) (y, i) (j, z) =
    (∑ s : U, P i s • passageBlock c s j) y z
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock]
  apply Finset.sum_congr rfl
  intro s _
  simp

variable [Fintype V]

/-- The successive passage restricts using the tensor product of
its two support projections. -/
theorem successiveCablePassage_projectedMatrixPassage
    (P : Matrix U U ℂ) (Q : Matrix V V ℂ)
    (a : Matrix (Y × U) (U × Y) ℂ) (b : Matrix (Y × V) (V × Y) ℂ) :
    successiveCablePassage (projectedMatrixPassage P a) (projectedMatrixPassage Q b) =
      projectedMatrixPassage (P ⊗ₖ Q) (successiveCablePassage a b) := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, z⟩
  change (passageBlock (projectedMatrixPassage P a) u u' *
      passageBlock (projectedMatrixPassage Q b) v v') y z =
    passageBlock (projectedMatrixPassage (P ⊗ₖ Q) (successiveCablePassage a b)) (u, v) (u', v') y z
  rw [passageBlock_projectedMatrixPassage, passageBlock_projectedMatrixPassage,
    passageBlock_projectedMatrixPassage]
  apply congrArg (fun M : Matrix Y Y ℂ => M y z)
  exact (scalar_block_product (fun s : U => P u s) (fun t : V => Q v t)
    (fun s => passageBlock a s u') (fun t => passageBlock b t v')).symm

end SymPlGH.CopyPartition
