module

public import SymPlGH.Core.PartialIsometryOnKernelComplement

/-!
# The isometry of a compressed matrix

When the Gram matrix of a supported map equals its source
projection, the restriction is a unitary onto its image.
The same linear map acts in the original coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped InnerProductSpace

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Restrict the matrix to the range of a projection and use
its compressed Gram identity to obtain a unitary onto the image. -/
def projectedMatrixGramIsometry
    (M : Matrix J I ℂ) (P : Matrix I I ℂ)
    (idem : P * P = P) (gram : (M * P)ᴴ * (M * P) = P) :
    (Matrix.toEuclideanLin P).range ≃ₗᵢ[ℂ] (Matrix.toEuclideanLin (M * P)).range := by
  let A := Matrix.toEuclideanLin (M * P)
  let B := Matrix.toEuclideanLin P
  have pullback : A.adjoint ∘ₗ A = B := by
    dsimp only [A, B]
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same, gram]
  have supported : A ∘ₗ B = A := by
    dsimp only [A, B]
    rw [← Matrix.toLpLin_mul_same, Matrix.mul_assoc, idem]
  have copyLaw : A ∘ₗ A.adjoint ∘ₗ A = A := by
    rw [pullback, supported]
  have image : A.kerᗮ = B.range := by
    rw [A.orthogonal_ker, ← A.range_adjoint_comp_self, pullback]
  exact (LinearIsometryEquiv.ofEq _ _ image.symm).trans
    (partialIsometryOnKernelComplement A copyLaw)

/-- The unitary acts by the original matrix on the source. -/
@[simp]
theorem projectedMatrixGramIsometry_apply
    (M : Matrix J I ℂ) (P : Matrix I I ℂ)
    (idem : P * P = P) (gram : (M * P)ᴴ * (M * P) = P)
    (x : (Matrix.toEuclideanLin P).range) :
    (projectedMatrixGramIsometry M P idem gram x : EuclideanSpace ℂ J) =
      Matrix.toEuclideanLin M x := by
  change Matrix.toEuclideanLin (M * P) (x : EuclideanSpace ℂ I) = _
  have fixed : Matrix.toEuclideanLin P (x : EuclideanSpace ℂ I) = x := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, idem]
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, fixed]

end SymPlGH.CopyPartition
