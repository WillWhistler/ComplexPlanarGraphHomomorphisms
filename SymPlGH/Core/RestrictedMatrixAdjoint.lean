module

public import SymPlGH.Core.ProjectedMatrixGramIsometry

/-!
# Restricting a matrix and its adjoint to subspaces

The restrictions act by the original matrices. If each matrix
lands in its prescribed subspace, taking the adjoint commutes
with restriction. A compressed Gram identity gives the
corresponding isometry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped InnerProductSpace

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Restrict a matrix when it sends the source subspace into
the target subspace. -/
def restrictedMatrixLinearMap (M : Matrix J I ℂ)
    (U : Submodule ℂ (EuclideanSpace ℂ I)) (V : Submodule ℂ (EuclideanSpace ℂ J))
    (lands : ∀ x : U, Matrix.toEuclideanLin M x ∈ V) : U →ₗ[ℂ] V :=
  (Matrix.toEuclideanLin M ∘ₗ U.subtype).codRestrict V lands

omit [Fintype J] [DecidableEq J] in
/-- The restricted linear map acts by `M`. -/
@[simp]
theorem restrictedMatrixLinearMap_apply (M : Matrix J I ℂ)
    (U : Submodule ℂ (EuclideanSpace ℂ I)) (V : Submodule ℂ (EuclideanSpace ℂ J))
    (lands : ∀ x : U, Matrix.toEuclideanLin M x ∈ V) (x : U) :
    (restrictedMatrixLinearMap M U V lands x : EuclideanSpace ℂ J) =
      Matrix.toEuclideanLin M x :=
  rfl

/-- A matrix whose output projection fixes it lands in that
projection's range. -/
theorem matrix_mem_range_of_support (M : Matrix J I ℂ) (Q : Matrix J J ℂ)
    (keeps : Q * M = M) (x : EuclideanSpace ℂ I) :
    Matrix.toEuclideanLin M x ∈ (Matrix.toEuclideanLin Q).range := by
  refine ⟨Matrix.toEuclideanLin M x, ?_⟩
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, keeps]

end SymPlGH.CopyPartition
