module

public import SymPlGH.Problem.Projecting.ProjectingHalfJointEigenvalues

/-!
# Simple joint spectrum of a projecting half

The slice images of the all-ones vector form a basis. On any joint
eigenspace, the inner product with that vector is injective: a vector
orthogonal to it is orthogonal to every slice image. Consequently every
joint eigenspace has dimension at most one.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- Every slice operator of a projecting half is an isometry. -/
theorem ProjectingHalf.sliceLin_unitary_left
    (P : ProjectingHalf q) (c : Fin q) :
    (P.sliceLin c).adjoint.comp (P.sliceLin c) = LinearMap.id := by
  have h := congrArg
    (Matrix.toLin (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin q) ℂ).toBasis)
    (P.slice_unitary_left c)
  change (Matrix.toLin (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (P.slice c)).adjoint.comp
    (Matrix.toLin (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (P.slice c)) = LinearMap.id
  rw [← Matrix.toLin_conjTranspose,
    ← Matrix.toLin_mul]
  simpa only [Matrix.toLin_one] using h

end SymPlGH.ProjectingSpider
