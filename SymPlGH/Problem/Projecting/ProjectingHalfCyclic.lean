module

public import SymPlGH.Problem.Projecting.ProjectingHalfJointSpectrum
public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The cyclic vector of a projecting half

The regular slices send the all-ones vector to scaled standard basis
vectors. This gives a concrete basis of the colour space made from
slice actions, as used in the regular-basis construction.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- The all-ones vector in the Euclidean colour space. -/
noncomputable def onesVector (q : ℕ) : EuclideanSpace ℂ (Fin q) :=
  WithLp.toLp 2 (fun _ => 1)

/-- Each slice of a projecting half sends the all-ones vector to the scale times a fixed vector. -/
theorem ProjectingHalf.slice_action_on_ones
    (P : ProjectingHalf q) (c : Fin q) :
    Matrix.toEuclideanLin (P.slice c) (onesVector q) =
      P.scale • (EuclideanSpace.basisFun (Fin q) ℂ c) := by
  ext a
  simp [Matrix.toLpLin_apply, onesVector,
    EuclideanSpace.basisFun_apply, Matrix.mulVec,
    dotProduct, P.slice_sum, eq_comm]

end SymPlGH.ProjectingSpider
