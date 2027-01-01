module

public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners

/-!
# The corner moves on the actual ordered host word

Moving a corner through an ordered product uses each operand once.
Closing the neighbouring corner selects exactly one colour. A
black bigon reads the two original decoder values at its corners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Matrix

section Host

variable {C D X Y K : Type*} [Fintype C] [DecidableEq C] [Fintype D] [Field K]

end Host

section Black

variable {C K : Type*} [Fintype C] [DecidableEq C] [Field K] [StarRing K]

omit [StarRing K] in
/-- Multiplication of two row corners keeps their common colour. -/
theorem rowProjection_product (x z : C) :
    checkerboardRowProjection (K := K) x * checkerboardRowProjection z =
      if x = z then checkerboardRowProjection x else 0 := by
  rw [checkerboardRowProjection, checkerboardRowProjection, Matrix.vecMulVec_mul_vecMulVec,
    dotProduct_single_one]
  by_cases same : x = z
  · subst z
    simp
  · simp [same]

/-- Orthogonality of the normalized Hadamard column corners. -/
theorem columnProjection_product {H : Matrix C C K} (hadamard : H.IsHadamard)
    (qLive : (Fintype.card C : K) ≠ 0) (y z : C) :
    checkerboardColumnProjection H y * checkerboardColumnProjection H z =
      if y = z then checkerboardColumnProjection H y else 0 := by
  have dot : star (H.col y) ⬝ᵥ H.col z =
      (Fintype.card C : K) * (if y = z then 1 else 0) := by
    have entry := congrArg (fun A : Matrix C C K => A y z) hadamard.conjTranspose_mul
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, dotProduct, Pi.star_apply, Matrix.col_apply] using entry
  simp only [checkerboardColumnProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, smul_smul, dot]
  by_cases same : y = z
  · subst z
    simp only [ite_true, mul_one]
    congr 1
    rw [inv_mul_cancel₀ qLive, mul_one]
  · simp [same]

end Black
end SymPlGH.TwoSorted
