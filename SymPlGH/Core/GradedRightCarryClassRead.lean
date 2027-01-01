module

public import SymPlGH.Core.GradedRightCarryChart

/-!
# Restrict the right carry to its neutral fine class

The matched column of the full passage holds on every colour in
the same original class. The weighted sum of those colour columns
gives the fine-class reader with the original input and output order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Restrict the base of the passage on both sides, in the same
neutral class chart. -/
def rightCarryClassPassage {K : Type*} [Fintype K] [DecidableEq K]
    (D : Matrix I J ℂ) (A : Matrix (K × I) (I × K) ℂ) :
    Matrix (K × J) (J × K) ℂ :=
  ((1 : Matrix K K ℂ) ⊗ₖ Dᴴ) * A * (D ⊗ₖ (1 : Matrix K K ℂ))

/-- The matched class vector passes the carry literally, with
coefficient one in the same normalized fine chart. -/
theorem rightCarryClassPassage_at_matched
    (D : Matrix I J ℂ) (iso : Dᴴ * D = 1) (A : Matrix (J × I) (I × J) ℂ)
    (label : I → J) (supported : ∀ y j, label y ≠ j → D y j = 0)
    (pass : ∀ y, A *ᵥ Pi.single (y,label y) 1 = Pi.single (label y,y) 1)
    (j : J) :
    rightCarryClassPassage D A *ᵥ Pi.single (j,j) 1 = Pi.single (j,j) 1 := by
  let x : J × J → ℂ := Pi.single (j,j) 1
  have fineIn : (D ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ x =
      ∑ y : I, D y j • (Pi.single (y,j) 1 : I × J → ℂ) := by
    rw [show x = Pi.single (j,j) 1 from rfl, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    funext ⟨y,k⟩
    simp only [Matrix.col_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    by_cases same : k = j
    · subst k
      simp
    · simp [same]
  have fineOut : ((1 : Matrix J J ℂ) ⊗ₖ D) *ᵥ x =
      ∑ y : I, D y j • (Pi.single (j,y) 1 : J × I → ℂ) := by
    rw [show x = Pi.single (j,j) 1 from rfl, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    funext ⟨k,y⟩
    simp only [Matrix.col_apply, Matrix.kronecker_apply, Matrix.one_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    by_cases same : k = j
    · subst k
      simp
    · simp [same]
  have across :
      A *ᵥ ((D ⊗ₖ (1 : Matrix J J ℂ)) *ᵥ x) = ((1 : Matrix J J ℂ) ⊗ₖ D) *ᵥ x := by
    rw [fineIn, fineOut]
    change A.mulVecLin (∑ y : I, D y j • (Pi.single (y,j) 1 : I × J → ℂ)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [map_smul, Matrix.mulVecLin_apply]
    by_cases same : label y = j
    · exact congrArg (D y j • ·) (by simpa only [same] using pass y)
    · simp [supported y j same]
  change ((((1 : Matrix J J ℂ) ⊗ₖ Dᴴ) * A) * (D ⊗ₖ (1 : Matrix J J ℂ))) *ᵥ x = x
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, across,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, iso, Matrix.one_kronecker_one,
    Matrix.one_mulVec]

end SymPlGH.CopyPartition
