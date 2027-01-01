module

public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Passing the base through consecutive carriers

Use the two inverse crossings in the reverse order for the
inverse word passage. Its forward matrix is the adjoint of
those placements, so the unitary and support equations follow
from the corresponding equations on the individual carriers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker

variable {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
  [DecidableEq U] [DecidableEq X] [DecidableEq Y]

omit [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq X] [DecidableEq Y] in
/-- Pass the base through the first carrier and then the second. -/
def successiveCarrierPassage (left : Matrix (X × U) (U × X) ℂ)
    (right : Matrix (Y × U) (U × Y) ℂ) : Matrix ((X × Y) × U) (U × (X × Y)) ℂ :=
  (successiveCablePassage leftᴴ rightᴴ)ᴴ

omit [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq X] [DecidableEq Y] in
/-- The inverse word matrix is the successive inverse passage. -/
theorem successiveCarrierPassage_adjoint (left : Matrix (X × U) (U × X) ℂ)
    (right : Matrix (Y × U) (U × Y) ℂ) :
    (successiveCarrierPassage left right)ᴴ = successiveCablePassage leftᴴ rightᴴ :=
  Matrix.conjTranspose_conjTranspose _

/-- A word of two unitary carrier passages is unitary. -/
theorem successiveCarrierPassage_unitary
    (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (Y × U) (U × Y) ℂ)
    (leftSource : leftᴴ * left = 1) (leftTarget : left * leftᴴ = 1)
    (rightSource : rightᴴ * right = 1) (rightTarget : right * rightᴴ = 1) :
    let both := successiveCarrierPassage left right
    bothᴴ * both = 1 ∧ both * bothᴴ = 1 := by
  have inverse := successiveCablePassage_unitary leftᴴ rightᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using leftTarget)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using leftSource)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using rightTarget)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using rightSource)
  exact ⟨by simpa only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose] using inverse.2,
    by simpa only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose] using inverse.1⟩

omit [DecidableEq U] in
/-- A Hermitian base coupon natural for each carrier passage
remains natural for the word passage. -/
theorem successiveCarrierPassage_baseNatural
    (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (Y × U) (U × Y) ℂ)
    (P : Matrix U U ℂ) (adj : Pᴴ = P)
    (leftNatural : MatrixPassNatural left left P)
    (rightNatural : MatrixPassNatural right right P) :
    MatrixPassNatural (successiveCarrierPassage left right) (successiveCarrierPassage left right) P := by
  have backwardsL : leftᴴ * ((1 : Matrix X X ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix X X ℂ)) * leftᴴ := by
    unfold MatrixPassNatural at leftNatural
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adj]
      using (congrArg Matrix.conjTranspose leftNatural).symm
  have backwardsR : rightᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix Y Y ℂ)) * rightᴴ := by
    unfold MatrixPassNatural at rightNatural
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, adj]
      using (congrArg Matrix.conjTranspose rightNatural).symm
  have read := successiveCablePassage_carrierNaturality leftᴴ rightᴴ leftᴴ rightᴴ P
    backwardsL backwardsR
  unfold MatrixPassNatural
  simpa only [successiveCarrierPassage, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, adj] using (congrArg Matrix.conjTranspose read).symm

end SymPlGH.CopyPartition
