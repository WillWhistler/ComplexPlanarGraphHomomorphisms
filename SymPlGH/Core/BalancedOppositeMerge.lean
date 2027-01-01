module

public import SymPlGH.Core.GradedCarrySourceCube

/-!
# The original merge on balanced opposite passages

The coarse and fine inclusions retain the order of the two
crossed arms. Original coordinate multiplication equals their
graded fusion with its one chart factor. This comparison gives
both invariance of the balanced cut and the original fine read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I X J C : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

omit [DecidableEq I] [DecidableEq X] [DecidableEq J] [DecidableEq C] in
private theorem successiveCarrierPassage_tensor_slide
    (P Q : Matrix (X × I) (I × X) ℂ)
    (L : Matrix (C × I) (I × C) ℂ) (S : Matrix (J × I) (I × J) ℂ)
    (U : Matrix X C ℂ) (V : Matrix X J ℂ)
    (coarse : ∀ z x, passageBlock P z x * U = U * passageBlock L z x)
    (fine : ∀ z x, passageBlock Q z x * V = V * passageBlock S z x)
    (z x : I) :
    passageBlock (successiveCarrierPassage P Q) z x * (U ⊗ₖ V) =
      (U ⊗ₖ V) * passageBlock (successiveCarrierPassage L S) z x := by
  simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum,
    ← Matrix.mul_kronecker_mul, coarse, fine]

/-- The full marked merge relation gives both support naturality
on the ordered carrier and the exact original fine block. -/
theorem balancedOppositePassage_of_coordinateMerge
    (P Q R : Matrix (X × I) (I × X) ℂ)
    (L : Matrix (C × I) (I × C) ℂ) (S : Matrix (J × I) (I × J) ℂ)
    (U : Matrix X C ℂ) (V W : Matrix X J ℂ)
    (parent : J → C) (phase : J → ℂ) (unit : ∀ j, star (phase j) * phase j = 1)
    (wIso : Wᴴ * W = 1) (scale : ℂ) (live : scale ≠ 0)
    (coarse : ∀ z x, passageBlock P z x * U = U * passageBlock L z x)
    (fine : ∀ z x, passageBlock Q z x * V = V * passageBlock S z x)
    (product : (coordinateCopy (C := X))ᴴ * (U ⊗ₖ V) = scale • (W * rightCarryFusion parent phase))
    (merge : R * ((1 : Matrix I I ℂ) ⊗ₖ (coordinateCopy (C := X))ᴴ) =
      ((coordinateCopy (C := X))ᴴ ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage P Q)
    (original : CheckerboardBlockProjections R)
    (coarseLaws : CheckerboardBlockProjections L) (fineLaws : CheckerboardBlockProjections S) :
    let F := rightCarryFusion parent phase
    let A := successiveCarrierPassage L S
    (A * ((1 : Matrix I I ℂ) ⊗ₖ (Fᴴ * F)) = ((Fᴴ * F) ⊗ₖ (1 : Matrix I I ℂ)) * A) ∧
    (∀ z x, passageBlock R z x * W =
      W * passageBlock (rightCarryPassage parent phase A) z x) := by
  intro F A
  have naturalFull := (matrixCarrierNaturality_iff_block (successiveCarrierPassage P Q) R _).mp merge
  have follow (z x : I) :
      passageBlock R z x * (W * F) = (W * F) * passageBlock A z x := by
    have read := successiveCarrierPassage_tensor_slide P Q L S U V coarse fine z x
    have equation :
        passageBlock R z x * ((coordinateCopy (C := X))ᴴ * (U ⊗ₖ V)) =
        ((coordinateCopy (C := X))ᴴ * (U ⊗ₖ V)) * passageBlock A z x := by
      rw [← Matrix.mul_assoc, naturalFull, Matrix.mul_assoc, read, ← Matrix.mul_assoc]
    rw [product, Matrix.mul_smul, Matrix.smul_mul] at equation
    exact (smul_right_injective (M := Matrix X (C × J) ℂ) live) equation
  have coiso : F * Fᴴ = 1 := rightCarryFusion_coisometry parent phase unit
  have after (z x : I) :
      passageBlock R z x * W = W * (F * passageBlock A z x * Fᴴ) := by
    calc
      _ = (passageBlock R z x * (W * F)) * Fᴴ := by
        simp only [Matrix.mul_assoc, coiso, Matrix.mul_one]
      _ = _ := by rw [follow]; simp only [Matrix.mul_assoc]
  have commute (z x : I) : passageBlock (restrictProbePassage W R) z x * F =
      F * passageBlock A z x := by
    rw [restrictProbePassage_block, Matrix.mul_assoc _ W F, Matrix.mul_assoc Wᴴ _ (W * F),
      follow, Matrix.mul_assoc W F, ← Matrix.mul_assoc Wᴴ W, wIso, Matrix.one_mul]
  have targetHerm (z x : I) : (passageBlock (restrictProbePassage W R) z x).IsHermitian := by
    rw [restrictProbePassage_block]
    simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, (original.hermitian z x).eq, Matrix.mul_assoc]
  have support := quotientCarrier_preserves_support A (restrictProbePassage W R) F
    (successiveRightCarry_blocks L S coarseLaws fineLaws).hermitian targetHerm
    ((matrixCarrierNaturality_iff_block A (restrictProbePassage W R) F).mpr commute)
  refine ⟨support, fun z x => ?_⟩
  unfold rightCarryPassage
  rw [restrictProbePassage_block, Matrix.conjTranspose_conjTranspose]
  exact after z x

end SymPlGH.CopyPartition
