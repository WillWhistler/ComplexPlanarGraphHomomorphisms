module

public import SymPlGH.Core.PoweredRatioMergeNaturality
public import SymPlGH.Core.ProbeCompressionFaithful

/-!
# The opposite square of the whole field decoder

In the two occupied original inputs the left probe crosses
first the carry and then the field range. Coordinate merging
at their common output gives the decoder and cancels the
intermediate Hadamard source.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker

variable {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [Fintype Y]

local notation "IdHost" => (1 : Matrix I I ℂ)
local notation "μ" => (coordinateCopy (C := I))ᴴ
local notation "n" => (Fintype.card I : ℂ)

/-- The product decoder on the exact ordered charts. Its scalar
retains the chosen normalization of the occupied carry. -/
def fieldPacketDecoder (J : Matrix I X ℂ) (K : Matrix I Y ℂ) (s : ℂ) :
    Matrix I (X × Y) ℂ := s • (μ * (J ⊗ₖ K))

/-- The opposite square follows from the two original ratio actions,
even when either occupied inclusion is a proper subspace. -/
theorem fieldPacketDecoder_opposite
    (A B : Matrix I I ℂ) (hadamard : A.IsHadamard)
    (P Q : Matrix (I × I) (I × I) ℂ)
    (J : Matrix I X ℂ) (K : Matrix I Y ℂ) (s : ℂ)
    (pRead : ∀ z x, passageBlock P z x = n⁻¹ •
      vecMulVec (poweredLeftRatio B A x z) (star (poweredLeftRatio B A x z)))
    (qRead : ∀ z x, passageBlock Q z x = n⁻¹ •
      vecMulVec (poweredLeftRatio A B x z) (star (poweredLeftRatio A B x z)))
    (pSlide : ∀ z x, passageBlock P z x * J = J * passageBlock (restrictProbePassage J P) z x)
    (qSlide : ∀ z x, passageBlock Q z x * K = K * passageBlock (restrictProbePassage K Q) z x) :
    let D := fieldPacketDecoder J K s
    let L := successiveCarrierPassage (restrictProbePassage J P) (restrictProbePassage K Q)
    (checkerboardSourceCrossing B)ᴴ * (IdHost ⊗ₖ D) = (D ⊗ₖ IdHost) * L := by
  intro D L
  have targetRead (z x : I) : passageBlock (checkerboardSourceCrossing B)ᴴ z x = n⁻¹ •
      vecMulVec (poweredLeftRatio B B x z) (star (poweredLeftRatio B B x z)) := by
    ext u v
    simp only [passageBlock, Matrix.conjTranspose_apply, checkerboardSourceCrossing,
      Matrix.of_apply, checkerboardEncoderPhase_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.star_apply, poweredLeftRatio, star_mul, star_star, star_inv₀, star_natCast]
    ring
  have merge := (matrixCarrierNaturality_iff_block (successiveCarrierPassage P Q)
    (checkerboardSourceCrossing B)ᴴ μ).mp (poweredLeftRatioPassage_merge B A B hadamard P Q _ pRead qRead targetRead)
  have paired (z x : I) : passageBlock (successiveCarrierPassage P Q) z x * (J ⊗ₖ K) =
      (J ⊗ₖ K) * passageBlock L z x := by
    simp only [L, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum,
      ← Matrix.mul_kronecker_mul, pSlide, qSlide]
  apply (matrixCarrierNaturality_iff_block L (checkerboardSourceCrossing B)ᴴ D).mpr
  intro z x
  dsimp only [D, fieldPacketDecoder]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, merge, Matrix.mul_assoc, paired,
    ← Matrix.mul_assoc]

end SymPlGH.CopyPartition
