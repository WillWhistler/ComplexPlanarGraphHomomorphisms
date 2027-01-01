module

public import SymPlGH.Core.CalibratedSourceCubeUndoubling
public import SymPlGH.Core.PoweredSourceCubeRangeOverlap
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The prescribed source cube on an occupied power range

The two physical ratio reads are taken at their original
colours before the orders of the source strands are exchanged.
The common overlap is cancelled on the carrier, after applying
the first-source cube on the matrix host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X : Type*} [Fintype C] [Fintype X]

local notation "n" => (Fintype.card C : ℂ)

/-- The two compressed passage reads on the right carrier.
The second read passes through the original normalized power map,
so its extra denominator is the old colour count times the class width. -/
structure PoweredRangePassageReads (A B D : Matrix C C ℂ) (J : Matrix C X ℂ)
    (width : ℕ) (L R : Matrix (X × C) (C × X) ℂ) : Prop where
  left : ∀ k z,
    let v := Jᴴ *ᵥ poweredLeftRatio A B z k
    passageBlock L k z = n⁻¹ • vecMulVec v (star v)
  right : ∀ l w,
    let v := Jᴴ *ᵥ (Dᴴ *ᵥ poweredRightRatio A B w l)
    passageBlock R l w = ((n^2) * (width : ℂ))⁻¹ • vecMulVec v (star v)

/-- The original occupied charts support each ratio entirely or
annihilate it. The support tests belong to different shores. -/
structure PoweredRangeRatioSupports (A B : Matrix C C ℂ) (J K : Matrix C X ℂ) : Prop where
  left : ∀ z k,
    (J * Jᴴ) *ᵥ poweredLeftRatio A B z k = poweredLeftRatio A B z k ∨
      (J * Jᴴ) *ᵥ poweredLeftRatio A B z k = 0
  right : ∀ w l,
    (K * Kᴴ) *ᵥ poweredRightRatio A B w l = poweredRightRatio A B w l ∨
      (K * Kᴴ) *ᵥ poweredRightRatio A B w l = 0

/-- The actual ratio-block scales calibrate the second source in
an unnormalized pair of verification vectors. -/
theorem poweredSourceCube_calibration_of_rangeReads
    (A B D : Matrix C C ℂ) (J K : Matrix C X ℂ) (width : ℕ)
    (L R : Matrix (X × C) (C × X) ℂ) (orderLive : n ≠ 0) (widthLive : (width : ℂ) ≠ 0)
    (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (quotient : ∀ i j, A i j = D i j * B i j) (unit : ∀ i j, star (D i j) * D i j = 1)
    (rightSupport : D * (J * Jᴴ) = D) (leftSupport : (K * Kᴴ) * D = D)
    (leftGram : D * Dᴴ = (n * (width : ℂ)) • (K * Kᴴ))
    (ratio : PoweredRangeRatioSupports A B J K)
    (read : PoweredRangePassageReads A B D J width L R) (f c k l : C) :
    (∑ a : C × C, checkerboardSourceCrossing A (f,c) a *
      (star (poweredRightVerification J c) ⬝ᵥ
        ((passageBlock L k a.2 * passageBlock R l a.1) *ᵥ poweredLeftVerification D J f))) =
    (star (poweredRightVerification J c) ⬝ᵥ poweredLeftVerification D J f) *
      checkerboardSourceCrossing B (f,c) (l,k) := by
  have test (w z : C) :
      (star (poweredRightVerification J c) ⬝ᵥ
        ((passageBlock L k z * passageBlock R l w) *ᵥ poweredLeftVerification D J f)) =
          (n^2)⁻¹ * poweredSourceCubeOverlap A B D f c z k w l := by
    rw [read.left, read.right, poweredCubeOverlap_eq_twoRatios]
    exact poweredVerification_twoBlocks D J K width orderLive widthLive rightSupport leftSupport
      leftGram _ _ (ratio.left z k) (ratio.right w l) f c
  rw [poweredVerification_overlap D J rightSupport, Fintype.sum_prod_type]
  simp only [test]
  simp only [mul_left_comm _ (n^2)⁻¹, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    poweredSourceCubeOverlap_calibrated A B D aHadamard bHadamard quotient unit]
  rw [← mul_assoc (n^2)⁻¹, ← mul_assoc (n^2)⁻¹, inv_mul_cancel₀ (pow_ne_zero _ orderLive), one_mul]

/-- A first-source matrix-host cube descends to the prescribed
second source at the occupied power range. The verified row and
column tests refer to the original colour labels, without a
change of either the source tables or the right carrier chart. -/
theorem checkerboardSourceCube_of_poweredRangeReads
    [DecidableEq X]
    (A B D : Matrix C C ℂ) (J K : Matrix C X ℂ) (width : ℕ)
    (L R : Matrix (X × C) (C × X) ℂ) (orderLive : n ≠ 0) (widthLive : (width : ℂ) ≠ 0)
    (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (quotient : ∀ i j, A i j = D i j * B i j) (unit : ∀ i j, star (D i j) * D i j = 1)
    (rightSupport : D * (J * Jᴴ) = D) (leftSupport : (K * Kᴴ) * D = D)
    (leftGram : D * Dᴴ = (n * (width : ℂ)) • (K * Kᴴ))
    (ratio : PoweredRangeRatioSupports A B J K)
    (read : PoweredRangePassageReads A B D J width L R)
    (lMatch : ∀ f k, passageBlock L k f *ᵥ poweredLeftVerification D J f =
      if k = f then poweredLeftVerification D J f else 0)
    (rMatch : ∀ c k, passageBlock R k c *ᵥ poweredRightVerification J c =
      if k = c then poweredRightVerification J c else 0)
    (rightBlocks : CheckerboardBlockProjections R)
    (host :
      successiveCablePassage (mixedProbePassage L L) (mixedProbePassage R R) *
        (checkerboardSourceCrossing A ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) =
      ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ checkerboardSourceCrossing A) *
        successiveCablePassage (mixedProbePassage R R) (mixedProbePassage L L)) :
    successiveCablePassage L R * (checkerboardSourceCrossing A ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing B) * successiveCablePassage R L := by
  apply checkerboardSourceCube_of_calibratedHost L R (checkerboardSourceCrossing A)
    (checkerboardSourceCrossing B) (poweredLeftVerification D J) (poweredRightVerification J)
    lMatch rMatch rightBlocks.hermitian _ _ host
  · intro f c
    rw [poweredVerification_overlap D J rightSupport]
    intro zero
    exact zero_ne_one <| by rw [← unit f c, zero, zero_mul]
  · exact poweredSourceCube_calibration_of_rangeReads A B D J K width L R orderLive widthLive
      aHadamard bHadamard quotient unit rightSupport leftSupport leftGram ratio read

end SymPlGH.CopyPartition
