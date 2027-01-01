module

public import SymPlGH.Core.PoweredSourceCubeFromRanges

/-!
# Matched verification on an occupied power range

The original row and column lie in the corresponding diagonal
blocks. Column orthogonality gives the other verification
identities, with the lengths computed before normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {C X : Type*} [Fintype C] [Fintype X]

local notation "n" => (Fintype.card C : ℂ)

private theorem chartInner (J : Matrix C X ℂ) (u v : C → ℂ) :
    star (Jᴴ *ᵥ u) ⬝ᵥ (Jᴴ *ᵥ v) = star u ⬝ᵥ ((J * Jᴴ) *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

private theorem power_diagonal (D : Matrix C C ℂ) (unit : ∀ i j, star (D i j) * D i j = 1) (f c : C) :
    (D * Dᴴ) f f = n ∧ (Dᴴ * D) c c = n := by
  constructor
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm (D f _), unit,
      Finset.sum_const, Finset.card_univ, nsmul_one]
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unit, Finset.sum_const, Finset.card_univ, nsmul_one]

private theorem column_match [DecidableEq X] {M : Matrix (X × C) (C × X) ℂ}
    (blocks : CheckerboardBlockProjections M) (u : C → X → ℂ)
    (diagonal : ∀ c, passageBlock M c c *ᵥ u c = u c) (c k : C) :
    passageBlock M k c *ᵥ u c = if k = c then u c else 0 := by
  by_cases same : k = c
  · simpa [same] using diagonal c
  · have step := congrArg (fun N : Matrix X X ℂ => N *ᵥ u c) (blocks.columnProduct c k c)
    simpa only [ite_eq_right same, ← Matrix.mulVec_mulVec, diagonal, Matrix.zero_mulVec] using step

/-- With their original colour labels, the verification columns
are picked out by the left and right occupied passage blocks. -/
theorem poweredRangeVerification_matched [DecidableEq X]
    (A B D : Matrix C C ℂ) (J : Matrix C X ℂ) (width : ℕ)
    (L R : Matrix (X × C) (C × X) ℂ) (orderLive : n ≠ 0) (widthLive : (width : ℂ) ≠ 0)
    (bHadamard : B.IsHadamard)
    (quotient : ∀ i j, A i j = D i j * B i j) (unit : ∀ i j, star (D i j) * D i j = 1)
    (rightIso : Jᴴ * J = 1) (rightSupport : D * (J * Jᴴ) = D)
    (rightGram : Dᴴ * D = (n * (width : ℂ)) • (J * Jᴴ))
    (read : PoweredRangePassageReads A B D J width L R)
    (leftBlocks : CheckerboardBlockProjections L) (rightBlocks : CheckerboardBlockProjections R) :
    (∀ f k, passageBlock L k f *ᵥ poweredLeftVerification D J f =
      if k = f then poweredLeftVerification D J f else 0) ∧
    (∀ c l, passageBlock R l c *ᵥ poweredRightVerification J c =
      if l = c then poweredRightVerification J c else 0) := by
  have bUnit (i j : C) : star (B i j) * B i j = 1 :=
    Unitary.star_mul_self_of_mem (bHadamard.apply_mem i j)
  have leftRatio (f : C) : poweredLeftRatio A B f f = Dᴴ *ᵥ Pi.single f 1 := by
    funext j
    rw [poweredLeftRatio, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.conjTranspose_apply,
      quotient, star_mul]
    calc
      _ = star (D f j) * (star (B f j) * B f j) := by ring
      _ = _ := by rw [bUnit, mul_one]
  have rightRatio (c : C) : poweredRightRatio A B c c = D *ᵥ Pi.single c 1 := by
    funext i
    rw [poweredRightRatio, Matrix.mulVec_single_one, Matrix.col_apply, quotient, mul_assoc,
      Unitary.mul_star_self_of_mem (bHadamard.apply_mem i c), mul_one]
  have rightAdj : (J * Jᴴ) * Dᴴ = Dᴴ := by
    have h := congrArg Matrix.conjTranspose rightSupport
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have leftNorm (f : C) : star (poweredLeftVerification D J f) ⬝ᵥ poweredLeftVerification D J f = n := by
    rw [poweredLeftVerification, chartInner, Matrix.mulVec_mulVec, rightAdj,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Pi.star_single, star_one, single_one_dotProduct,
      Matrix.mulVec_single_one, Matrix.col_apply]
    exact (power_diagonal D unit f f).1
  have rightNorm (c : C) : (width : ℂ) *
      (star (poweredRightVerification J c) ⬝ᵥ poweredRightVerification J c) = 1 := by
    rw [poweredRightVerification, chartInner, Pi.star_single, star_one, single_one_dotProduct,
      Matrix.mulVec_single_one, Matrix.col_apply]
    have h := (power_diagonal D unit c c).2
    rw [rightGram, Matrix.smul_apply, smul_eq_mul, mul_assoc] at h
    exact mul_left_cancel₀ orderLive (h.trans (mul_one _).symm)
  have rightVector (c : C) : Jᴴ *ᵥ (Dᴴ *ᵥ poweredRightRatio A B c c) =
      (n * (width : ℂ)) • poweredRightVerification J c := by
    rw [rightRatio, Matrix.mulVec_mulVec (Pi.single c 1) Dᴴ D, rightGram, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, rightIso, Matrix.one_mul, poweredRightVerification]
  have act (v : X → ℂ) (s : ℂ) : (s • vecMulVec v (star v)) *ᵥ v =
      (s * (star v ⬝ᵥ v)) • v := by
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    funext j
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    ring
  constructor
  · apply column_match leftBlocks
    intro f
    rw [read.left, leftRatio]
    change (n⁻¹ • vecMulVec (poweredLeftVerification D J f) (star (poweredLeftVerification D J f))) *ᵥ _ = _
    rw [act, leftNorm, inv_mul_cancel₀ orderLive, one_smul]
  · apply column_match rightBlocks
    intro c
    rw [read.right, rightVector, show star ((n * (width : ℂ)) • poweredRightVerification J c) =
      (n * (width : ℂ)) • star (poweredRightVerification J c) by simp]
    have scale (v : X → ℂ) : ((n^2 * (width : ℂ))⁻¹ •
        vecMulVec ((n * (width : ℂ)) • v) ((n * (width : ℂ)) • star v)) =
        (width : ℂ) • vecMulVec v (star v) := by
      ext i j
      simp only [Matrix.smul_apply, Pi.smul_apply, vecMulVec_apply, smul_eq_mul]
      field_simp [orderLive, widthLive]
    rw [scale, act, rightNorm, one_smul]

/-- The prescribed power-range source cube, with the verification
conditions read from the occupied Gram and the two COPY block arrays. -/
theorem checkerboardSourceCube_of_poweredRanges [DecidableEq X]
    (A B D : Matrix C C ℂ) (J K : Matrix C X ℂ) (width : ℕ)
    (L R : Matrix (X × C) (C × X) ℂ) (orderLive : n ≠ 0) (widthLive : (width : ℂ) ≠ 0)
    (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (quotient : ∀ i j, A i j = D i j * B i j) (unit : ∀ i j, star (D i j) * D i j = 1)
    (rightIso : Jᴴ * J = 1) (rightSupport : D * (J * Jᴴ) = D) (leftSupport : (K * Kᴴ) * D = D)
    (rightGram : Dᴴ * D = (n * (width : ℂ)) • (J * Jᴴ))
    (leftGram : D * Dᴴ = (n * (width : ℂ)) • (K * Kᴴ))
    (ratio : PoweredRangeRatioSupports A B J K)
    (read : PoweredRangePassageReads A B D J width L R)
    (leftBlocks : CheckerboardBlockProjections L) (rightBlocks : CheckerboardBlockProjections R)
    (host :
      successiveCablePassage (mixedProbePassage L L) (mixedProbePassage R R) *
        (checkerboardSourceCrossing A ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) =
      ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ checkerboardSourceCrossing A) *
        successiveCablePassage (mixedProbePassage R R) (mixedProbePassage L L)) :
    successiveCablePassage L R * (checkerboardSourceCrossing A ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ checkerboardSourceCrossing B) * successiveCablePassage R L := by
  obtain ⟨lMatch, rMatch⟩ := poweredRangeVerification_matched A B D J width L R orderLive widthLive
    bHadamard quotient unit rightIso rightSupport rightGram read leftBlocks rightBlocks
  exact checkerboardSourceCube_of_poweredRangeReads A B D J K width L R orderLive widthLive
    aHadamard bHadamard quotient unit rightSupport leftSupport leftGram ratio read lMatch rMatch rightBlocks host

end SymPlGH.CopyPartition
