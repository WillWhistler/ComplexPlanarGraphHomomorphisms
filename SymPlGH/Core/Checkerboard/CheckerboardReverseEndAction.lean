module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderMate
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks
public import SymPlGH.Core.SuccessiveCarrierPassage

/-!
# The reverse endomorphism cable of a COPY passage

A base colour crosses the dual rail first, then the original
rail. On endomorphisms the resulting block multiplies on the
left and the right by the two row projections. This order gives
the naturality of right evaluation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix ChannelProjection
open scoped Matrix Classical Kronecker

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] in
/-- The block of the mate passage at `(z, y)` is the transpose of the block of `L` at `(y, z)`. -/
theorem checkerboardMatePassage_block (L : Matrix (C × I) (I × C) ℂ) (z y : I) :
    passageBlock (checkerboardMatePassage L) z y = (passageBlock L y z)ᵀ := rfl

omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] in
/-- Taking the mate passage twice gives the passage back. -/
theorem checkerboardMatePassage_mate (L : Matrix (C × I) (I × C) ℂ) :
    checkerboardMatePassage (checkerboardMatePassage L) = L := by
  ext ⟨i,z⟩ ⟨y,j⟩
  rfl

/-- Turning the original rectangle interchanges the two resolutions
and takes the transpose of each corresponding projection. -/
theorem CheckerboardBlockProjections.matePassage {L : Matrix (C × I) (I × C) ℂ}
    (laws : CheckerboardBlockProjections L) :
    CheckerboardBlockProjections (checkerboardMatePassage L) := by
  constructor
  · intro z y
    rw [checkerboardMatePassage_block]
    exact (laws.hermitian y z).transpose
  · intro z y w
    rw [checkerboardMatePassage_block, checkerboardMatePassage_block, ← Matrix.transpose_mul,
      laws.columnProduct]
    by_cases same : y = w
    · subst w
      simp only [ite_true]
    · simp [same, Ne.symm same]
  · intro y z w
    rw [checkerboardMatePassage_block, checkerboardMatePassage_block, ← Matrix.transpose_mul,
      laws.rowProduct]
    by_cases same : z = w
    · subst w
      simp only [ite_true]
    · simp [same, Ne.symm same]
  · intro z
    simp only [checkerboardMatePassage_block, ← Matrix.transpose_sum, laws.columnSum,
      Matrix.transpose_one]
  · intro y
    simp only [checkerboardMatePassage_block, ← Matrix.transpose_sum, laws.rowSum,
      Matrix.transpose_one]

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
/-- The endomorphism word has the dual coordinate first. -/
def reverseEndPassage (L : Matrix (C × I) (I × C) ℂ) :
    Matrix ((C × C) × I) (I × (C × C)) ℂ :=
  successiveCarrierPassage (checkerboardMatePassage L) L

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
/-- The reverse endomorphism passage is the mixed probe passage of the mate with itself. -/
theorem reverseEndPassage_eq_mixed (L : Matrix (C × I) (I × C) ℂ) :
    reverseEndPassage L = mixedProbePassage (checkerboardMatePassage L) (checkerboardMatePassage L) := by
  have turn : oppositeProbePassage (checkerboardMatePassage L) = L :=
    checkerboardMatePassage_mate L
  rw [mixedProbePassage, turn]
  rfl

/-- The reverse endomorphism passage of a passage with projection blocks has projection blocks. -/
theorem reverseEndPassage_blocks {L : Matrix (C × I) (I × C) ℂ}
    (laws : CheckerboardBlockProjections L) :
    CheckerboardBlockProjections (reverseEndPassage L) := by
  rw [reverseEndPassage_eq_mixed]
  exact mixedProbePassage_blocks _ _ laws.matePassage laws.matePassage

omit [DecidableEq I] [DecidableEq C] in
/-- The block of the reverse cable on matrix coordinates. -/
def reverseEndAction (L : Matrix (C × I) (I × C) ℂ) (z y : I) (A : Matrix C C ℂ) :
    Matrix C C ℂ :=
  ∑ k, passageBlock L z k * A * passageBlock L y k

omit [DecidableEq I] [DecidableEq C] in
/-- A block of the reverse endomorphism passage acts on the entries of a transposed matrix by the
    reverse endomorphism action. -/
theorem reverseEndPassage_block_mulVec
    (L : Matrix (C × I) (I × C) ℂ) (z y : I) (A : Matrix C C ℂ) :
    passageBlock (reverseEndPassage L) z y *ᵥ entries Aᵀ =
      entries (reverseEndAction L z y A)ᵀ := by
  rw [reverseEndPassage_eq_mixed, mixedProbePassage_block_mulVec, mixedProbeBlock_apply,
    reverseEndAction, Matrix.transpose_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [checkerboardMatePassage_block, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The matrix identity crosses the dual and original rails unchanged. -/
theorem reverseEndAction_one {L : Matrix (C × I) (I × C) ℂ}
    (laws : CheckerboardBlockProjections L) (z y : I) :
    reverseEndAction L z y 1 = if z = y then 1 else 0 := by
  simp only [reverseEndAction, Matrix.mul_one, laws.columnProduct]
  by_cases same : z = y <;> simp [same, laws.rowSum]

/-- Closing the intervening label composes endomorphisms in their
original order. -/
theorem reverseEndAction_mul {L : Matrix (C × I) (I × C) ℂ}
    (laws : CheckerboardBlockProjections L) (z y : I) (A B : Matrix C C ℂ) :
    (∑ k, reverseEndAction L z k A * reverseEndAction L k y B) =
      reverseEndAction L z y (A * B) := by
  let E := passageBlock L
  calc
    _ = ∑ k, ∑ v, ∑ w, E z v * A * (E k v * E k w) * B * E y w := by
      simp only [reverseEndAction, E, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k, ∑ v, E z v * A * E k v * B * E y v := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [E, laws.rowProduct]
      simp only [mul_ite, ite_mul, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    _ = ∑ v, E z v * A * (∑ k, E k v) * B * E y v := by
      rw [Finset.sum_comm]
      simp only [Matrix.sum_mul, Matrix.mul_sum]
    _ = _ := by simp only [E, laws.columnSum, Matrix.mul_one, reverseEndAction, Matrix.mul_assoc]

/-- Right evaluation intertwines the actual ordered cable. -/
theorem reverseEndAction_rightEvaluation {L : Matrix (C × I) (I × C) ℂ}
    (laws : CheckerboardBlockProjections L) (z y : I) (A : Matrix C C ℂ) :
    (∑ k, reverseEndAction L z k A * passageBlock L k y) = passageBlock L z y * A := by
  let E := passageBlock L
  calc
    _ = ∑ k, ∑ v, E z v * A * (E k v * E k y) := by
      simp only [reverseEndAction, E, Matrix.sum_mul, Matrix.mul_assoc]
    _ = ∑ k, E z y * A * E k y := by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [E, laws.rowProduct]
      rw [Finset.sum_eq_single y]
      · simp
      · intro v _ off
        simp [off]
      · simp
    _ = _ := by rw [← Matrix.mul_sum, laws.columnSum, Matrix.mul_one]

end SymPlGH.CopyPartition
