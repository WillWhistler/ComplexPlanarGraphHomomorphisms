module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
public import SymPlGH.Evaluation.Odd.Structure.MergeConjMul

/-!
# The partial merge of copies of a product (Section 15)

See Section 15.

* `sortedTailMerge_adjoint_mul`: the merges of the pairs outside `P` are isometries with orthogonal ranges;
* `sortedCopy_mul`: **the partial merge of copies of a product `A_c Old_c B_c` is the product of the partial merges**
  `(Σ (m ⊗ 1) A (m ⊗ 1)ᴴ) · sortedCopy Old · (Σ (1 ⊗ m) B (1 ⊗ m)ᴴ)` (`sum_merge_conj_mul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Y Xh : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype Xh]
  [DecidableEq Xh]

/-- **The merges of the pairs outside `P` are isometries with orthogonal ranges.** -/
theorem sortedTailMerge_adjoint_mul (cD cD' : {a // ¬ P a} → PositionPair F O) :
    (sortedTailMerge F O P W Y cD)ᴴ * sortedTailMerge F O P W Y cD' = if cD = cD' then 1 else 0 := by
  unfold sortedTailMerge
  rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (sortedTailWordEquiv F O P W Y),
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    mergeCoord_adjoint_mul]
  split_ifs
  · rw [one_kronecker_one, Matrix.submatrix_id_id]
  · rw [zero_kronecker]
    rfl

/-- The sorted tail merges are orthonormal for different choices. -/
theorem sortedTailMerge_kron_adjoint_mul (cD cD' : {a // ¬ P a} → PositionPair F O) :
    (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ))ᴴ * (sortedTailMerge F O P W Y cD' ⊗ₖ (1 : Matrix Xh Xh ℂ)) =
      if cD = cD' then 1 else 0 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    sortedTailMerge_adjoint_mul]
  split_ifs
  · exact one_kronecker_one
  · exact zero_kronecker _

/-- The sorted tail merges tensored on the left are orthonormal for different choices. -/
theorem kron_sortedTailMerge_adjoint_mul (cD cD' : {a // ¬ P a} → PositionPair F O) :
    ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ * ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD') =
      if cD = cD' then 1 else 0 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
    sortedTailMerge_adjoint_mul]
  split_ifs
  · exact one_kronecker_one
  · exact kronecker_zero _

/-- **The partial merge of copies of a product is the product of the partial merges.** -/
theorem sortedCopy_mul
    (A : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) ((Fin O.k × (W × Y)) × Xh) ℂ)
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (B : (J → PositionPair F O) → Matrix (Xh × (Fin O.k × (W × Y))) (Xh × (Fin O.k × (W × Y))) ℂ)
    (cB : {a // P a} → PositionPair F O) :
    sortedCopy F O P (fun c => A c * Old c * B c) cB =
      (∑ cD, (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) * A (sortedJoin F O P cB cD) *
          (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ))ᴴ) * sortedCopy F O P Old cB *
        (∑ cD, ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD) * B (sortedJoin F O P cB cD) *
          ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ) :=
  sum_merge_conj_mul (fun cD => sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ))
    (fun cD => (1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)
    (sortedTailMerge_kron_adjoint_mul F O P) (kron_sortedTailMerge_adjoint_mul F O P)
    (fun cD => A (sortedJoin F O P cB cD)) (fun cD => Old (sortedJoin F O P cB cD))
    (fun cD => B (sortedJoin F O P cB cD))

end SymPlGH.Evaluation.Odd.Codes
