module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedRanges
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedTail
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPatternCentral

/-!
# The range of the merge of the bundle pairs as a left multiplication of the frame with all the pairs (Section 15)

Lemma 15.17 and Section 13.

For a type of pairs `J` numbered with the pairs of `P` first (`sortedEnum P`):

* `kron_one_submatrix_trans`: a map beside the identity, read through an equivalence followed by a relabelling of the
  identity factor, is the map beside the identity read through the equivalence;
* `mergeCoord_bundle_range`: **the range of the merge of the pairs of `P` at `c_B`, beside the identity on the points of
  the other pairs, is the compression of the left multiplication by the pattern of the pairs of `P`**, an element of the
  frame with all the pairs that does not depend on the other pairs (`adjoinedTailConst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

/-- Reading `M ⊗ 1` through an identification followed by a bijection of the second factor is reading `M ⊗ 1` through
the identification alone. -/
theorem kron_one_submatrix_trans {A A' T T' : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
    (M : Matrix A A ℂ) (s : A' ≃ A × T') (f : T' ≃ T) :
    (M ⊗ₖ (1 : Matrix T T ℂ)).submatrix (s.trans ((Equiv.refl A).prodCongr f))
        (s.trans ((Equiv.refl A).prodCongr f)) =
      (M ⊗ₖ (1 : Matrix T' T' ℂ)).submatrix s s := by
  ext x y
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, f.injective.eq_iff]

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P]

/-- **The range of the merge of the pairs of `P` beside the identity on the other points is the compressed left
multiplication by the pattern of the pairs of `P`** (Section 15). -/
theorem mergeCoord_bundle_range (cB : {a // P a} → PositionPair F O) :
    ((mergeCoord F O {a // P a} (Fintype.equivFin _) cB * (mergeCoord F O {a // P a} (Fintype.equivFin _) cB)ᴴ) ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix
        (sortedColEquiv P (F.X false × F.X true) O.k) (sortedColEquiv P (F.X false × F.X true) O.k) =
      (adjoinedIota F O J (sortedEnum P))ᴴ * leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
        (adjoinedTailConst F O (card_sorted_add P).symm
          (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm))) *
        adjoinedIota F O J (sortedEnum P) := by
  set α := (adjoinedSplit F O (card_sorted_add P).symm).trans ((Equiv.refl _).prodCongr (sortedTailEquiv F P))
  set σ := sortedColEquiv P (F.X false × F.X true) O.k
  have hL : leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
      (adjoinedTailConst F O (card_sorted_add P).symm
        (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm))) =
      (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card {a // P a})))
        (allPairsValue F O (Fintype.card {a // P a}) (cB ∘ (Fintype.equivFin {a // P a}).symm)) ⊗ₖ
        (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)).submatrix α α := by
    rw [leftMulM_adjoinedTailConst, kron_one_submatrix_trans]
  have hB := mergeCoord_range_eq_leftMulM F O {a // P a} (Fintype.equivFin _) cB (allPairs_central F O _ _)
  rw [adjoinedIota_sorted, hL, hB, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    ← Matrix.submatrix_mul _ _ _ (⇑α) _ α.bijective, ← Matrix.submatrix_mul _ _ _ (⇑α) _ α.bijective,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Codes
