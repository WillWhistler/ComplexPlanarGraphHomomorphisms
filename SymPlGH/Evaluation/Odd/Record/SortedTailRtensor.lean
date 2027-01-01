module

public import SymPlGH.Evaluation.Odd.Record.SortedMergedProj

/-!
# The merged family of a family beside the identity of a word (Section 15)

See Section 15.

* `sortedTailMerge_rtensor`: the merge of the pairs outside `P` beside two words carries a map `M ⊗ 1_Y` to the merge
  beside the first word carrying `M`, beside `1_Y`;
* `sum_sortedTailMerge_rtensor`: **a family of maps beside the identity of `Y` whose merged family beside the first
  word is `1 ⊗ Dm` has merged family `1 ⊗ (Dm ⊗ 1_Y)`** (the premise `hD0` of the rule from the merge of the
  transported identities of the copy words, `sum_merge_uniform`).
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
  [DecidablePred P] {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- The regrouping of the coordinates `(k, ((d, w), y))` as `(((k, d), w), y)`. -/
def tailRegroup : Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) →
    ((Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) × W) × Y :=
  fun p => (((p.1, p.2.1.1), p.2.1.2), p.2.2)

/-- **The merge beside two words carries a map beside the identity of the second word.** -/
theorem sortedTailMerge_rtensor (cD : {a // ¬ P a} → PositionPair F O) (M : Matrix (Fin O.k × W) (Fin O.k × W) ℂ) :
    sortedTailMerge F O P W Y cD * Fine.rtensorMat M Y * (sortedTailMerge F O P W Y cD)ᴴ =
      (((mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ)) * M *
        (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ))ᴴ) ⊗ₖ
          (1 : Matrix Y Y ℂ)).submatrix (tailRegroup F O P) (tailRegroup F O P) := by
  unfold sortedTailMerge
  rw [conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  ext ⟨i, ⟨d, w⟩, y⟩ ⟨i', ⟨d', w'⟩, y'⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    sortedTailWordEquiv, tailRegroup, Fine.rtensorMat, Matrix.of_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.refl_apply, Prod.map, id, Matrix.one_apply,
    Prod.mk.injEq, ite_and, Matrix.conjTranspose_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases hy : y = y'
  · subst hy
    simp only [ite_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single w' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp [hy]

/-- **The merged family of a family beside the identity of `Y`.** -/
theorem sum_sortedTailMerge_rtensor (cB : {a // P a} → PositionPair F O)
    (Jf : ({a // ¬ P a} → PositionPair F O) → Matrix (Fin O.k × W) (Fin O.k × W) ℂ)
    (Dm : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)
    (hJ : ∑ cD, (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ)) * Jf cD *
        (mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD ⊗ₖ (1 : Matrix W W ℂ))ᴴ =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ Dm).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (A : (J → PositionPair F O) → Matrix (Fin O.k × (W × Y)) (Fin O.k × (W × Y)) ℂ)
    (hA : ∀ cD, A (sortedJoin F O P cB cD) = Fine.rtensorMat (Jf cD) Y) :
    ∑ cD, sortedTailMerge F O P W Y cD * A (sortedJoin F O P cB cD) * (sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  simp only [hA, sortedTailMerge_rtensor]
  have hs : ∀ (N : ({a // ¬ P a} → PositionPair F O) → Matrix ((Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) × W)
      ((Fin O.k × ({a // ¬ P a} → F.X false × F.X true)) × W) ℂ),
      ∑ cD, (N cD ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (tailRegroup F O P) (tailRegroup F O P) =
        ((∑ cD, N cD) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (tailRegroup F O P) (tailRegroup F O P) := by
    intro N
    ext a b
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [hs, hJ]
  ext ⟨i, ⟨d, w⟩, y⟩ ⟨i', ⟨d', w'⟩, y'⟩
  simp [tailRegroup, Matrix.kroneckerMap_apply, Matrix.one_apply]

end SymPlGH.Evaluation.Odd.Codes
