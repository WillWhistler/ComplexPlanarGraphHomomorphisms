module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedTail
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCopyCable

/-!
# The cable of the frame with the pairs is natural for the compression from the copies at the bundle pairs
(Section 15)

See Section 15.

For a type of pairs `J` numbered with the pairs of `P` first (`sortedEnum P`) and a map `X` of the frame with the
pairs `J` that commutes only with the left multiplications by the elements independent of the pairs outside `P`
(`adjoinedTailConst`):

* `sortedWord_comm`: `X`, read with the points of the pairs outside `P` in the word (`sortedWordEquiv`), commutes with
  every left multiplication of the frame with the pairs of `P` (`comm_adjoinedSplit`);
* `pairsCompressAssoc_sorted`: the compression over `J` is the compression over the pairs of `P` with the other points
  in the word, read through `sortedCableEquiv`;
* `pairsCable_natural_sorted`: **a cable carrying the merges of all the pairs to copies is natural for the compression
  of `X` when the partial merges of the copies over the pairs outside `P` (`sortedCopy`) are natural for the summands
  at the pairs of `P`** (`pairsCable_natural_of_merges_copies` at the pairs of `P`, `sortedCable_merge`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

/-- A cable natural for a matrix is natural for its reading through an equivalence of the coordinates. -/
theorem cable_natural_reindex_equiv {B B' Z : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    [Fintype Z] [DecidableEq Z] (σ : B ≃ B') (Old : Matrix (B × Z) (Z × B) ℂ) (C : Matrix B B ℂ)
    (h : Old * ((1 : Matrix Z Z ℂ) ⊗ₖ C) = (C ⊗ₖ (1 : Matrix Z Z ℂ)) * Old) :
    Old.submatrix (σ.symm.prodCongr (Equiv.refl Z)) ((Equiv.refl Z).prodCongr σ.symm) *
        ((1 : Matrix Z Z ℂ) ⊗ₖ C.submatrix σ.symm σ.symm) =
      (C.submatrix σ.symm σ.symm ⊗ₖ (1 : Matrix Z Z ℂ)) *
        Old.submatrix (σ.symm.prodCongr (Equiv.refl Z)) ((Equiv.refl Z).prodCongr σ.symm) := by
  have e1 : ((1 : Matrix Z Z ℂ) ⊗ₖ C.submatrix σ.symm σ.symm) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ C).submatrix ((Equiv.refl Z).prodCongr σ.symm) ((Equiv.refl Z).prodCongr σ.symm) := by
    ext ⟨z, b⟩ ⟨z', b'⟩
    rfl
  have e2 : (C.submatrix σ.symm σ.symm ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (C ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (σ.symm.prodCongr (Equiv.refl Z)) (σ.symm.prodCongr (Equiv.refl Z)) := by
    ext ⟨b, z⟩ ⟨b', z'⟩
    rfl
  rw [e1, e2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Y Xh : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype Xh]
  [DecidableEq Xh]

/-- The reading through `sortedWordEquiv` is the reading through `adjoinedTailWordEquiv` after renaming the labels
of the last pairs by `sortedTailEquiv`. -/
def sortedTailRename (W Y : Type) :
    (F.Tup (adjoinedSort F O (Fintype.card {a // P a})) × (({a // ¬ P a} → F.X false × F.X true) × W)) × Y ≃
      (F.Tup (adjoinedSort F O (Fintype.card {a // P a})) × (F.Tup (pairSorts (Fintype.card {a // ¬ P a})) × W)) × Y :=
  ((Equiv.refl _).prodCongr ((sortedTailEquiv F P).symm.prodCongr (Equiv.refl W))).prodCongr (Equiv.refl Y)

/-- The identification of the sorted word is the renaming of the sorted tail followed by the identification of the
adjoined tail word. -/
theorem sortedWordEquiv_eq :
    sortedWordEquiv F O P W Y =
      (sortedTailRename F O P W Y).trans (adjoinedTailWordEquiv F O (card_sorted_add P).symm W Y) := by
  ext ⟨⟨z, d, w⟩, y⟩ <;> rfl

/-- **The map read with the points of the pairs outside `P` in the word commutes with the frame of the pairs of
`P`**, when it commutes with the left multiplications by the elements independent of the pairs outside `P`. -/
theorem sortedWord_comm
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ v : F.Tup (adjoinedSort F O (Fintype.card {a // P a})) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) (adjoinedTailConst F O (card_sorted_add P).symm v)
          ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
          (adjoinedTailConst F O (card_sorted_add P).symm v) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (v : F.Tup (adjoinedSort F O (Fintype.card {a // P a})) → ℂ) :
    ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card {a // P a}))) v ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y) =
      X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y) *
        ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card {a // P a}))) v ⊗ₖ
          (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) := by
  have h := comm_adjoinedSplit F O (card_sorted_add P).symm X hX v
  set ρ := sortedTailRename F O P W Y
  have eX : X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y) =
      (X.submatrix (adjoinedTailWordEquiv F O (card_sorted_add P).symm W Y)
        (adjoinedTailWordEquiv F O (card_sorted_add P).symm W Y)).submatrix ρ ρ := by
    rw [sortedWordEquiv_eq, Matrix.submatrix_submatrix]
    rfl
  have eL : ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card {a // P a}))) v ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) =
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card {a // P a}))) v ⊗ₖ
        (1 : Matrix (F.Tup (pairSorts (Fintype.card {a // ¬ P a})) × W)
          (F.Tup (pairSorts (Fintype.card {a // ¬ P a})) × W) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix ρ ρ := by
    ext ⟨⟨z, d, w⟩, y⟩ ⟨⟨z', d', w'⟩, y'⟩
    simp only [ρ, sortedTailRename, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk.injEq, (sortedTailEquiv F P).symm.injective.eq_iff]
  rw [eX, eL, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/-- **The compression over `J` in the sorted numbering**, on the tensor of the two words, is the compression over the
pairs of `P` with the other points in the word, read through `sortedCableEquiv`. -/
theorem pairsCompressAssoc_sorted
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ) :
    pairsCompressAssoc F O J (sortedEnum P) X =
      (pairsCompressAssoc F O {a // P a} (Fintype.equivFin _)
        (X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y))).submatrix
        (sortedCableEquiv F O P W Y).symm (sortedCableEquiv F O P W Y).symm := by
  unfold pairsCompressAssoc
  rw [pairsCompress_sorted F O P X, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix]
  rfl

/-- **The cable of the frame with the pairs `J` is natural for the compression of `X` from the copies at the pairs of
`P`** (Section 15): a cable carrying the merges of all the pairs to copies `Old c`, with the partial
merges `sortedCopy Old cB` of the copies over the pairs outside `P` natural for the summands at the pairs of `P` of
`X` read with the other points in the word, is natural for the compression of `X`, when `X` commutes with the left
multiplications by the elements independent of the pairs outside `P`. -/
theorem pairsCable_natural_sorted
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ v : F.Tup (adjoinedSort F O (Fintype.card {a // P a})) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) (adjoinedTailConst F O (card_sorted_add P).symm v)
          ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J)))
          (adjoinedTailConst F O (card_sorted_add P).symm v) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)))
    (Old' : Matrix (((Fin O.k × (J → F.X false × F.X true)) × (W × Y)) × Xh)
      (Xh × ((Fin O.k × (J → F.X false × F.X true)) × (W × Y))) ℂ)
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (merge : ∀ c : J → PositionPair F O,
      Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mergeCoord F O J (sortedEnum P) c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))) =
        ((mergeCoord F O J (sortedEnum P) c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old c)
    (rule : ∀ cB : {a // P a} → PositionPair F O,
      sortedCopy F O P Old cB * ((1 : Matrix Xh Xh ℂ) ⊗ₖ pairsSummand F O {a // P a} (Fintype.equivFin _)
          (X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y)) cB) =
        (pairsSummand F O {a // P a} (Fintype.equivFin _)
          (X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y)) cB ⊗ₖ (1 : Matrix Xh Xh ℂ)) *
          sortedCopy F O P Old cB) :
    Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ pairsCompressAssoc F O J (sortedEnum P) X) =
      (pairsCompressAssoc F O J (sortedEnum P) X ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old' := by
  have hB := pairsCable_natural_of_merges_copies F O {a // P a} (Fintype.equivFin _)
    (X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y)) (sortedWord_comm F O P X hX)
    (sortedCopy F O P Old)
    (Old'.submatrix ((sortedCableEquiv F O P W Y).prodCongr (Equiv.refl Xh))
      ((Equiv.refl Xh).prodCongr (sortedCableEquiv F O P W Y)))
    (sortedCable_merge F O P Old' Old merge) rule
  have h := cable_natural_reindex_equiv (sortedCableEquiv F O P W Y) _ _ hB
  rw [pairsCompressAssoc_sorted F O P X]
  have eO : (Old'.submatrix ((sortedCableEquiv F O P W Y).prodCongr (Equiv.refl Xh))
      ((Equiv.refl Xh).prodCongr (sortedCableEquiv F O P W Y))).submatrix
        ((sortedCableEquiv F O P W Y).symm.prodCongr (Equiv.refl Xh))
        ((Equiv.refl Xh).prodCongr (sortedCableEquiv F O P W Y).symm) = Old' := by
    rw [Matrix.submatrix_submatrix]
    ext ⟨i, x⟩ ⟨x', j⟩
    simp
  rw [eO] at h
  exact h

end SymPlGH.Evaluation.Odd.Codes
