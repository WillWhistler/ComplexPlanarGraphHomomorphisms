module

public import SymPlGH.Evaluation.Odd.Record.UnitCopyFix
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentPass

/-!
# The copy of the presentation at the pairs of the new points, in the numbering of the new places (Section 15)

Lemma 15.16 (the presentation of the regular frame over the old slots with one pair for each new
point), Lemma 15.17.

* `adjoinedPresentCoord_eq`: the presentation over the adjoined frame, read on its coordinates, is the regrouping of
  the pairs and the isometries of the new codes beside the old regular frame, after the old regular coordinates of the
  old points put first (`presentOldPre`);
* `mergeCoord_places`: the merge of the new points at `c` is the merge of the numbered pairs at the pairs of the new
  places;
* `copyPresentExpr_eq`, `copyPresentExpr_fix`: **the copy `(m_c ⊗ 1)ᴴ (ι′ᴴ ⊗ 1) i` of the presentation is the copy
  `copyJList` of the new codes at the pairs of their places, after `presentOldPre`**; so a left-linear matrix fixing
  the unit copy of the new codes at their pairs fixes the copy of the presentation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section CopyPresentList

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The old regular coordinates of the old points put first**, beside the new word. -/
def presentOldPre : Matrix (Fin O.k × G.word (newSorts F G M C)) ((F.toFrob.sum G M).word C.frameWord) ℂ :=
  (O.res.ιᴴ ⊗ₖ (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) *
    (ofEquiv (oldNewEquiv F G M C O) * mat (framePermDiag F G M C O))

/-- **The presentation over the adjoined frame on its coordinates** is the regrouping of the pairs and the isometries
of the new codes beside the old regular frame, after `presentOldPre`. -/
theorem adjoinedPresentCoord_eq :
    ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))).submatrix
          (presentRegroupEquiv F G M C O lw).symm id * presentOldPre F G M C O := by
  have h1 : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI =
      ((O.res.ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresentProd F G M C O Pcar emb lw eI := by
    have e : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      ((O.res.ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
          id ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) := by
      ext ⟨a, w⟩ ⟨b, w'⟩
      rfl
    rw [e]
    exact Matrix.submatrix_mul_equiv _ _ _ _ _
  have h2 : ((O.res.ι ⊗ₖ (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ℂ))ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
          (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
          (Equiv.prodAssoc _ _ _).symm) =
      (O.res.ιᴴ ⊗ₖ
        (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
            Fine.wordTy Yl (newCellWord F G M C lw))
          ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
            Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
        (presentRegroupEquiv F G M C O lw).symm id := by
    ext ⟨⟨a, f⟩, w⟩ ⟨t, g, w'⟩
    simp only [Matrix.mul_apply, ofEquiv_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Equiv.prodAssoc_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    have e : (presentRegroupEquiv F G M C O lw).symm ((a, f), w) =
        (a, (((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).symm f, w)) := rfl
    rw [Matrix.submatrix_apply, e]
    show _ = star (O.res.ι t a) * (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)
        (((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).symm f, w) (g, w')
    rw [Matrix.one_apply]
    obtain ⟨f, rfl⟩ := ((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).surjective f
    rw [Equiv.symm_apply_apply]
    simp only [(Equiv.injective _).eq_iff]
    by_cases hw : w = w' <;> by_cases hf : g = f <;> simp [hw, hf, eq_comm]
  have h3 : (O.res.ιᴴ ⊗ₖ
        (1 : Matrix ((Fin (newSorts F G M C).length → F.X false × F.X true) ×
            Fine.wordTy Yl (newCellWord F G M C lw))
          ((Fin (newSorts F G M C).length → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
        (O.res.ιᴴ ⊗ₖ (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have h0 : adjoinedPresentProd F G M C O Pcar emb lw eI =
      ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
          (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
          (Equiv.prodAssoc _ _ _).symm) *
        (((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
          (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
        (ofEquiv (oldNewEquiv F G M C O) * mat (framePermDiag F G M C O))) := by
    unfold adjoinedPresentProd
    simp only [Matrix.mul_assoc]
  rw [h1, h0, ← Matrix.mul_assoc, h2, submatrix_id_mul_right, ← Matrix.mul_assoc, h3, Matrix.mul_assoc,
    ← submatrix_id_mul_right]
  rfl

/-- The merges of pairs numbered along an equality of lengths. -/
theorem mergeCoordOn_finCast {p p' : ℕ} (h : p = p') (c : Fin p' → PositionPair F O) :
    mergeCoordOn F O p (fun i => c (Fin.cast h i)) =
      (mergeCoordOn F O p' c).submatrix
        ((Equiv.refl (Fin O.k)).prodCongr ((finCongr h).arrowCongr (Equiv.refl _))) id := by
  subst h
  rfl

/-- **The merge of the new points at `c` is the merge of the numbered pairs at the pairs of the new places.** -/
theorem mergeCoord_places (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) (a : Fin O.k)
    (f : (Σ t, C.X (Sum.inr t)) → F.X false × F.X true) (b : Fin O.k) :
    mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c (a, f) b =
      mergeCoordOn F O (newSorts F G M C).length (fun i => c (newPlaces F G M C i))
        (a, fun i => f (newPlaces F G M C i)) b := by
  have h := congrFun (congrFun (mergeCoordOn_finCast F O (List.length_ofFn (f := fun i =>
    (newPoint F G M C i).1)) (c ∘ C.newEnum.symm))
    (a, fun i => f (newPlaces F G M C i))) b
  rw [mergeCoord_eq]
  exact h.symm

/-- **The copy of the presentation at `c` is the copy of the new codes at the pairs of their places**, after
`presentOldPre`. -/
theorem copyPresentExpr_eq (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) :
    (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
      (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI) =
      copyJList F G O Pcar emb lw eI (newSorts F G M C) (fun i => c (newPlaces F G M C i)) *
        presentOldPre F G M C O := by
  have hm : (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) =
      (mergeCoordOn F O (newSorts F G M C).length (fun i => c (newPlaces F G M C i)) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)).submatrix
        (((Equiv.refl (Fin O.k)).prodCongr
        ((newPlaces F G M C).arrowCongr (Equiv.refl _)).symm).prodCongr
        (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw)))) id := by
    ext ⟨⟨a, f⟩, w⟩ ⟨b, w'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply]
    rw [mergeCoord_places]
    rfl
  rw [adjoinedPresentCoord_eq, ← Matrix.mul_assoc, hm, Matrix.conjTranspose_submatrix]
  refine congrArg (· * _) ?_
  rw [show ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (regroupMat Pcar I lw eI (newSorts F G M C) *
      listEmb emb (newSorts F G M C))).submatrix (presentRegroupEquiv F G M C O lw).symm id =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (regroupMat Pcar I lw eI (newSorts F G M C) *
        listEmb emb (newSorts F G M C))).submatrix (Equiv.prodAssoc _ _ _) id).submatrix
        (((Equiv.refl (Fin O.k)).prodCongr ((newPlaces F G M C).arrowCongr (Equiv.refl _)).symm).prodCongr
        (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw)))) id from rfl,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  unfold copyJList
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

include M in
/-- **A left-linear matrix fixing the unit copy of the new codes at the pairs of their places fixes the copy of the
presentation at `c`.** -/
theorem copyPresentExpr_fix (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O)
    {H : Matrix (Fin O.k × Fine.wordTy Yl (newCellWord F G M C lw)) (Fin O.k × Fine.wordTy Yl (newCellWord F G M C lw))
      ℂ}
    (hH : Fine.LeftLin (F.compMulOf O.sort O.res.ι) H)
    (hU : H * unitCopy F G O Pcar emb lw eI (newSorts F G M C) (fun i => c (newPlaces F G M C i)) =
      unitCopy F G O Pcar emb lw eI (newSorts F G M C) (fun i => c (newPlaces F G M C i))) :
    H * ((mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
      (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI)) =
      (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
      (((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        adjoinedPresent F G M C O Pcar emb lw eI) := by
  rw [copyPresentExpr_eq, ← Matrix.mul_assoc, copyJList_fix F G M O Pcar emb lw eI _ _ hH hU]

end CopyPresentList

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
