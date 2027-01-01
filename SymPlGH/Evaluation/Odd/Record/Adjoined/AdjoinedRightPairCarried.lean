module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairNew
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame
/-!
# The pairs of the adjoined frame act from the right through the presentation (Section 15)

Lemmas 13.19 and 15.17.

* `FrameChain.placeMulR_append_right`, `FrameChain.presMid_placeMulR_pair`: at a place of the second part of an
  appended word the right multiplication is that of the second part beside the identity of the first; the
  presentation on the pairs of a list carries the right action of a point of a pair to the right multiplication of the
  word at the place of the pair by the image of the point (`FrameChain.pair_new_r`), at the codes where the right
  relation holds (`RelRightOn`);
* `FrameChain.rightActM_sum_smul`, `FrameChain.placeMulR_sum_smul`: both sides are linear in the function of the pair;
* `FrameChain.permDiag_pair_commR`, `FrameChain.pairsRight_cast`: the permutation of the places, and the renumbering of
  the pairs;
* `FrameChain.presentFrame_rightMul_pairPt`, `FrameChain.pairRightCarried`: **the functions of a pair of the adjoined
  frame act from the right through the presentation**: the right action through the inverse passage of the frame
  through the cell word of the new points is carried to the right multiplication of the frame word, at the place of
  the new point of the pair, by the image of the function (`FrameChain.PairRightCarried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section PresMidPair

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The right multiplication at a place of the second part of an appended word** is that of the second part beside
the identity of the first. -/
theorem placeMulR_append_right {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) (u r : List ρ) (j : ℕ)
    (hj : j < r.length) (hj' : j + u.length < (u ++ r).length) (c : ρ) (h : r.get ⟨j, hj⟩ = c)
    (h' : (u ++ r).get ⟨j + u.length, hj'⟩ = c) (ξ : (Φ.code c).H → ℂ) :
    Φ.placeMulR (u ++ r) ⟨j + u.length, hj'⟩ c h' ξ = wordKron (Φ.wordProj u) (Φ.placeMulR r ⟨j, hj⟩ c h ξ) := by
  ext x z
  obtain ⟨x₁, x₂, rfl⟩ : ∃ (a : Φ.word u) (b : Φ.word r), x = (wordAppend _ u r).symm (a, b) :=
    ⟨_, _, ((wordAppend (fun s => (Φ.code s).H) u r).symm_apply_apply x).symm⟩
  obtain ⟨z₁, z₂, rfl⟩ : ∃ (a : Φ.word u) (b : Φ.word r), z = (wordAppend _ u r).symm (a, b) :=
    ⟨_, _, ((wordAppend (fun s => (Φ.code s).H) u r).symm_apply_apply z).symm⟩
  rw [Φ.placeMulR_append_right_apply u r j hj hj' c h h' ξ x₁ x₂ z₁ z₂]
  simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply]

/-- **The presentation on the pairs of a list carries the right action of a point of a pair** to the right
multiplication of the word at the place of the new letter of the pair by the image of the point. -/
theorem presMid_placeMulR_pair {B : τ → Prop} (hR : RelRightOn F G Pcar emb lw eI rel B)
    (hCB : RelCrossBack F G Pcar emb lw eI rel)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (ts : List τ) (nw : List (Bool ⊕ τ)) (hnw : nw = ts.map Sum.inr)
    (jj : ℕ) (hjj : jj < ts.length) (hjn : jj < nw.length)
    (hq : jj + (oldWord τ O.sort).length < (oldWord τ O.sort ++ nw).length) (t : τ) (hB : B t)
    (h : (oldWord τ O.sort ++ nw).get ⟨jj + (oldWord τ O.sort).length, hq⟩ = Sum.inr t)
    (hn : nw.get ⟨jj, hjn⟩ = Sum.inr t) (q : F.X false × F.X true) :
    presMid F G M O Pcar (fun t => emb t * (G.code t).P) lw eI ts nw hnw *
        (F.toFrob.sum G M).placeMulR (oldWord τ O.sort ++ nw) ⟨jj + (oldWord τ O.sort).length, hq⟩ (Sum.inr t) h
          (fun a => rel t ((newCodePt F G M t).symm a) q) =
      ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
        pairsAct F (Fine.wordCar Pcar (regroupWord lw ts)) ts.length ⟨jj, hjj⟩ q) *
        presMid F G M O Pcar (fun t => emb t * (G.code t).P) lw eI ts nw hnw := by
  subst hnw
  unfold presMid
  rw [Matrix.mul_assoc, placeMulR_append_right _ _ _ jj hjn hq _ hn h, presMidEquiv_kron, wordProj_oldWord,
    submatrix_one_equiv, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  have e := pair_new_r F G M Pcar emb lw eI rel hR hCB hP ts jj hjj hjn t hn hB q
  rw [show ((F.toFrob.sum G M).placeMulR (ts.map Sum.inr) ⟨jj, hjn⟩ (Sum.inr t) hn
      (fun a => rel t ((newCodePt F G M t).symm a) q)).submatrix (wordMapInr F G M ts).symm
        (wordMapInr F G M ts).symm = placeRight F G M rel ts jj hjn t hn q from rfl, ← e]
  conv_rhs => rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

end PresMidPair

section Linear

/-- The right action through a passage is linear in the element. -/
theorem rightActM_sum_smul {X Y Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Q]
    (m : Matrix X (X × X) ℂ) (c' : Matrix (X × Y) (Y × X) ℂ) (ζ : Q → ℂ) (w : Q → X → ℂ) :
    rightActM m c' (fun b => ∑ q, ζ q * w q b) = ∑ q, ζ q • rightActM m c' (w q) := by
  ext p p'
  simp only [rightActM, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine ((Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_)
  ring

/-- The right multiplication at a place is linear in the vector. -/
theorem placeMulR_sum_smul {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) (w : List ρ)
    (p : Fin w.length) (c : ρ) (h : w.get p = c) {Q : Type} [Fintype Q] (ζ : Q → ℂ) (ξ : Q → (Φ.code c).H → ℂ) :
    Φ.placeMulR w p c h (fun a => ∑ q, ζ q * ξ q a) = ∑ q, ζ q • Φ.placeMulR w p c h (ξ q) := by
  ext x z
  simp only [Φ.placeMulR_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end Linear

section RightPairCarried

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The permutation of the places carries the right multiplication of the frame word by a vector of a new code at
a place** to that of the word with the old points first, at the image place. -/
theorem permDiag_pair_commR (k : ℕ) (hku : k < (oldWord τ O.sort ++ newWord F G M C).length) (t : τ)
    (hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ = Sum.inr t)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) = Sum.inr t)
    (ξ : ((F.toFrob.sum G M).code (Sum.inr t)).H → ℂ) (hξ : ((F.toFrob.sum G M).code (Sum.inr t)).P *ᵥ ξ = ξ) :
    mat (framePermDiag F G M C O) *
        (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) (Sum.inr t) hfw ξ =
      (F.toFrob.sum G M).placeMulR (oldWord τ O.sort ++ newWord F G M C) ⟨k, hku⟩ (Sum.inr t) hcu ξ *
        mat (framePermDiag F G M C O) := by
  have hv : (oldWord τ O.sort ++ newWord F G M C).get ((placesOld F G M C O).symm.symm
      ((placesOld F G M C O).symm ⟨k, hku⟩)) = Sum.inr t := by
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hcu
  rw [framePermDiag, (F.toFrob.sum G M).placeMulR_permDiag _ _ _ _ _ _ hfw hv, hξ,
    placeMulR_congr_place _ _ (show (placesOld F G M C O).symm.symm ((placesOld F G M C O).symm ⟨k, hku⟩) =
      ⟨k, hku⟩ by rw [Equiv.symm_symm, Equiv.apply_symm_apply]) _ hv hcu]

/-- The right multiplication of the frame of the pairs, with the pairs renumbered along an equality of numbers. -/
theorem pairsRight_cast {m n : ℕ} (h : m = n) (jj : Fin n) (hjj : (jj : ℕ) < m) (q : F.X false × F.X true)
    (f f' : Fin n → F.X false × F.X true) :
    pairsRight F m ⟨jj, hjj⟩ q (fun i => f (Fin.cast h i)) (fun i => f' (Fin.cast h i)) = pairsRight F n jj q f f' := by
  subst h
  rfl

/-- **A point of a pair of the adjoined frame acts from the right through the presentation**: its right action
through the inverse passage of the frame through the cell word of the new points is carried to the right
multiplication of the frame word, at the place of the new point of the pair, by the image of the point. -/
theorem presentFrame_rightMul_pairPt {B : τ → Prop} (hR : RelRightOn F G Pcar emb lw eI rel B)
    (hCB : RelCrossBack F G Pcar emb lw eI rel)
    (hP : ∀ t, (G.code t).P * rel t = rel t) (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))))
    (hB : B (newPoint F G M C jj).1) (q : F.X false × F.X true)
    (hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1) :
    rightActM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (F.framePassage (Fine.wordCar Pcar (newCellWord F G M C lw))
          (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))ᴴ
        (fun z => if (adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj = q then 1 else 0) *
      adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI =
    adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI *
      (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩)
        (Sum.inr (newPoint F G M C jj).1) hfw
        (fun a => rel (newPoint F G M C jj).1 ((newCodePt F G M (newPoint F G M C jj).1).symm a) q) := by
  have hlen : (newSorts F G M C).length = Fintype.card (Σ t, C.X (Sum.inr t)) := List.length_ofFn
  have hjj : (jj : ℕ) < (newSorts F G M C).length := by
    rw [hlen]
    exact jj.isLt
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  have h : (oldWord τ O.sort ++ newWord F G M C).get ⟨jj + (oldWord τ O.sort).length, hq⟩ =
      Sum.inr (newPoint F G M C jj).1 := (get_append_add _ _ _ hq hjn).trans hn
  have hξ : ((F.toFrob.sum G M).code (Sum.inr (newPoint F G M C jj).1)).P *ᵥ
      (fun a => rel (newPoint F G M C jj).1 ((newCodePt F G M (newPoint F G M C jj).1).symm a) q) =
      fun a => rel (newPoint F G M C jj).1 ((newCodePt F G M (newPoint F G M C jj).1).symm a) q := by
    funext a
    have e := congrFun (congrFun (hP (newPoint F G M C jj).1) a) q
    exact Matrix.mul_apply.symm.trans e
  set Z := (1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
    pairsAct F (Fine.wordCar Pcar (newCellWord F G M C lw)) (newSorts F G M C).length ⟨jj, hjj⟩ q with hZ
  set e1 := ((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
        (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
        (Equiv.prodAssoc _ _ _).symm with he1
  have hB : presentPre F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI *
      (F.toFrob.sum G M).placeMulR (oldWord τ O.sort ++ newWord F G M C) ⟨jj + (oldWord τ O.sort).length, hq⟩ _ h
        (fun a => rel (newPoint F G M C jj).1 ((newCodePt F G M (newPoint F G M C jj).1).symm a) q) =
      Z.submatrix e1.symm e1.symm * presentPre F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI := by
    rw [presentPre_eq_presMid, Matrix.mul_assoc,
      presMid_placeMulR_pair F G M O Pcar emb lw eI rel hR hCB hP (newSorts F G M C) (newWord F G M C)
        (newWord_eq_map F G M C) jj hjj hjn hq _ hB h hn q, ← Matrix.mul_assoc, ofEquiv_mul_conj, Matrix.mul_assoc]
  have hD : rightActM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (F.framePassage (Fine.wordCar Pcar (newCellWord F G M C lw))
          (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))ᴴ
        (fun z => if (adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj = q then 1 else 0) =
      (Z.submatrix e1.symm e1.symm).submatrix (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id)
        (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id) := by
    rw [rightActM_adjoined_pairPt]
    ext ⟨z, w⟩ ⟨z', w'⟩
    obtain ⟨⟨o, f⟩, rfl⟩ := (adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t)))).symm.surjective z
    obtain ⟨⟨o', f'⟩, rfl⟩ := (adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t)))).symm.surjective z'
    rw [hZ, he1]
    simp only [Matrix.sum_apply, kroneckerMap_apply, submatrix_apply, Prod.map_apply, id, Equiv.symm_trans_apply,
      Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.symm_symm, adjoinedTupEquivOf, Equiv.trans_apply, Equiv.apply_symm_apply, Matrix.conjTranspose_apply,
      rightMulM_adjoined_pairPt F G M O, pairsAct_apply, Matrix.one_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have hg : ∀ g : Fin (Fintype.card (Σ t, C.X (Sum.inr t))) → F.X false × F.X true,
        ((newPlaces F G M C).symm.arrowCongr (Equiv.refl (F.X false × F.X true)))
          ((C.newEnum.symm.arrowCongr (Equiv.refl (F.X false × F.X true))) g) =
          fun i => g (Fin.cast hlen i) := by
      intro g
      funext i
      show g (C.newEnum (newPlaces F G M C i)) = _
      rw [equivFin_newPlaces]
    rw [hg f, hg f', pairsRight_cast F hlen jj hjj q' f f']
    ring
  rw [hD]
  show (Z.submatrix e1.symm e1.symm).submatrix
      ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _))
      ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) *
      (adjoinedPresentProd F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI).submatrix
        ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) id =
    (adjoinedPresentProd F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI).submatrix
        ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) id *
      (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩)
        _ hfw (fun a => rel (newPoint F G M C jj).1 ((newCodePt F G M (newPoint F G M C jj).1).symm a) q)
  rw [submatrix_mul_equiv]
  conv_rhs => rw [submatrix_id_mul_right, adjoinedPresentProd_eq_pre, Matrix.mul_assoc,
    permDiag_pair_commR F G M C O _ hq _ h hfw _ hξ, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  rw [adjoinedPresentProd_eq_pre]

end RightPairCarried

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
