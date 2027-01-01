module

public import SymPlGH.Evaluation.Odd.Fine.PairsJoinBank
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameSplit
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Record.ExchangeCopyMem
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedWordIso
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedSummandMem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The last pairs of the frame with the pairs moved into the word through a pin (Lemma 15.17)

Lemma 15.17 (after forgetting to `K′`, `A` is an actual supported object in a word of
`F_(K′)(V)` and its dual, extended by zero on its ambient word through the isometric inclusion),
Section 15 (the pins of the pairs in the wire and its dual), Section 13.

For codes of two sorts placed on a palette (`Fine.PaletteFrameData`), an opening `O`, and `p = pB + pD` adjoined
pairs, when the old tuple beside the pairs is a member onto every frame with pairs (`hA`, the premise met by
`CodeRanges.adjoinedTup_symm_bank`):

* `adjoinedSplitPairs`: the tuples of the frame with `pB` pairs beside the points of `pD` pairs, as tuples of the
  frame with `p` pairs (`adjoinedSplit` with the points of the last pairs);
* `adjoinedSplitPairs_eq`: it is the old tuple and the first pairs read on the frame with `pB` pairs, the points of
  the two parts joined, and the result read on the frame with `p` pairs;
* `adjoinedSplitPairs_bank`: **it is a member** from the frame with `pB` pairs beside the chart of `pD` pairs onto
  the frame with `p` pairs;
* `pinSplit_mem`: **a member `X` of the frame with `p` pairs beside two words, with the points of the last `pD` pairs
  moved into the first word and carried there by a scaled member `Q` from the chart of `pD` pairs into a word `u`, is
  a member of the frame with `pB` pairs beside `u`, the first word and the second word**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Fine (finJoin finJoin_apply_lt finJoin_apply_ge ofEquiv_eq_one_submatrix)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_adj ofEquiv_trans ofEquiv_prod ofEquiv_refl
  ofEquiv_mul mul_ofEquiv)
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The tuples of the frame with `pB` pairs beside the points of `pD` pairs, as tuples of the frame with `p` pairs**:
`adjoinedSplit` with the tuple of the last pairs read as their points. -/
def adjoinedSplitPairs {p pB pD : ℕ} (hp : p = pB + pD) :
    F.Tup (adjoinedSort F O pB) × (Fin pD → F.X false × F.X true) ≃ F.Tup (adjoinedSort F O p) :=
  ((adjoinedSplit F O hp).trans ((Equiv.refl _).prodCongr (pairsTupEquiv F pD))).symm

/-- **The split tuples are the old tuple and the first pairs on the frame with `pB` pairs, joined with the points of
the last pairs.** -/
theorem adjoinedSplitPairs_eq {p pB pD : ℕ} (hp : p = pB + pD) :
    adjoinedSplitPairs F O hp = ((adjoinedTupEquiv F O pB).prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (finJoin pB pD p hp.symm)).trans
        (adjoinedTupEquiv F O p).symm)) := by
  ext1 ⟨a, f⟩
  set z := (adjoinedTupEquiv F O p).symm ((adjoinedTupEquiv F O pB a).1,
    finJoin pB pD p hp.symm ((adjoinedTupEquiv F O pB a).2, f)) with hz
  change (adjoinedSplitPairs F O hp) (a, f) = z
  have hzz : adjoinedTupEquiv F O p z = ((adjoinedTupEquiv F O pB a).1,
      finJoin pB pD p hp.symm ((adjoinedTupEquiv F O pB a).2, f)) := by
    rw [hz, Equiv.apply_symm_apply]
  unfold adjoinedSplitPairs
  rw [Equiv.symm_apply_eq]
  change (a, f) = ((adjoinedSplit F O hp z).1, pairsTupEquiv F pD (adjoinedSplit F O hp z).2)
  have hold := adjoinedTupEquiv_split_old F O hp z
  rw [hzz] at hold
  have hfirst : (adjoinedTupEquiv F O pB a).2 = (adjoinedTupEquiv F O pB (adjoinedSplit F O hp z).1).2 := by
    funext j
    have e := adjoinedTupEquiv_split_first F O hp z j
    rw [hzz] at e
    refine Eq.trans ?_ e
    exact (finJoin_apply_lt hp.symm _ f ⟨j.val, by subst hp; omega⟩ j.isLt).symm
  have hlast : f = pairsTupEquiv F pD (adjoinedSplit F O hp z).2 := by
    funext j
    have e := adjoinedTupEquiv_split_last F O hp z j
    rw [hzz] at e
    refine Eq.trans ?_ e
    exact ((finJoin_apply_ge hp.symm _ f ⟨pB + j.val, by subst hp; omega⟩ (by simp)).trans
      (congrArg f (Fin.ext (by simp)))).symm
  have ha : a = (adjoinedSplit F O hp z).1 :=
    (adjoinedTupEquiv F O pB).injective (Prod.ext hold hfirst)
  exact Prod.ext ha hlast

section Perm

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- An identity tensored with the permutation matrix of `e` is the permutation matrix of `id × e`. -/
theorem oneKron_ofEquiv_eq {X Y Z : Type} [DecidableEq X] [DecidableEq Z] (e : Y ≃ Z) :
    (1 : Matrix X X ℂ) ⊗ₖ ofEquiv e = ofEquiv ((Equiv.refl X).prodCongr e) := by
  rw [← ofEquiv_refl, ofEquiv_prod]

/-- The permutation matrix of `e` tensored with an identity is the permutation matrix of `e × id`. -/
theorem ofEquivKron_one_eq {X Y Z : Type} [DecidableEq X] [DecidableEq Z] (e : Y ≃ Z) :
    ofEquiv e ⊗ₖ (1 : Matrix X X ℂ) = ofEquiv (e.prodCongr (Equiv.refl X)) := by
  rw [← ofEquiv_refl, ofEquiv_prod]

/-- A map conjugated by a permutation is the map reindexed. -/
theorem ofEquiv_conj (φ : J ≃ K) (M : Matrix K K ℂ) : (ofEquiv φ)ᴴ * (M * ofEquiv φ) = M.submatrix φ φ := by
  rw [ofEquiv_adj, mul_ofEquiv, ofEquiv_mul, Equiv.symm_symm]
  rfl

/-- A conjugation through a permutation is a conjugation of the reindexed map. -/
theorem conj_ofEquiv (Ψ : Matrix I K ℂ) (β : J ≃ K) (M : Matrix J J ℂ) :
    Ψ * ofEquiv β * M * (Ψ * ofEquiv β)ᴴ = Ψ * M.submatrix β.symm β.symm * Ψᴴ := by
  rw [Matrix.conjTranspose_mul, ofEquiv_adj, Matrix.mul_assoc Ψ, ofEquiv_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ (ofEquiv β.symm), mul_ofEquiv]
  rfl

/-- A conjugation reindexed on both sides is the conjugation of the reindexed map by the reindexed factor. -/
theorem conj_submatrix_equiv (A : Matrix I J ℂ) (M : Matrix J J ℂ) {I' J' : Type} [Fintype J'] (r : I' ≃ I)
    (ρ : J' ≃ J) :
    (A * M * Aᴴ).submatrix r r = A.submatrix r ρ * M.submatrix ρ ρ * (A.submatrix r ρ)ᴴ := by
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul_equiv _ _ _ ρ, ← Matrix.submatrix_mul_equiv _ _ _ ρ]

/-- **A map supported on a self-adjoint idempotent `Dm` of the word, carried through `V Dm` with `V` an isometry, is
the map carried through `V`.** -/
theorem isoWordConj_cut {T A A' V' : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Fintype A']
    [DecidableEq A'] [Fintype V'] [DecidableEq V'] (V : Matrix A A' ℂ) (Dm : Matrix A' A' ℂ) (hV : Vᴴ * V = 1)
    (hDs : Dmᴴ = Dm) (hDD : Dm * Dm = Dm) (X' : Matrix ((T × A') × V') ((T × A') × V') ℂ)
    (hl : (((1 : Matrix T T ℂ) ⊗ₖ ((V * Dm)ᴴ * (V * Dm))) ⊗ₖ (1 : Matrix V' V' ℂ)) * X' = X')
    (hr : X' * (((1 : Matrix T T ℂ) ⊗ₖ ((V * Dm)ᴴ * (V * Dm))) ⊗ₖ (1 : Matrix V' V' ℂ)) = X') :
    isoWordConj (V * Dm) X' = isoWordConj V X' := by
  have hE : (V * Dm)ᴴ * (V * Dm) = Dm := by
    rw [Matrix.conjTranspose_mul, hDs, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hDD]
  rw [hE] at hl hr
  have k : ((1 : Matrix T T ℂ) ⊗ₖ (V * Dm)) ⊗ₖ (1 : Matrix V' V' ℂ) =
      (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix V' V' ℂ)) * (((1 : Matrix T T ℂ) ⊗ₖ Dm) ⊗ₖ (1 : Matrix V' V' ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  have hB : ((((1 : Matrix T T ℂ) ⊗ₖ Dm) ⊗ₖ (1 : Matrix V' V' ℂ)))ᴴ =
      ((1 : Matrix T T ℂ) ⊗ₖ Dm) ⊗ₖ (1 : Matrix V' V' ℂ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_one, hDs]
  unfold isoWordConj
  rw [k, Matrix.conjTranspose_mul, hB, Matrix.mul_assoc _ _ X', hl, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc X', hr, ← Matrix.mul_assoc]

/-- **Reindexing the points beside the word of a carried map moves the reindexing onto the isometry.** -/
theorem isoWordConj_submatrix {T A A' A'' V' : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] [Fintype A''] [DecidableEq A''] [Fintype V'] [DecidableEq V']
    (V : Matrix A A' ℂ) (g : A' ≃ A'') (Z : Matrix ((T × A'') × V') ((T × A'') × V') ℂ) :
    isoWordConj V (Z.submatrix (((Equiv.refl T).prodCongr g).prodCongr (Equiv.refl V'))
      (((Equiv.refl T).prodCongr g).prodCongr (Equiv.refl V'))) = isoWordConj (V.submatrix id g.symm) Z := by
  have hK : (((1 : Matrix T T ℂ) ⊗ₖ V) ⊗ₖ (1 : Matrix V' V' ℂ)) *
      (ofEquiv (((Equiv.refl T).prodCongr g).prodCongr (Equiv.refl V')))ᴴ =
      ((1 : Matrix T T ℂ) ⊗ₖ V.submatrix id g.symm) ⊗ₖ (1 : Matrix V' V' ℂ) := by
    rw [ofEquiv_adj, mul_ofEquiv]
    rfl
  unfold isoWordConj
  rw [← ofEquiv_conj, ← hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

end Perm

/-- The coordinates beside the tensor of two words, regrouped with the first word. -/
def pinWordAssoc {L : Type} (Yl : L → Type) [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (X : Type) (a b : Word L) :
    X × Fine.wordTy Yl (.tensor a b) ≃ (X × Fine.wordTy Yl a) × Fine.wordTy Yl b :=
  (Equiv.prodAssoc _ _ _).symm

section Bank

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {L : Type} {Yl : L → Type}
  [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Dd : Fine.PaletteFrameData Pal F Yl)
  (adj : Pal.AdjointClosed)
  (hA : ∀ n, ofEquiv (adjoinedTupEquiv F O n).symm ∈ Pal.currentCodeMapBank
    (Fin.append (Dd.frameShores O.sort) (Dd.pairsShores n)) (Dd.frameShores (adjoinedSort F O n))
    (Fin.append (Dd.frameCurrents O.sort) (Dd.pairsCurrents n)) (Dd.frameCurrents (adjoinedSort F O n))
    (orderedProductChart (Dd.frameChart O.sort) (Dd.pairsChart n)) (Dd.frameChart (adjoinedSort F O n)))

/-- A permutation matrix reindexed on its rows is the permutation matrix of the composite. -/
theorem ofEquiv_rows_trans {X Y Z : Type} [DecidableEq Y] [DecidableEq Z] (e : X ≃ Y) (g : Z ≃ Y) :
    (ofEquiv e).submatrix g id = ofEquiv (e.trans g.symm) := by
  ext z x
  simp [ofEquiv_apply, Equiv.eq_symm_apply]

include adj hA in
/-- **The split tuples are a member** from the frame with `pB` pairs beside the chart of `pD` pairs onto the frame
with `p = pB + pD` pairs. -/
theorem adjoinedSplitPairs_bank {p pB pD : ℕ} (hp : p = pB + pD) :
    ofEquiv (adjoinedSplitPairs F O hp) ∈ Pal.currentCodeMapBank
      (Fin.append (Dd.frameShores (adjoinedSort F O pB)) (Dd.pairsShores pD)) (Dd.frameShores (adjoinedSort F O p))
      (Fin.append (Dd.frameCurrents (adjoinedSort F O pB)) (Dd.pairsCurrents pD))
      (Dd.frameCurrents (adjoinedSort F O p))
      (orderedProductChart (Dd.frameChart (adjoinedSort F O pB)) (Dd.pairsChart pD))
      (Dd.frameChart (adjoinedSort F O p)) := by
  have m1 := adj (hA pB)
  rw [ofEquiv_adj, Equiv.symm_symm] at m1
  have m1' := Pal.currentCodeMapBank_parallel m1 (Dd.pairsChart_wire pD)
  have m2 := Pal.currentCodeMapBank_assocOutputRight m1'
  have m3 := Pal.currentCodeMapBank_parallel (Dd.frame_wire O.sort) (Dd.pairsJoin_bank pB pD p hp.symm)
  have i4 := orderedProductChart_isometry _ _ (Dd.frame_iso O.sort)
    (orderedProductChart_isometry _ _ (Dd.pairsChart_iso pB) (Dd.pairsChart_iso pD))
  have m4 := Pal.currentCodeMapBank_series (by convert i4) m2 m3
  have i5 := orderedProductChart_isometry _ _ (Dd.frame_iso O.sort) (Dd.pairsChart_iso p)
  have m5 := Pal.currentCodeMapBank_series (by convert i5) m4 (hA p)
  have e : ofEquiv (adjoinedTupEquiv F O p).symm *
      (((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ ofEquiv (finJoin (α := F.X false × F.X true) pB pD p hp.symm)) *
        (ofEquiv (adjoinedTupEquiv F O pB) ⊗ₖ
          (1 : Matrix (Fin pD → F.X false × F.X true) (Fin pD → F.X false × F.X true) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id) = ofEquiv (adjoinedSplitPairs F O hp) := by
    rw [← ofEquiv_refl, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_prod, ofEquiv_rows_trans, Equiv.symm_symm,
      ofEquiv_trans, ofEquiv_trans, adjoinedSplitPairs_eq]
    rfl
  rw [← e]
  exact m5

/-- The coordinates of the frame with `pB` pairs beside the points of `pD` pairs and two words, as those of the frame
with `p` pairs beside the two words. -/
abbrev pinSplitEquiv {p pB pD : ℕ} (hp : p = pB + pD) (W V : Type) :
    (F.Tup (adjoinedSort F O pB) × ((Fin pD → F.X false × F.X true) × W)) × V ≃
      (F.Tup (adjoinedSort F O p) × W) × V :=
  ((Equiv.prodAssoc _ _ _).symm.trans ((adjoinedSplitPairs F O hp).prodCongr (Equiv.refl W))).prodCongr
    (Equiv.refl V)

/-- **The sorted coordinates of the frame with the pairs `J` beside two words are the split coordinates**, the points
of the pairs outside `P` numbered. -/
theorem sortedWordEquiv_eq_pinSplit {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop) [DecidablePred P] (W V : Type) :
    sortedWordEquiv F O P W V = ((((Equiv.refl _).prodCongr
      (((sortedTailEquiv F P).symm.trans (pairsTupEquiv F _)).prodCongr (Equiv.refl W))).prodCongr
        (Equiv.refl V)).trans (pinSplitEquiv F O (card_sorted_add P).symm W V)) := by
  ext1 ⟨⟨t, d, w⟩, v⟩
  simp only [sortedWordEquiv, pinSplitEquiv, adjoinedSplitPairs, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_apply_apply]

include adj hA in
/-- **A member of the frame with `p` pairs beside two words `a`, `b`, with the points of the last `pD` pairs moved into
the first word and carried by a scaled member `Q` from the chart of `pD` pairs into a word `u`, is a member of the
frame with `pB` pairs beside `(u ⊗ a) ⊗ b`.** -/
theorem pinSplit_mem {p pB pD : ℕ} (hp : p = pB + pD) {a b u : Word L}
    (X : Matrix ((F.Tup (adjoinedSort F O p) × Fine.wordTy Yl a) × Fine.wordTy Yl b)
      ((F.Tup (adjoinedSort F O p) × Fine.wordTy Yl a) × Fine.wordTy Yl b) ℂ)
    (hX : X.submatrix (tensorRegroup (adjoinedSort F O p) (Equiv.refl _))
        (tensorRegroup (adjoinedSort F O p) (Equiv.refl _)) ∈
      Dd.mem (adjoinedSort F O p) (.tensor a b) (.tensor a b))
    (Q : Matrix (Fine.wordTy Yl u) (Fin pD → F.X false × F.X true) ℂ)
    (hQ : Q ∈ Pal.ScaledMem (Dd.pairsShores pD) (Dd.palShores u) (Dd.pairsCurrents pD) (Dd.palCurrents u)
      (Dd.pairsChart pD) (Dd.palChart u)) :
    (isoWordConj (A := Fine.wordTy Yl (.tensor u a)) (Q ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ))
        (X.submatrix (pinSplitEquiv F O hp (Fine.wordTy Yl a) (Fine.wordTy Yl b))
          (pinSplitEquiv F O hp (Fine.wordTy Yl a) (Fine.wordTy Yl b)))).submatrix
        (tensorRegroup (adjoinedSort F O pB) (Equiv.refl _)) (tensorRegroup (adjoinedSort F O pB) (Equiv.refl _)) ∈
      Dd.mem (adjoinedSort F O pB) (.tensor (.tensor u a) b) (.tensor (.tensor u a) b) := by
  -- the split tuples beside the identity of the two words
  have hE := adjoinedSplitPairs_bank F O Dd adj hA hp
  have hΦ := ResiduePalette.scaledMem_of_mem (Pal.currentCodeMapBank_parallel hE (Dd.pal_wire (.tensor a b)))
  have iKJ := Dd.full_iso (adjoinedSort F O p) (.tensor a b)
  have m1 := ResiduePalette.scaledMem_series (by convert iKJ) hΦ hX
  have m2 := ResiduePalette.scaledMem_series (by convert iKJ) m1 (ResiduePalette.scaledMem_adjoint' adj hΦ)
  -- the regrouping of the frame, the points and the two words
  have w1 : (1 : Matrix (F.Tup (adjoinedSort F O pB) × ((Fin pD → F.X false × F.X true) ×
      Fine.wordTy Yl (.tensor a b))) (F.Tup (adjoinedSort F O pB) × ((Fin pD → F.X false × F.X true) ×
      Fine.wordTy Yl (.tensor a b))) ℂ) ∈ Pal.currentCodeMapBank
      (Fin.append (Dd.frameShores (adjoinedSort F O pB)) (Fin.append (Dd.pairsShores pD) (Dd.palShores (.tensor a b))))
      (Fin.append (Dd.frameShores (adjoinedSort F O pB)) (Fin.append (Dd.pairsShores pD) (Dd.palShores (.tensor a b))))
      (Fin.append (Dd.frameCurrents (adjoinedSort F O pB))
        (Fin.append (Dd.pairsCurrents pD) (Dd.palCurrents (.tensor a b))))
      (Fin.append (Dd.frameCurrents (adjoinedSort F O pB))
        (Fin.append (Dd.pairsCurrents pD) (Dd.palCurrents (.tensor a b))))
      (orderedProductChart (Dd.frameChart (adjoinedSort F O pB))
        (orderedProductChart (Dd.pairsChart pD) (Dd.palChart (.tensor a b))))
      (orderedProductChart (Dd.frameChart (adjoinedSort F O pB))
        (orderedProductChart (Dd.pairsChart pD) (Dd.palChart (.tensor a b)))) := by
    have h := Pal.currentCodeMapBank_parallel (Dd.frame_wire (adjoinedSort F O pB))
      (Pal.currentCodeMapBank_parallel (Dd.pairsChart_wire pD) (Dd.pal_wire (.tensor a b)))
    rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  have α1 := ResiduePalette.scaledMem_of_mem (Pal.currentCodeMapBank_assocInputLeft w1)
  have w2 : (1 : Matrix (((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a) × Fine.wordTy Yl b)
      (((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a) × Fine.wordTy Yl b) ℂ) ∈
      Pal.currentCodeMapBank
      (Fin.append (Fin.append (Dd.pairsShores pD) (Dd.palShores a)) (Dd.palShores b))
      (Fin.append (Fin.append (Dd.pairsShores pD) (Dd.palShores a)) (Dd.palShores b))
      (Fin.append (Fin.append (Dd.pairsCurrents pD) (Dd.palCurrents a)) (Dd.palCurrents b))
      (Fin.append (Fin.append (Dd.pairsCurrents pD) (Dd.palCurrents a)) (Dd.palCurrents b))
      (orderedProductChart (orderedProductChart (Dd.pairsChart pD) (Dd.palChart a)) (Dd.palChart b))
      (orderedProductChart (orderedProductChart (Dd.pairsChart pD) (Dd.palChart a)) (Dd.palChart b)) := by
    have h := Pal.currentCodeMapBank_parallel (Pal.currentCodeMapBank_parallel (Dd.pairsChart_wire pD)
      (Dd.pal_wire a)) (Dd.pal_wire b)
    rwa [Matrix.one_kronecker_one, Matrix.one_kronecker_one] at h
  have a2 : (1 : Matrix (((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a) × Fine.wordTy Yl b)
      (((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a) × Fine.wordTy Yl b) ℂ).submatrix
      id (pinWordAssoc Yl (Fin pD → F.X false × F.X true) a b) ∈
      Pal.currentCodeMapBank
      (Fin.append (Dd.pairsShores pD) (Dd.palShores (.tensor a b)))
      (Fin.append (Fin.append (Dd.pairsShores pD) (Dd.palShores a)) (Dd.palShores b))
      (Fin.append (Dd.pairsCurrents pD) (Dd.palCurrents (.tensor a b)))
      (Fin.append (Fin.append (Dd.pairsCurrents pD) (Dd.palCurrents a)) (Dd.palCurrents b))
      (orderedProductChart (Dd.pairsChart pD) (Dd.palChart (.tensor a b)))
      (orderedProductChart (orderedProductChart (Dd.pairsChart pD) (Dd.palChart a)) (Dd.palChart b)) :=
    Pal.currentCodeMapBank_assocInputRight w2
  have α2 := ResiduePalette.scaledMem_of_mem (Pal.currentCodeMapBank_parallel
    (Dd.frame_wire (adjoinedSort F O pB)) a2)
  -- the points carried into `u`
  have hΨ := ResiduePalette.scaledMem_parallel (ResiduePalette.scaledMem_of_mem (Dd.frame_wire (adjoinedSort F O pB)))
    (ResiduePalette.scaledMem_parallel (ResiduePalette.scaledMem_parallel hQ
      (ResiduePalette.scaledMem_of_mem (Dd.pal_wire a))) (ResiduePalette.scaledMem_of_mem (Dd.pal_wire b)))
  have i1 := orderedProductChart_isometry _ _ (Dd.frame_iso (adjoinedSort F O pB))
    (orderedProductChart_isometry _ _ (Dd.pairsChart_iso pD) (Dd.pal_iso (.tensor a b)))
  have i2 := orderedProductChart_isometry _ _ (Dd.frame_iso (adjoinedSort F O pB))
    (orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (Dd.pairsChart_iso pD) (Dd.pal_iso a))
      (Dd.pal_iso b))
  have r1 := ResiduePalette.scaledMem_series (by convert i1) α1 α2
  have r2 := ResiduePalette.scaledMem_series (by convert i2) r1 hΨ
  have iKB := orderedProductChart_isometry _ _
    (orderedProductChart_isometry _ _ (Dd.frame_iso (adjoinedSort F O pB)) (Dd.pairsChart_iso pD))
    (Dd.pal_iso (.tensor a b))
  have f1 := ResiduePalette.scaledMem_series (by convert iKB) m2 r2
  have f2 := ResiduePalette.scaledMem_series (by convert iKB) (ResiduePalette.scaledMem_adjoint' adj r2) f1
  simp only [← ofEquiv_eq_one_submatrix, oneKron_ofEquiv_eq, ofEquivKron_one_eq] at f2
  rw [ofEquiv_trans] at f2
  rw [ofEquiv_conj, conj_ofEquiv, Matrix.submatrix_submatrix, Matrix.submatrix_submatrix] at f2
  unfold isoWordConj
  rw [conj_submatrix_equiv _ _ (tensorRegroup (Yl := Yl) (a := .tensor u a) (b := b) (adjoinedSort F O pB)
    (Equiv.refl _)) (Equiv.prodAssoc (F.Tup (adjoinedSort F O pB)) _ (Fine.wordTy Yl b)).symm,
    Matrix.submatrix_submatrix]
  have e1 : (((1 : Matrix (F.Tup (adjoinedSort F O pB)) (F.Tup (adjoinedSort F O pB)) ℂ) ⊗ₖ
      (Q ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ) :
        Matrix (Fine.wordTy Yl (.tensor u a)) ((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a) ℂ)) ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)).submatrix
      (tensorRegroup (Yl := Yl) (a := .tensor u a) (b := b) (adjoinedSort F O pB) (Equiv.refl _))
      (Equiv.prodAssoc (F.Tup (adjoinedSort F O pB)) ((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a)
        (Fine.wordTy Yl b)).symm =
      (1 : Matrix (F.Tup (adjoinedSort F O pB)) (F.Tup (adjoinedSort F O pB)) ℂ) ⊗ₖ
        ((Q ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)) := by
    ext ⟨t, ⟨x, y⟩, z⟩ ⟨t', ⟨f, y'⟩, z'⟩
    change (1 : Matrix (F.Tup (adjoinedSort F O pB)) (F.Tup (adjoinedSort F O pB)) ℂ) t t' * (Q x f *
      (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ) y y') * (1 : Matrix (Fine.wordTy Yl b)
      (Fine.wordTy Yl b) ℂ) z z' = (1 : Matrix (F.Tup (adjoinedSort F O pB)) (F.Tup (adjoinedSort F O pB)) ℂ) t t' *
      (Q x f * (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ) y y' * (1 : Matrix (Fine.wordTy Yl b)
      (Fine.wordTy Yl b) ℂ) z z')
    ring
  have e2 : (⇑(pinSplitEquiv F O hp (Fine.wordTy Yl a) (Fine.wordTy Yl b)) ∘
      ⇑(Equiv.prodAssoc (F.Tup (adjoinedSort F O pB)) ((Fin pD → F.X false × F.X true) × Fine.wordTy Yl a)
        (Fine.wordTy Yl b)).symm) =
      ⇑(tensorRegroup (adjoinedSort F O p) (Equiv.refl (Fine.wordTy Yl b))) ∘
        ⇑((adjoinedSplitPairs F O hp).prodCongr (Equiv.refl (Fine.wordTy Yl (a.tensor b)))) ∘
        ⇑((Equiv.prodAssoc (F.Tup (adjoinedSort F O pB)) (Fin pD → F.X false × F.X true)
          (Fine.wordTy Yl (a.tensor b))).trans ((Equiv.refl (F.Tup (adjoinedSort F O pB))).prodCongr
            (pinWordAssoc Yl (Fin pD → F.X false × F.X true) a b))).symm := by
    funext ⟨t, ⟨f, x⟩, y⟩
    rfl
  rw [e2]
  convert f2 using 3 <;> first | rfl | exact heq_of_eq e1


end Bank

end SymPlGH.Evaluation.Odd.Record
