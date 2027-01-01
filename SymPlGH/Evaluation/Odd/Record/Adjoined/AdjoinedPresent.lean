module

public import SymPlGH.Evaluation.Odd.Codes.FrobFrameChain
public import SymPlGH.Evaluation.Odd.Codes.FrobPermDiagrams
public import SymPlGH.Evaluation.Odd.Fine.CarrierWords
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedPairs
public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.MixedMatrixWord

/-!
# The presentation of the regular frame over the old slots with one pair for each new point (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, with `K'` the product of the old slots), Section 15 (the relative product over the
independent slots; the lifts of the extra code factors with the old regular units in the other
places), Lemma 13.19 (the frame word of a family of codes; the passage through a word is the
successive passage through its letters).

Let `F` be a family of COPY codes on two sorts, `G` a family of codes with mixed crossings `M`, `C` coordinates of the
code diagrams of the family of both, and `O` an opening of `F`. Every new code `t` is placed on the opening of a cell
word `lw t` over the one-slot algebra: its ambient coordinates are a pair of points of the two sorts beside the
coordinates of `lw t` (`eI t`).

* `FrameChain.placesOld`, `FrameChain.framePermDiag`: the places of the frame word with the old points first, at the
  slots of `O`, then the new points, and the permutation diagram of these places;
* `slotPairPass`, `slotPairsPass`: the passage of one pair, and of `n` pairs, of slots of the two sorts through a
  carrier;
* `regroupWord`, `regroupMat`: for a list of opened codes, the cell words side by side, and the regrouping of the
  coordinates of the list, the pairs of all the codes in front of all the cell words, the pairs of the later codes
  passing back through the cell words of the earlier ones;
* `FrameChain.newSorts`, `FrameChain.wordMapInr`, `FrameChain.oldNewEquiv`: the sorts of the new points, and the
  coordinates of the frame word with the old points first as the tuples of `O` beside the coordinates of the new
  word in the new codes;
* `FrameChain.listEmb`: the Kronecker product of the isometries of the new codes into their ambient coordinates;
* `FrameChain.adjoinedPresentProd`, `FrameChain.adjoinedPresent`: the presentation `i` of the frame word over the old
  slots with one pair for each new point, on the tuples of the old slots and the points of the pairs (in product form,
  and on the tuples of the adjoined frame `adjoinedSort F O`), beside the cell word of the new points;
* `FrameChain.adjoinedPresentReg`: its restriction `i_R = (ι′ᴴ ⊗ 1) i ι` to the regular part, with `ι′` the
  coordinates `adjoinedIota` of the adjoined frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

/-! ### The places of the frame word with the old points first -/

namespace FrameChain

section PlacesOld

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F)

/-- **The places of the frame word with the old points first**: the points of the old codes at the slots of the
opening, then those of the new codes. -/
def placesOld : Fin C.frameWord.length ≃ Fin (oldWord τ O.sort ++ newWord F G M C).length :=
  C.framePos.symm.trans ((Equiv.sumSigmaDistrib C.X).trans
    (((oldPos F G M C O).sumCongr (newPos F G M C)).trans (finSumFinEquiv.trans (finCongr List.length_append.symm))))

/-- **The places with the old points first keep the letters.** -/
theorem placesOld_get (i : Fin C.frameWord.length) :
    (oldWord τ O.sort ++ newWord F G M C).get (placesOld F G M C O i) = C.frameWord.get i := by
  obtain ⟨a, rfl⟩ := C.framePos.surjective i
  rw [C.frameWord_get]
  rcases a with ⟨c | t, x⟩
  · have h := oldWord_get F G M C O ⟨c, x⟩
    simp only [placesOld, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply,
      Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, List.get_eq_getElem,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd] at h ⊢
    rw [List.getElem_append_left]
    exact h
  · have h := newWord_get F G M C ⟨t, x⟩
    simp only [placesOld, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumSigmaDistrib_apply,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, List.get_eq_getElem,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h ⊢
    rw [List.getElem_append_right (by omega)]
    simpa using h

/-- The letter of the frame word at the place of a position of the old-and-new word is the letter at that position. -/
theorem placesOld_symm_get (i : Fin (oldWord τ O.sort ++ newWord F G M C).length) :
    C.frameWord.get ((placesOld F G M C O).symm i) = (oldWord τ O.sort ++ newWord F G M C).get i := by
  have h := placesOld_get F G M C O ((placesOld F G M C O).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- **The frame word with the old points first**: the permutation diagram of the places. -/
def framePermDiag :
    (⟨C.frameWord⟩ : (F.toFrob.sum G M).Diag) ⟶ ⟨oldWord τ O.sort ++ newWord F G M C⟩ :=
  (F.toFrob.sum G M).permDiag (oldWord τ O.sort ++ newWord F G M C) C.frameWord (placesOld F G M C O).symm
    (placesOld_symm_get F G M C O)

/-! ### The new word in the new codes -/

/-- **The sorts of the new points**, in the order of their numbering. -/
abbrev newSorts : List τ := List.ofFn fun i => (newPoint F G M C i).1

/-- The new word is the word of the sorts of the new points, as letters of the new codes. -/
theorem newWord_eq_map : newWord F G M C = (newSorts F G M C).map Sum.inr :=
  (List.map_ofFn (f := fun i => (newPoint F G M C i).1) (g := Sum.inr)).symm

/-- The coordinates of a word of letters of the new codes are its coordinates in the new codes. -/
def wordMapInr : ∀ ts : List τ, (F.toFrob.sum G M).word (ts.map Sum.inr) ≃ G.word ts
  | [] => Equiv.refl _
  | t :: ts => (Equiv.refl (G.code t).H).prodCongr (wordMapInr ts)

/-- **The coordinates of the frame word with the old points first**: the tuples of the opening beside the coordinates
of the new word in the new codes. -/
def oldNewEquiv : (F.toFrob.sum G M).word (oldWord τ O.sort ++ newWord F G M C) ≃
    F.Tup O.sort × G.word (newSorts F G M C) :=
  (wordAppend (fun x => ((F.toFrob.sum G M).code x).H) (oldWord τ O.sort) (newWord F G M C)).trans
    ((tupWord F G M O.sort).prodCongr
      ((Equiv.cast (congrArg (F.toFrob.sum G M).word (newWord_eq_map F G M C))).trans
        (wordMapInr F G M (newSorts F G M C))))

variable {G} in
/-- **The isometry of the coordinates of a word in the new codes into their ambient coordinates**: the Kronecker
product of the isometries of its letters. -/
def listEmb {I : τ → Type} (emb : ∀ t, Matrix (I t) (G.code t).H ℂ) : ∀ ts : List τ, Matrix (wordOf I ts) (G.word ts) ℂ
  | [] => Matrix.of fun _ _ => 1
  | t :: ts => emb t ⊗ₖ listEmb emb ts

end PlacesOld

end FrameChain

/-! ### Regrouping the pairs of a list of opened codes -/

section Regroup

variable {F : CodeFamily Bool}

/-- **The passage of one slot of each sort through a carrier**: the cable of the passages of the two sorts. -/
abbrev slotPairPass {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    Matrix (Y × (F.X false × F.X true)) ((F.X false × F.X true) × Y) ℂ :=
  successiveCablePassage (Pc.pass false) (Pc.pass true)

/-- **The passage of `n` pairs of slots through a carrier**: the first pair, then the others. -/
def slotPairsPass {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) :
    (n : ℕ) → Matrix (Y × (Fin n → F.X false × F.X true)) ((Fin n → F.X false × F.X true) × Y) ℂ
  | 0 => Matrix.of fun p q => if p.1 = q.2 then 1 else 0
  | n + 1 => (successiveCablePassage (slotPairPass Pc) (slotPairsPass Pc n)).submatrix
      (Prod.map id (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm)
      (Prod.map (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm id)

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (lw : τ → Word L)
  (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The cell word of a list of opened codes**: the cell words of the codes, side by side. -/
def regroupWord : List τ → Word L
  | [] => .empty
  | t :: ts => .tensor (lw t) (regroupWord ts)

/-- **The regrouping of a list of opened codes**: the pairs of all the codes in front of all the cell words, the pairs
of the later codes passing back through the cell words of the earlier ones. -/
def regroupMat : (ts : List τ) →
    Matrix ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts)) (wordOf I ts) ℂ
  | [] => Matrix.of fun _ _ => 1
  | t :: ts =>
      ofEquiv (((Equiv.refl (F.X false × F.X true)).prodCongr
          (Equiv.prodAssoc (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (lw t))
            (Fine.wordTy Yl (regroupWord lw ts)))).trans
          ((Equiv.prodAssoc (F.X false × F.X true) (Fin ts.length → F.X false × F.X true)
            (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))).symm.trans
            ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
              (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))))) *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ
          ((slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length)ᴴ ⊗ₖ
            (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ))) *
        ofEquiv ((Equiv.prodAssoc (F.X false × F.X true) (Fine.wordTy Yl (lw t))
            ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))).trans
          ((Equiv.refl (F.X false × F.X true)).prodCongr (Equiv.prodAssoc (Fine.wordTy Yl (lw t))
            (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (regroupWord lw ts))).symm)) *
        (ofEquiv (eI t) ⊗ₖ regroupMat ts)

end Regroup

/-! ### The presentation over the old slots with the pairs adjoined -/

namespace FrameChain

section Present

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The places of the new word are the new points. -/
def newPlaces : Fin (newSorts F G M C).length ≃ (Σ t, C.X (Sum.inr t)) :=
  (finCongr List.length_ofFn).trans (newPoint F G M C)

/-- **The cell word of the new points**: the cell words of their codes, side by side. -/
abbrev newCellWord : Word L := regroupWord lw (newSorts F G M C)

/-- **The presentation of the frame word over the old slots with one pair for each new point**, in product form: the
permutation diagram putting the old points first, the tuples of the opening beside the isometries of the new codes
into their openings, and the regrouping of the pairs of the new points in front of their cell words. -/
def adjoinedPresentProd :
    Matrix ((F.Tup O.sort × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw))
      ((F.toFrob.sum G M).word C.frameWord) ℂ :=
  ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
      (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
      (Equiv.prodAssoc _ _ _).symm) *
    ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
      (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
    ofEquiv (oldNewEquiv F G M C O) * mat (framePermDiag F G M C O)

/-- **The presentation `i` of the frame word over the old slots with one pair for each new point**, on the tuples of
the frame of the opening with the pairs adjoined, beside the cell word of the new points. -/
def adjoinedPresent :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Fine.wordTy Yl (newCellWord F G M C lw))
      ((F.toFrob.sum G M).word C.frameWord) ℂ :=
  (adjoinedPresentProd F G M C O Pcar emb lw eI).submatrix
    (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id) id

/-- **The presentation on the regular part**, `i_R = (ι′ᴴ ⊗ 1) i ι`: from the regular frame of a resolution to the
regular coordinates of the old slots, the points of the pairs and the cell word of the new points. -/
def adjoinedPresentReg {k' : ℕ} (R'' : C.FrameResolution k') :
    Matrix ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw))
      (Fin k') ℂ :=
  ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
    adjoinedPresent F G M C O Pcar emb lw eI * Jw F G M C R''

end Present

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
