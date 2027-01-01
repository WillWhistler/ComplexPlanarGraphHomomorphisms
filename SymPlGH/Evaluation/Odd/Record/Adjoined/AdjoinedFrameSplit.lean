module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedOldSlots
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameWord
public import SymPlGH.Evaluation.Odd.Fine.PairCharts
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The frame with the pairs adjoined, read as the old frame beside the pairs (Lemma 15.17 and Section 13)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, with `K'` the product of the old slots), Section 13 (the frame on the words of the codes).

With the codes placed by ranges (`CodeRanges`) and on the palette (`Fine.PaletteFrameData`), the identity of every
sort a member between its two charts:

* `CodeRanges.pairSlotWord_bank`: the old word of the sorts of `n` pairs is a member onto the chart of the pairs;
* `CodeRanges.wordCast_bank`: two equal words in the codes have the same chart;
* `CodeRanges.adjoinedTup_symm_bank`: **the tuples of the old slots beside the pairs are a member onto the frame with
  the pairs adjoined**. The frame with the pairs adjoined is placed through its old word, which is the old word of
  the opening followed by that of the pairs (`oldWord_adjoinedSort`, `adjoinedWordEquiv_eq`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord tupWord)
open SymPlGH.Record.Direct (frameCableWord frameCableChart)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_adj ofEquiv_trans ofEquiv_prod ofEquiv_refl
  ofEquiv_mul mul_ofEquiv)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData (Lp) F Yl)

/-- **The old word of the sorts of the pairs is a member onto the chart of the pairs**, when the identity of every
sort is a member between its two charts. -/
theorem pairSlotWord_bank
    (hOld : ∀ s : Bool, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inl s)))
      (shores (Dd.codeWord s)) (currents (Cr.amb (Sum.inl s))) (currents (Dd.codeWord s))
      (Cr.codeChart (Sum.inl s)) (Dd.codeChart s)) : ∀ n : ℕ,
    ofEquiv ((tupWord F G M (pairSlotSorts n)).trans (pairSlotTupEquiv F n)) ∈ (Lp).currentCodeMapBank
      (shores (Cr.wordAmb (oldWord τ (pairSlotSorts n)))) (Dd.pairsShores n)
      (currents (Cr.wordAmb (oldWord τ (pairSlotSorts n)))) (Dd.pairsCurrents n)
      (Cr.wordChart (oldWord τ (pairSlotSorts n))) (Dd.pairsChart n)
  | 0 => by
    have e : ofEquiv ((tupWord F G M (pairSlotSorts 0)).trans (pairSlotTupEquiv F 0)) =
        (1 : Matrix Unit Unit ℂ).submatrix (Fine.PaletteFrameData.pairsNilEquiv F) (Equiv.refl _) := by
      ext a b
      rw [ofEquiv_apply, ite_eq_left (funext fun i => i.elim0)]
      rfl
    rw [e]
    exact (Lp).currentCodeMapBank_recastCuts Dd.emptyWire rfl rfl rfl rfl rfl rfl (Equiv.refl _)
      (Fine.PaletteFrameData.pairsNilEquiv F) (by ext z x; exact (Cr.wordChart_nil_apply z x).symm) rfl
  | n + 1 => by
    have pair := (Lp).currentCodeMapBank_assocOutputLeft ((Lp).currentCodeMapBank_parallel (hOld false)
      ((Lp).currentCodeMapBank_parallel (hOld true) (pairSlotWord_bank hOld n)))
    have hE : (tupWord F G M (pairSlotSorts (n + 1))).trans (pairSlotTupEquiv F (n + 1)) =
        ((Equiv.refl (F.X false)).prodCongr ((Equiv.refl (F.X true)).prodCongr
          ((tupWord F G M (pairSlotSorts n)).trans (pairSlotTupEquiv F n)))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true)) :=
      Equiv.ext fun _ => rfl
    have k : ofEquiv (((Equiv.refl (F.X false)).prodCongr ((Equiv.refl (F.X true)).prodCongr
          ((tupWord F G M (pairSlotSorts n)).trans (pairSlotTupEquiv F n)))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true))) =
        (((1 : Matrix (F.X false) (F.X false) ℂ) ⊗ₖ ((1 : Matrix (F.X true) (F.X true) ℂ) ⊗ₖ
          ofEquiv ((tupWord F G M (pairSlotSorts n)).trans (pairSlotTupEquiv F n)))).submatrix
          (Equiv.prodAssoc _ _ _) id).submatrix (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm
          id := by
      rw [← ofEquiv_trans, ← ofEquiv_trans, ← ofEquiv_prod, ← ofEquiv_prod, ofEquiv_refl, ofEquiv_refl,
        Matrix.mul_assoc, ofEquiv_mul, ofEquiv_mul, Equiv.symm_symm]
    have hc : Cr.wordChart (Sum.inl false :: Sum.inl true :: oldWord τ (pairSlotSorts n)) =
        orderedProductChart (Cr.codeChart (Sum.inl false))
          (orderedProductChart (Cr.codeChart (Sum.inl true)) (Cr.wordChart (oldWord τ (pairSlotSorts n)))) := by
      rw [Cr.wordChart_cons, Cr.wordChart_cons]
      rfl
    rw [(congrArg ofEquiv hE).trans k]
    refine (Lp).currentCodeMapBank_recastCuts pair rfl rfl ?_ rfl ?_ rfl (Equiv.refl _)
      (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true).symm hc.symm rfl
    · exact ((shores_tensor (Cr.amb (Sum.inl false))
        (.tensor (Cr.amb (Sum.inl true)) (Cr.wordAmb (oldWord τ (pairSlotSorts n))))).trans
        (congrArg (Fin.append (shores (Cr.amb (Sum.inl false))))
          (shores_tensor (Cr.amb (Sum.inl true)) (Cr.wordAmb (oldWord τ (pairSlotSorts n)))))).symm
    · exact ((currents_tensor (Cr.amb (Sum.inl false))
        (.tensor (Cr.amb (Sum.inl true)) (Cr.wordAmb (oldWord τ (pairSlotSorts n))))).trans
        (congrArg (Fin.append (currents (Cr.amb (Sum.inl false))))
          (currents_tensor (Cr.amb (Sum.inl true)) (Cr.wordAmb (oldWord τ (pairSlotSorts n)))))).symm

variable (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
  (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))

include full in
/-- **Two equal words in the codes have the same chart**: the identification of their coordinates is a member. -/
theorem wordCast_bank (ew : EmptyWire D period) {w w' : List (Bool ⊕ τ)} (h : w = w') :
    ofEquiv (Equiv.cast (congrArg (F.toFrob.sum G M).word h)) ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb w))
      (shores (Cr.wordAmb w')) (currents (Cr.wordAmb w)) (currents (Cr.wordAmb w')) (Cr.wordChart w)
      (Cr.wordChart w') := by
  subst h
  rw [Equiv.cast_refl, ofEquiv_refl]
  exact Cr.wordChart_wire full ew w

include full in
/-- **The tuples of the old slots beside the pairs are a member onto the frame with the pairs adjoined**: the old
slots and the pairs are read back on their old words (the adjoints of `tupWord_bank` and `pairSlotWord_bank`),
appended, identified with the old word of the frame with the pairs adjoined (`oldWord_adjoinedSort`), and read on
its frame (`tupWord_bank`); the composite is the inverse of `adjoinedTupEquiv` (`adjoinedWordEquiv_eq`). -/
theorem adjoinedTup_symm_bank (adj : (Lp).AdjointClosed) (ew : EmptyWire D period)
    (hOld : ∀ s : Bool, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inl s)))
      (shores (Dd.codeWord s)) (currents (Cr.amb (Sum.inl s))) (currents (Dd.codeWord s))
      (Cr.codeChart (Sum.inl s)) (Dd.codeChart s)) (O : OuterOpening F) (n : ℕ) :
    ofEquiv (adjoinedTupEquiv F O n).symm ∈ (Lp).currentCodeMapBank
      (Fin.append (Dd.frameShores O.sort) (Dd.pairsShores n)) (Dd.frameShores (adjoinedSort F O n))
      (Fin.append (Dd.frameCurrents O.sort) (Dd.pairsCurrents n)) (Dd.frameCurrents (adjoinedSort F O n))
      (orderedProductChart (Dd.frameChart O.sort) (Dd.pairsChart n)) (Dd.frameChart (adjoinedSort F O n)) := by
  have hw := oldWord_adjoinedSort (τ := τ) F O n
  let Φ : F.Tup O.sort × (Fin n → F.X false × F.X true) ≃ F.Tup (adjoinedSort F O n) :=
    ((tupWord F G M O.sort).symm.prodCongr
        ((tupWord F G M (pairSlotSorts n)).trans (pairSlotTupEquiv F n)).symm).trans
      ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (oldWord τ (pairSlotSorts n))).symm.trans
        ((Equiv.cast (congrArg (F.toFrob.sum G M).word hw.symm)).trans (tupWord F G M (adjoinedSort F O n))))
  have hΦ : (adjoinedTupEquiv F O n).symm = Φ := by
    refine Equiv.ext fun y => ?_
    obtain ⟨z, rfl⟩ := (adjoinedTupEquiv F O n).surjective y
    rw [Equiv.symm_apply_apply]
    have hz := adjoinedWordEquiv_eq F G M O n z
    show z = (tupWord F G M (adjoinedSort F O n)) ((Equiv.cast (congrArg (F.toFrob.sum G M).word hw.symm))
      ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (oldWord τ (pairSlotSorts n))).symm
        ((tupWord F G M O.sort).symm (adjoinedTupEquiv F O n z).1,
          (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm (adjoinedTupEquiv F O n z).2))))
    rw [← hz]
    simp only [adjoinedWordEquiv, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq, Equiv.apply_symm_apply]
  have m₁ := (Lp).currentCodeMapBank_parallel (adj (Cr.tupWord_bank Dd hOld O.sort))
    (adj (Cr.pairSlotWord_bank Dd hOld n))
  rw [ofEquiv_adj, ofEquiv_adj, ofEquiv_prod] at m₁
  have m₂ := Cr.bank_split_in (oldWord τ O.sort) (oldWord τ (pairSlotSorts n))
    (Cr.wordChart_wire full ew (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n)))
  rw [← mul_ofEquiv, Matrix.one_mul] at m₂
  have m₃ := Cr.wordCast_bank full ew hw.symm
  have m₄ := Cr.tupWord_bank Dd hOld (adjoinedSort F O n)
  have iso₁ := orderedProductChart_isometry _ _ (Cr.wordChart_iso (oldWord τ O.sort))
    (Cr.wordChart_iso (oldWord τ (pairSlotSorts n)))
  have iso₂ := Cr.wordChart_iso (oldWord τ O.sort ++ oldWord τ (pairSlotSorts n))
  have iso₃ := Cr.wordChart_iso (oldWord τ (adjoinedSort F O n))
  have h₁₂ := (Lp).currentCodeMapBank_series (by convert iso₁) m₁ m₂
  have h₁₃ := (Lp).currentCodeMapBank_series (by convert iso₂) h₁₂ m₃
  have h₁₄ := (Lp).currentCodeMapBank_series (by convert iso₃) h₁₃ m₄
  rw [ofEquiv_trans, ofEquiv_trans, ofEquiv_trans] at h₁₄
  rw [hΦ]
  exact h₁₄

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
