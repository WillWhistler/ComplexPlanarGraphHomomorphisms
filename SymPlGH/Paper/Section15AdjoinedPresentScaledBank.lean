module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentMem
public import SymPlGH.Paper.Section15RegroupBank

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15: the presentation over the adjoined frame is a member up to a scale of the new codes

Lemma 15.17. For the presentation `i` of the frame word over the adjoined frame with any isometries `emb` of the new
codes into opened coordinates (not necessarily the ambient isometries of the code ranges), when the opened new codes,
regrouped, are a member up to a scalar `b` between the chart of the new word and the chart of the pairs beside the cell
word, `b • i` is a member between the chart of the frame word and the chart of the adjoined frame beside the cell word
(`CodeRanges.adjoinedPresent_bank_scaled`). The other steps are those of `CodeRanges.adjoinedPresent_bank`: the
permutation diagram putting the old points first, the split of the appended word, the old slots on the frame of the
palette and the frame with the pairs adjoined.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Codes.CopyFrame (oldWord tupWord)
open SymPlGH.Record.Direct (frameCableWord frameCableChart isometry_submatrix)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_trans ofEquiv_prod ofEquiv_refl ofEquiv_mul)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace CodeRanges

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData (Lp) F Yl)

variable (Pcar : ∀ a, F.Carrier (Yl a)) (lw : τ → Word L)
  (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)

/-- **The presentation of the frame word over the adjoined frame is a member up to the scale of the new codes**
between the chart of the frame word and the chart of the adjoined frame beside the cell word of the new points. -/
theorem adjoinedPresent_bank_scaled (adj : (Lp).AdjointClosed) (ew : EmptyWire D period)
    (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
    (hP : Dd.SlotPassesBank Pcar)
    (hOld : ∀ s : Bool, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inl s)))
      (shores (Dd.codeWord s)) (currents (Cr.amb (Sum.inl s))) (currents (Dd.codeWord s))
      (Cr.codeChart (Sum.inl s)) (Dd.codeChart s))
    {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
    (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)) (b : ℂ)
    (hN : b • (regroupMat Pcar I lw eI (FrameChain.newSorts F G M C) *
        FrameChain.listEmb emb (FrameChain.newSorts F G M C)) ∈
      (Lp).currentCodeMapBank (shores (Cr.wordAmb ((FrameChain.newSorts F G M C).map Sum.inr)))
        (Fin.append (Dd.pairsShores (FrameChain.newSorts F G M C).length)
          (Dd.palShores (regroupWord lw (FrameChain.newSorts F G M C))))
        (currents (Cr.wordAmb ((FrameChain.newSorts F G M C).map Sum.inr)))
        (Fin.append (Dd.pairsCurrents (FrameChain.newSorts F G M C).length)
          (Dd.palCurrents (regroupWord lw (FrameChain.newSorts F G M C))))
        ((Cr.wordChart ((FrameChain.newSorts F G M C).map Sum.inr)).submatrix id
          (FrameChain.wordMapInr F G M (FrameChain.newSorts F G M C)).symm)
        (orderedProductChart (Dd.pairsChart (FrameChain.newSorts F G M C).length)
          (Dd.palChart (regroupWord lw (FrameChain.newSorts F G M C))))) :
    b •     FrameChain.adjoinedPresent F G M C O Pcar emb lw eI ∈ (Lp).currentCodeMapBank
      (shores (Cr.wordAmb C.frameWord))
      (Dd.fullShores (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) (FrameChain.newCellWord F G M C lw))
      (currents (Cr.wordAmb C.frameWord))
      (Dd.fullCurrents (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) (FrameChain.newCellWord F G M C lw))
      (Cr.wordChart C.frameWord)
      (Dd.fullChart (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) (FrameChain.newCellWord F G M C lw)) := by
  have hlen : (FrameChain.newSorts F G M C).length = Fintype.card (Σ t, C.X (Sum.inr t)) := List.length_ofFn
  -- the permutation diagram putting the old points first
  have m₁ := WordMem.mem_wordChart Cr (Cr.diagMem_permDiag ew _ _ _ (FrameChain.placesOld_symm_get F G M C O))
  -- the split of the appended word
  have m₂ := Cr.bank_split_out (oldWord τ O.sort) (FrameChain.newWord F G M C)
    (Cr.wordChart_wire full ew (oldWord τ O.sort ++ FrameChain.newWord F G M C))
  rw [one_submatrix_ofEquiv, Equiv.symm_symm] at m₂
  -- the old slots and the new points
  have mc := Cr.wordCast_bank full ew (FrameChain.newWord_eq_map F G M C)
  have mi := (Lp).currentCodeMapBank_recastCuts
    (Cr.wordChart_wire full ew ((FrameChain.newSorts F G M C).map Sum.inr)) rfl rfl rfl rfl rfl rfl (Equiv.refl _)
    (FrameChain.wordMapInr F G M (FrameChain.newSorts F G M C)).symm rfl rfl
  rw [Equiv.coe_refl, one_submatrix_ofEquiv, Equiv.symm_symm] at mi
  have isoN := Cr.wordChart_iso ((FrameChain.newSorts F G M C).map Sum.inr)
  have m₃b := (Lp).currentCodeMapBank_series (by convert isoN) mc mi
  rw [ofEquiv_trans] at m₃b
  have m₃ := (Lp).currentCodeMapBank_parallel (Cr.tupWord_bank Dd hOld O.sort) m₃b
  rw [ofEquiv_prod] at m₃
  have isoON := orderedProductChart_isometry _ _ (Cr.wordChart_iso (oldWord τ O.sort))
    (Cr.wordChart_iso (FrameChain.newWord F G M C))
  have m₂₃ := (Lp).currentCodeMapBank_series (by convert isoON) m₂ m₃
  rw [ofEquiv_trans] at m₂₃
  -- the new codes regrouped
  have m₄ := (Lp).currentCodeMapBank_parallel (Dd.frame_wire O.sort) hN
  rw [Matrix.kronecker_smul] at m₄
  -- the frame with the pairs adjoined
  have w₅ := (Lp).currentCodeMapBank_parallel (Dd.pairsChart_wire (FrameChain.newSorts F G M C).length)
    (Dd.pal_wire (FrameChain.newCellWord F G M C lw))
  rw [Matrix.one_kronecker_one] at w₅
  have w₅' := (Lp).currentCodeMapBank_parallel (Dd.frame_wire O.sort) w₅
  rw [Matrix.one_kronecker_one] at w₅'
  have m₅a := (Lp).currentCodeMapBank_assocOutputLeft w₅'
  rw [one_submatrix_ofEquiv] at m₅a
  have m₅b := (Lp).currentCodeMapBank_parallel
    ((Lp).currentCodeMapBank_parallel (Dd.frame_wire O.sort) (pairsRelabel_bank Dd hlen))
    (Dd.pal_wire (FrameChain.newCellWord F G M C lw))
  rw [← ofEquiv_refl, ofEquiv_prod, ← ofEquiv_refl, ofEquiv_prod] at m₅b
  have m₅c := (Lp).currentCodeMapBank_parallel
    (Cr.adjoinedTup_symm_bank Dd full adj ew hOld O (Fintype.card (Σ t, C.X (Sum.inr t))))
    (Dd.pal_wire (FrameChain.newCellWord F G M C lw))
  rw [← ofEquiv_refl, ofEquiv_prod] at m₅c
  -- the composite
  have iso₁ := Cr.wordChart_iso (oldWord τ O.sort ++ FrameChain.newWord F G M C)
  have iso₂ := orderedProductChart_isometry _ _ (Dd.frame_iso O.sort)
    (isometry_submatrix _ (FrameChain.wordMapInr F G M (FrameChain.newSorts F G M C)).symm isoN)
  have iso₃ := orderedProductChart_isometry _ _ (Dd.frame_iso O.sort) (orderedProductChart_isometry _ _
    (Dd.pairsChart_iso (FrameChain.newSorts F G M C).length) (Dd.pal_iso (FrameChain.newCellWord F G M C lw)))
  have iso₄ := orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (Dd.frame_iso O.sort)
    (Dd.pairsChart_iso (FrameChain.newSorts F G M C).length)) (Dd.pal_iso (FrameChain.newCellWord F G M C lw))
  have iso₅ := orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (Dd.frame_iso O.sort)
    (Dd.pairsChart_iso (Fintype.card (Σ t, C.X (Sum.inr t))))) (Dd.pal_iso (FrameChain.newCellWord F G M C lw))
  have h₁ := (Lp).currentCodeMapBank_series (by convert iso₁) m₁ m₂₃
  have h₂ := (Lp).currentCodeMapBank_series (by convert iso₂ <;> rfl) h₁ m₄
  have h₃ := (Lp).currentCodeMapBank_series (by convert iso₃) h₂ m₅a
  have h₄ := (Lp).currentCodeMapBank_series (by convert iso₄) h₃ m₅b
  have h₅ := (Lp).currentCodeMapBank_series (by convert iso₅) h₄ m₅c
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ofEquiv_trans, ofEquiv_trans] at h₅
  -- the presentation in this form
  have hrow : ∀ N : Matrix ((F.Tup O.sort × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) ×
      Fine.wordTy Yl (FrameChain.newCellWord F G M C lw)) ((F.toFrob.sum G M).word C.frameWord) ℂ,
      N.submatrix (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id) id =
        ofEquiv ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)).symm * N :=
    fun N => (ofEquiv_mul ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)).symm
        N).symm
  have hΨ : (((Equiv.refl (F.Tup O.sort)).prodCongr (((FrameChain.newPlaces F G M C).arrowCongr
      (Equiv.refl (F.X false × F.X true))).prodCongr
        (Equiv.refl (Fine.wordTy Yl (FrameChain.newCellWord F G M C lw))))).trans (Equiv.prodAssoc _ _ _).symm).trans
      ((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)).symm =
      (Equiv.prodAssoc _ _ _).symm.trans
        ((((Equiv.refl (F.Tup O.sort)).prodCongr ((finCongr hlen).arrowCongr
          (Equiv.refl (F.X false × F.X true)))).prodCongr
          (Equiv.refl (Fine.wordTy Yl (FrameChain.newCellWord F G M C lw)))).trans
          ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t)))).symm.prodCongr (Equiv.refl _))) := by
    refine Equiv.ext fun ⟨t, f, w⟩ => ?_
    refine Prod.ext ?_ rfl
    show (adjoinedTupEquiv F O _).symm (t, _) = (adjoinedTupEquiv F O _).symm (t, _)
    congr 2
    funext i
    simp [Equiv.arrowCongr_apply, FrameChain.newPlaces, FrameChain.newPoint]
    show f (((finCongr hlen).trans C.newEnum.symm).symm
      (C.newEnum.symm i)) = _
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rfl
  unfold FrameChain.adjoinedPresent FrameChain.adjoinedPresentProd
  simp only [Matrix.mul_smul, Matrix.smul_mul] at h₅
  rw [← hΨ, ← ofEquiv_trans, Matrix.mul_assoc] at h₅
  rw [hrow, Matrix.mul_assoc, Matrix.mul_assoc]
  exact h₅


section NewCodes

variable {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  {amb : τ → Word (Letter (Lp))} {ambChart : ∀ t, Matrix (Fin (len (amb t)) → Fin q ⊕ Fin q) (I t) ℂ}
  (bs : τ → ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- **The isometries of a list of new codes into opened coordinates are a member up to the product of their scales**,
from the chart of the new word to the ambient charts, when each is a member up to its scale from the chart of its
code. -/
theorem listEmb_bank_scaled (ew : EmptyWire D period)
    (hlet : ∀ t, bs t • emb t ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t))) (shores (amb t))
      (currents (Cr.amb (Sum.inr t))) (currents (amb t)) (Cr.codeChart (Sum.inr t)) (ambChart t)) :
    ∀ ts : List τ, (ts.map bs).prod • FrameChain.listEmb emb ts ∈ (Lp).currentCodeMapBank
      (shores (Cr.wordAmb (ts.map Sum.inr))) (shores (regroupAmbWord amb ts))
      (currents (Cr.wordAmb (ts.map Sum.inr))) (currents (regroupAmbWord amb ts))
      ((Cr.wordChart (ts.map Sum.inr)).submatrix id (FrameChain.wordMapInr F G M ts).symm)
      (regroupAmbChart amb I ambChart ts)
  | [] => by
    have e : (([] : List τ).map bs).prod • FrameChain.listEmb emb [] =
        (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl _) (Equiv.refl _) := by
      ext a b
      simp [FrameChain.listEmb]
    rw [e]
    exact (Lp).currentCodeMapBank_recastCuts ew rfl rfl rfl rfl rfl rfl (Equiv.refl _) (Equiv.refl _)
      (by ext z y; exact (Cr.wordChart_nil_apply _ _).symm) rfl
  | t :: ts => by
    have pair := (Lp).currentCodeMapBank_parallel (hlet t) (listEmb_bank_scaled ew hlet ts)
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul] at pair
    have hc : Cr.wordChart (Sum.inr t :: ts.map Sum.inr) =
        orderedProductChart (Cr.codeChart (Sum.inr t)) (Cr.wordChart (ts.map Sum.inr)) :=
      Cr.wordChart_cons _ _
    have e : ((t :: ts).map bs).prod • FrameChain.listEmb emb (t :: ts) =
        (bs t * (ts.map bs).prod) • (emb t ⊗ₖ FrameChain.listEmb emb ts) := by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [e]
    refine (Lp).currentCodeMapBank_recastCuts pair rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ rfl
    · exact (shores_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
    · exact (shores_tensor (amb t) (regroupAmbWord amb ts)).symm
    · exact (currents_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
    · exact (currents_tensor (amb t) (regroupAmbWord amb ts)).symm
    · exact (congrArg (fun X => X.submatrix id ⇑(FrameChain.wordMapInr F G M (t :: ts)).symm) hc).symm

end NewCodes

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
