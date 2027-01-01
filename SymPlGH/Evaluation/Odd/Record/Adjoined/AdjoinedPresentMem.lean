module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedNewCodes
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameSplit
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lift of a member to the frame with the pairs adjoined is a member (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, with `K'` the product of the old slots), Section 15 (supported
actual maps), Lemma 13.19.

The presentation `i` of the frame word over the adjoined frame (`FrameChain.adjoinedPresent`) is a member between the
chart of the frame word and the chart of the adjoined frame beside the cell word of the new points
(`CodeRanges.adjoinedPresent_bank`): the permutation diagram putting the old points first, the split of the appended
word, the old slots on the frame of the palette (`tupWord_bank`), the new points on their codes, the new codes
regrouped (`newCodes_bank`) and the frame with the pairs adjoined (`adjoinedTup_symm_bank`). So the lift
`(i ⊗ 1) G (i ⊗ 1)ᴴ` of a member `G` beside a word `U` is a member of the opened frame data
(`CodeRanges.adjoinedLift_mem`), when the chart of `U` is isometric.
-/

noncomputable section
set_option autoImplicit false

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

namespace CodeRanges

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData (Lp) F Yl)

omit [NeZero period] in
/-- **Relabelling the pairs along an equality of their numbers is a member.** -/
theorem pairsRelabel_bank {m m' : ℕ} (h : m = m') :
    ofEquiv ((finCongr h).arrowCongr (Equiv.refl (F.X false × F.X true))) ∈ (Lp).currentCodeMapBank
      (Dd.pairsShores m) (Dd.pairsShores m') (Dd.pairsCurrents m) (Dd.pairsCurrents m') (Dd.pairsChart m)
      (Dd.pairsChart m') := by
  subst h
  have e : (finCongr (rfl : m = m)).arrowCongr (Equiv.refl (F.X false × F.X true)) = Equiv.refl _ :=
    Equiv.ext fun _ => rfl
  rw [e, ofEquiv_refl]
  exact Dd.pairsChart_wire m

variable (Pcar : ∀ a, F.Carrier (Yl a)) (lw : τ → Word L)
  (eI : ∀ t, Cr.I (Sum.inr t) ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)

/-- **The presentation of the frame word over the adjoined frame is a member** between the chart of the frame word
and the chart of the adjoined frame beside the cell word of the new points. -/
theorem adjoinedPresent_bank (adj : (Lp).AdjointClosed) (ew : EmptyWire D period)
    (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
    (hP : Dd.SlotPassesBank Pcar)
    (hOld : ∀ s : Bool, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inl s)))
      (shores (Dd.codeWord s)) (currents (Cr.amb (Sum.inl s))) (currents (Dd.codeWord s))
      (Cr.codeChart (Sum.inl s)) (Dd.codeChart s))
    (hNew : ∀ t, ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (Cr.amb (Sum.inr t)))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (Cr.ambChart (Sum.inr t))
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t)))) :
    FrameChain.adjoinedPresent F G M C O Pcar (fun t => Cr.emb (Sum.inr t)) lw eI ∈ (Lp).currentCodeMapBank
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
  have m₄ := (Lp).currentCodeMapBank_parallel (Dd.frame_wire O.sort)
    (Cr.newCodes_bank Dd Pcar lw eI full ew adj hP hNew (FrameChain.newSorts F G M C))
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
  rw [← hΨ, ← ofEquiv_trans, Matrix.mul_assoc] at h₅
  rw [hrow, Matrix.mul_assoc, Matrix.mul_assoc]
  exact h₅

/-- **The lift of a member beside a word to the frame with the pairs adjoined is a member of the opened frame
data** (StatementA), when the chart of the word is isometric. -/
theorem adjoinedLift_mem {Yu : Type} [Fintype Yu] [DecidableEq Yu] {U : Word (Letter (Lp))}
    (χU : Matrix (Fin (len U) → Fin q ⊕ Fin q) Yu ℂ) {Wl : Word L} (eu : Yu ≃ Fine.wordTy Yl Wl)
    (Gm : Matrix (C.frameCode.H × Yu) (C.frameCode.H × Yu) ℂ) (hχ : χUᴴ * χU = 1)
    (adj : (Lp).AdjointClosed) (ew : EmptyWire D period) (hP : Dd.SlotPassesBank Pcar)
    (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
      (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
    (hOld : ∀ s : Bool, (1 : Matrix (F.X s) (F.X s) ℂ) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inl s)))
      (shores (Dd.codeWord s)) (currents (Cr.amb (Sum.inl s))) (currents (Dd.codeWord s))
      (Cr.codeChart (Sum.inl s)) (Dd.codeChart s))
    (hNew : ∀ t, ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (Cr.amb (Sum.inr t)))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (Cr.ambChart (Sum.inr t))
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t))))
    (heu : ofEquiv eu ∈ (Lp).currentCodeMapBank (shores U) (Dd.palShores Wl) (currents U) (Dd.palCurrents Wl) χU
      (Dd.palChart Wl))
    (hGm : Gm ∈ (Lp).ScaledMem (shores (.tensor (Cr.wordAmb C.frameWord) U))
      (shores (.tensor (Cr.wordAmb C.frameWord) U)) (currents (.tensor (Cr.wordAmb C.frameWord) U))
      (currents (.tensor (Cr.wordAmb C.frameWord) U)) (orderedProductChart (Cr.wordChart C.frameWord) χU)
      (orderedProductChart (Cr.wordChart C.frameWord) χU)) :
    (FrameChain.adjoinedLift F G M C O Pcar (fun t => Cr.emb (Sum.inr t)) lw eI Gm).submatrix
        ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.refl _).prodCongr eu.symm))
        ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.refl _).prodCongr eu.symm)) ∈
      Dd.mem (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))
        (.tensor (FrameChain.newCellWord F G M C lw) Wl) (.tensor (FrameChain.newCellWord F G M C lw) Wl) := by
  have hi := Cr.adjoinedPresent_bank Dd Pcar lw eI C O adj ew full hP hOld hNew
  have hQ := (Lp).currentCodeMapBank_assocOutputRight ((Lp).currentCodeMapBank_parallel hi heu)
  have hQe : (FrameChain.presentFrame F G M C O Pcar (fun t => Cr.emb (Sum.inr t)) lw eI ⊗ₖ
      (1 : Matrix Yu Yu ℂ)).submatrix ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.refl _).prodCongr eu.symm)) id =
      (FrameChain.adjoinedPresent F G M C O Pcar (fun t => Cr.emb (Sum.inr t)) lw eI ⊗ₖ ofEquiv eu).submatrix
        (Equiv.prodAssoc _ _ _).symm id := by
    ext ⟨a, w, y⟩ ⟨h, z⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id, Matrix.one_apply, Equiv.symm_apply_eq]
    rfl
  rw [← hQe] at hQ
  rw [shores_tensor, currents_tensor] at hGm
  have hiso := orderedProductChart_isometry _ _ (Cr.wordChart_iso C.frameWord) hχ
  have h₁ := ResiduePalette.scaledMem_series (by convert hiso; rfl) hGm (ResiduePalette.scaledMem_of_mem hQ)
  have h₂ := ResiduePalette.scaledMem_series (by convert hiso) (ResiduePalette.scaledMem_of_mem (adj hQ)) h₁
  unfold FrameChain.adjoinedLift
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_id_id, ← Matrix.conjTranspose_submatrix]
  exact h₂

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
