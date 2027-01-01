module

public import SymPlGH.Paper.Section14LeafF8PassageInterface

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of the names of the decoder word of the readout of `F₈` (Section 14)

The labelled names of the route at the letters of the word `M̂_f^∨ W^{(3)} A_R` of the readout, block by block:

* `routeLabelledName_block`: the name of an old letter has the blocks of the labelled name of its key, renumbered;
* `carrierKey_block`: every copy passes the dual of a carrier `W` by the transposed class passage of the carrier, in
  the conjugate coordinates of the letter;
* `currentKey_block`: the copy `D_v` passes the dual of a field current of `Bank_L` by the transposed restriction of
  the matrix cable of `v` to the carried atom chart, in the conjugate coordinates of the letter;
* `strandName_block`: every copy passes the strand `A_R` by the passage of the class code through `A_R` at the source
  one.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8.Permit

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped Matrix

section General

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode}

/-- The blocks of a labelled name moved along an equality of its dimension are its blocks, renumbered. -/
theorem LabelledName.cast_block {n n' : ℕ} {σ σ' : Equiv.Perm R} {s₀ s₀' : LocalCode R} (hn : n = n')
    (hσ : σ = σ') (hs : s₀ = s₀') (N : LabelledName F₀ n σ s₀) (o : Bool) (c : LocalCode R)
    (a b : (localFamily (R := R) F₀).X c) :
    passageBlock (((N.cast hn hσ hs).carrier o).pass c) a b =
      (passageBlock ((N.carrier o).pass c) a b).submatrix (Fin.cast hn.symm) (Fin.cast hn.symm) := by
  subst hn hσ hs
  rfl

/-- A labelled name moved along equalities of its permutation and its reading code has its carriers. -/
theorem LabelledName.cast_carrier_self {n : ℕ} {σ σ' : Equiv.Perm R} {s₀ s₀' : LocalCode R} (hσ : σ = σ')
    (hs : s₀ = s₀') (N : LabelledName F₀ n σ s₀) : (N.cast rfl hσ hs).carrier = N.carrier := by
  subst hσ hs
  rfl

end General

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

theorem letter_mem_old (k : EntranceTableKey D period phasePeriod DL DR) :
    tableLetterIndex D DL DR k ∈ (routeTable X (routeTyping X)).oldLetters :=
  ((routeLetters X).mem_oldLetters _).mpr ⟨k, rfl⟩

theorem dim_letter (k : EntranceTableKey D period phasePeriod DL DR) :
    (routeTable X (routeTyping X)).alphabet.dim (tableLetterIndex D DL DR k) =
      (routeLetters X).dim (tableLetterIndex D DL DR k) :=
  (routeTable_dim_old X _ (letter_mem_old X k)).trans rfl

theorem keyName_block_congr {k k' : EntranceTableKey D period phasePeriod DL DR} (h : k = k') {m : ℕ}
    (e : (routeLetters X).dim (tableLetterIndex D DL DR k) = m)
    (e' : (routeLetters X).dim (tableLetterIndex D DL DR k') = m) (o : Bool) (c : VariantCode D DL DR C) (a b) :
    (passageBlock (((routeKeyLabelledName X k).carrier o).pass c) a b).submatrix (Fin.cast e.symm) (Fin.cast e.symm) =
      (passageBlock (((routeKeyLabelledName X k').carrier o).pass c) a b).submatrix (Fin.cast e'.symm)
        (Fin.cast e'.symm) := by
  subst h
  rfl

/-- **The blocks of the labelled name of an old letter are those of its key.** -/
theorem routeLabelledName_block (k : EntranceTableKey D period phasePeriod DL DR) (o : Bool) (c : VariantCode D DL DR C)
    (a b) :
    passageBlock (((routeLabelledName X (routeTyping X) (tableLetterIndex D DL DR k)
        (letter_mem_names X k)).carrier o).pass c) a b =
      (passageBlock (((routeKeyLabelledName X k).carrier o).pass c) a b).submatrix
        (Fin.cast (dim_letter X k)) (Fin.cast (dim_letter X k)) := by
  unfold routeLabelledName
  rw [dite_eq_left_of_eq_true (eq_true (letter_mem_old X k)), LabelledName.cast_block]
  exact keyName_block_congr X (keyAt_index _ _ (tableLetterIndex_injective D DL DR) k)
    (routeName_dim_key X _ (letter_mem_old X k)) (dim_letter X k).symm o c a b


/-- The coordinates of the letter of the carrier of a tag, from the classes of the carrier. -/
abbrev carrierChange (tag : RightCarryLabel period phasePeriod) :
    Matrix (Fin ((routeLetters X).dim (tableLetterIndex D DL DR (.inl (.inl tag))))) (carrierFine D DR) ℂ :=
  letterChange (routeLetters X) (.inl (.inl tag))

/-- **The blocks of the dual of a carrier `W`**: every copy passes the dual carrier by the transposed class passage,
in the conjugate coordinates of the letter. -/
theorem carrierKey_block (tag : RightCarryLabel period phasePeriod) (v : ClassVariant D DL DR C)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    passageBlock (((routeKeyLabelledName X (.inl (.inl tag))).carrier true).pass (.inl v)) K K' =
      (carrierChange X tag).map star * (passageBlock (SymPlGH.Paper.LeafF8.carrierPass D DL DR C tag) K' K)ᵀ *
        ((carrierChange X tag).map star)ᴴ := by
  simp only [routeKeyLabelledName, carrierLabelledName, LabelledName.ofNameCarriersComap_carrier,
    CodeFamily.Carrier.comap_pass, carrierNameCarriers, SymPlGH.Even.Record.NameCarriers.ofCarrier]
  erw [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.conj_block]
  unfold unitaryConj
  refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
  simp only [SymPlGH.Record.Direct.CodeFamily.Carrier.mate]
  ext i j
  simp only [passageBlock, oppositeProbePassage, Matrix.transpose_apply, Matrix.submatrix_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.of_apply]
  erw [entranceCarrierW_pass]
  rfl


/-- The coordinates of the letter of the field current of a label of `Bank_L` on a path `u → 1`, from the atoms. -/
abbrev currentChange (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1}) :
    Matrix (Fin ((routeLetters X).dim (tableLetterIndex D DL DR (.inr (.inr (.inl (x, u)))))))
      (Fin L.split.blockCount) ℂ :=
  letterChange (routeLetters X) (.inr (.inr (.inl (x, u))))

/-- **The blocks of the dual of a field current of `Bank_L`**: the copy `D_v` passes the dual field current by the
transposed restriction of the matrix cable of `v` to the carried atom chart, in the conjugate coordinates of the
letter. -/
theorem currentKey_block (x : DL.Label) (u : {u : NativeSourceUnit period phasePeriod // u.val.val ≠ 1})
    (v : ClassVariant D DL DR C)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    passageBlock (((routeKeyLabelledName X (.inr (.inr (.inl (x, u))))).carrier true).pass (.inl v)) K K' =
      (currentChange X x u).map star *
        (passageBlock (restrictProbePassage (L.carriedAtomProbeChart x.selected.representative DL.root)
          (mixedProbePassage v.val v.val)) K' K)ᵀ * ((currentChange X x u).map star)ᴴ := by
  simp only [routeKeyLabelledName, leftBankLabelledName, LabelledName.ofNameCarriersOne_carrier, bankNameCarriers,
    SymPlGH.Even.Record.NameCarriers.ofCarrier]
  erw [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.conj_block]
  unfold unitaryConj
  refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
  simp only [SymPlGH.Record.Direct.CodeFamily.Carrier.mate]
  ext i j
  simp only [passageBlock, oppositeProbePassage, Matrix.transpose_apply, Matrix.submatrix_apply,
    Equiv.prodComm_apply]
  erw [bankCarrier_pass]
  change _ = restrictProbePassage _ (mixedProbePassage v.val v.val) _ _
  rw [← variantProbe_passage D DL DR C X.fixed v]
  rfl
  · exact map_star_iso (letterChange_iso _ _)
  · exact map_star_coiso (letterChange_coiso _ _)


theorem strandR_not_old :
    (routeTable X (routeTyping X)).L.strandR ∉ (routeTable X (routeTyping X)).oldLetters :=
  (routeTable X (routeTyping X)).physicalLetters.2.1

/-- **The blocks of the strand `A_R`**: every copy passes the strand by the passage of the class code through `A_R`
at the source one, in the physical coordinates of the letter. -/
theorem strandName_block (v : ClassVariant D DL DR C)
    (K K' : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :
    passageBlock (((strandName X).carrier false).pass (.inl v)) K K' =
      physicalChange (dim_strandR X) *
        passageBlock (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode) K K' *
        (physicalChange (dim_strandR X))ᴴ := by
  unfold strandName routeLabelledName
  rw [dite_eq_right_of_eq_false (eq_false (strandR_not_old X)), dite_eq_left_of_eq_true (eq_true rfl),
    LabelledName.cast_carrier_self]
  simp only [rightRailLabelledName, LabelledName.ofNameCarriersOne_carrier, railNameCarriers,
    SymPlGH.Even.Record.NameCarriers.ofCarrier]
  erw [SymPlGH.Evaluation.Frames.CodeFamily.Carrier.conj_block]
  · erw [railCarrier_pass, localProbeR_passage]
    rfl
  · exact physicalChange_iso _
  · exact physicalChange_coiso _

end SymPlGH.Paper.LeafF8.Permit
