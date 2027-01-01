module

public import SymPlGH.Even.Direct.Table.TableProducts

/-!
# The current products of the bank of the shore R

Lemma 14.13. The mirror of the products of `Bank_L` (TableProducts): for two currents of `Bank_R` the
product row at the mirrored source, the product, adjoint product and flagged vacuum states, actual and natural for
both strands (the vacuum for the strand `A_L`), with `R₁₂(ω₁ ⊗ ω₂) = ω₁₂` and `R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` up to units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The comparison of the coordinates of the letter of a current of `Bank_R` with the chart of the current,
on the numbered coordinates. -/
def bankTR (M : TableBank DL DR true) : Matrix (Fin (E.dim (E.bankN true M))) (Fin T.split.blockCount) ℂ :=
  Matrix.of fun a x => ((E.bankJR M)ᴴ * (DR.labelPacketCut M).chart)
    ((E.eX (bankKey (period := period) (phasePeriod := phasePeriod) DL DR true M)).symm
      (Fin.cast (E.dim_index (bankKey DL DR true M)) a)) x

/-- **The own passage of a current of `Bank_R` in the table** is the transport of the own passage of its
selected packet (Theorem 14.1). -/
theorem bankOwnTransportR (M : TableBank DL DR true) :
    IsBlockTransport (E.passMatrix true (E.bankN true M, false)) (bankPacketR (C := C) M).own.operator (E.bankTR M) :=
  IsBlockTransport.ofNatBlock (E.dim_index (bankKey DL DR true M)) _ (E.bank_iso_r M) _ _ _
    (fun j i a b => E.bank_own_r M j i a b)

/-- **The opposite passage of a current of `Bank_R` in the table** is the transport of the opposite passage of
its selected packet. -/
theorem bank_opp_transport_r (M : TableBank DL DR true) :
    IsBlockTransport (E.passMatrix false (E.bankN true M, false)) (bankPacketR (C := C) M).opposite.operator
      (E.bankTR M) :=
  IsBlockTransport.ofNatBlock (E.dim_index (bankKey DL DR true M)) _ (E.bank_iso_r M) _ _ _
    (fun j i a b => E.bank_opp_r M j i a b)

/-- The source crossing of the shore R at the source one. -/
abbrev srcR (_E : EvenTableLetters D DL DR C) :=
  (C.source DL.control (nativeSourceOne (phasePeriod := phasePeriod) C.large)).mirrorSource DL.control

/-- **The product row of two currents of `Bank_R`** (for Lemma 14.13): the product current, the coisometry and the
placed product, with the laws of Lemma 14.13 at the source one. -/
def bankProductR (M₁ M₂ : TableBank DL DR true) :
    BankCurrentProduct T DR.control DR.root DR.classes (show DR.Label from M₁) (show DR.Label from M₂)
      E.srcR E.srcR E.srcR :=
  (T.exists_bankCurrentProduct DR.control DR.finiteHost DR.finiteSite DR.root DR.line DR.classes DR.size
    DR.sizeLive DR.sizes DR.average M₁ M₂ E.srcR E.srcR E.srcR DL.control.wire DL.control.wireScale
    (MarkedCheckerboardWrapper.table_map_encoderControlWire DL.control)).some

/-- The fine word of a right bank letter is the neutral channel word. -/
theorem bank_fine_r (M : TableBank DL DR true) :
    E.fine (E.bankN true M) = List.ofFn (neutralChannelWord true) :=
  E.fine_key (bankKey DL DR true M)

/-- The current of a right bank letter is zero. -/
theorem bank_current_r (M : TableBank DL DR true) :
    E.current (E.bankN true M) = List.ofFn (0 : Fin 2 → D.residuePalette.PortCurrent) :=
  E.current_key (bankKey DL DR true M)

/-- The fine word of a right bank letter has length two. -/
theorem bank_fine_length_r (M : TableBank DL DR true) : (E.fine (E.bankN true M)).length = 2 := by
  rw [E.bank_fine_r M, List.length_ofFn]

/-- The fine word of two right bank letters is the appended channel words. -/
theorem wordFine_pairR (M₁ M₂ : TableBank DL DR true) :
    wordFine E.fine [(E.bankN true M₁, false), (E.bankN true M₂, false)] =
      List.ofFn (Fin.append (neutralChannelWord true) (neutralChannelWord true)) := by
  have e : wordFine E.fine [(E.bankN true M₁, false), (E.bankN true M₂, false)] =
      E.fine (E.bankN true M₁) ++ E.fine (E.bankN true M₂) := by
    simp only [wordFine, orFine, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true,
      ite_false]
  rw [e, E.bank_fine_r, E.bank_fine_r]
  exact (List.ofFn_fin_append _ _).symm

/-- The fine word of one right bank letter is its channel word. -/
theorem wordFine_singleR (M : TableBank DL DR true) :
    wordFine E.fine [(E.bankN true M, false)] = List.ofFn (neutralChannelWord true) := by
  simp [wordFine, orFine, E.bank_fine_r]

/-- The current word of two right bank letters is zero. -/
theorem wordCurrent_pairR (M₁ M₂ : TableBank DL DR true) :
    wordCurrent D.residuePalette E.current [(E.bankN true M₁, false), (E.bankN true M₂, false)] =
      List.ofFn (0 : Fin (2 + 2) → D.residuePalette.PortCurrent) := by
  have e : wordCurrent D.residuePalette E.current [(E.bankN true M₁, false), (E.bankN true M₂, false)] =
      E.current (E.bankN true M₁) ++ E.current (E.bankN true M₂) := by
    simp only [wordCurrent, orCurrent, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true,
      ite_false]
  rw [e, E.bank_current_r, E.bank_current_r, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

/-- The current word of one right bank letter is zero. -/
theorem wordCurrent_singleR (M : TableBank DL DR true) :
    wordCurrent D.residuePalette E.current [(E.bankN true M, false)] =
      List.ofFn (0 : Fin 2 → D.residuePalette.PortCurrent) := by
  simp [wordCurrent, orCurrent, E.bank_current_r]

/-- The fine word of two right bank letters has length four. -/
theorem length_pairR (M₁ M₂ : TableBank DL DR true) :
    (wordFine E.fine [(E.bankN true M₁, false), (E.bankN true M₂, false)]).length = 2 + 2 := by
  rw [E.wordFine_pairR, List.length_ofFn]

/-- The fine word of one right bank letter has length two. -/
theorem length_singleR (M : TableBank DL DR true) :
    (wordFine E.fine [(E.bankN true M, false)]).length = 2 := by
  rw [E.wordFine_singleR, List.length_ofFn]

/-- **The placed product of two currents of `Bank_R` on the words of the table** (Section 14): the actual
product gadget read from the physical word of `[M₁, M₂]` to that of `[M₁₂]`. -/
def productGadgetR (M₁ M₂ : TableBank DL DR true) :
    MarkedRectangularOperator D.residuePalette
      (wordFine E.fine [(E.bankN true M₁, false), (E.bankN true M₂, false)]).get
      (wordFine E.fine [(E.bankN true (E.bankProductR M₁ M₂).output, false)]).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN true M₁, false), (E.bankN true M₂, false)]))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN true (E.bankProductR M₁ M₂).output, false)])) :=
  recastOperator (T.markedBankCurrentProduct DR.control (show DR.Label from M₁).selected
      (show DR.Label from M₂).selected (E.bankProductR M₁ M₂).output.selected)
    (E.length_pairR M₁ M₂) (E.length_singleR _)
    (comp_cast_of_ofFn _ _ (E.wordFine_pairR M₁ M₂) _) (comp_cast_of_ofFn _ _ (E.wordFine_singleR _) _)
    (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_pairR M₁ M₂) _) (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_singleR _) _)

/-- The comparison of the coordinates of a current of `Bank_R` with its chart. -/
abbrev bankBR (M : TableBank DL DR true) : Matrix (E.S (bankKey (period := period) (phasePeriod := phasePeriod) DL DR true M))
    (Fin T.split.blockCount) ℂ :=
  (E.bankJR M)ᴴ * (DR.labelPacketCut M).chart

omit [Nonempty (Fin q)] in
/-- The unnormalized right atom chart is the scaled label packet chart. -/
theorem unnormalized_chart_r (M : TableBank DL DR true) :
    T.unnormalizedPhysicalAtomChart (show DR.Label from M).selected.representative DR.root =
      T.codeAtomLength DR.root • (DR.labelPacketCut M).chart := by
  rw [DR.labelPacketCut_chart]
  unfold NativeUniformCodeModel.unnormalizedPhysicalAtomChart NativeUniformCodeModel.physicalCarriedAtomChart
  rw [Matrix.mul_smul]

/-- The scale of the product of two currents of `Bank_R` read in the letter coordinates. -/
def productScaleR (M₁ M₂ : TableBank DL DR true) : ℂ :=
  D.presentation.field.complexEmbedding ((E.bankProductR M₁ M₂).scale : D.presentation.field.K) *
    T.codeAtomLength DR.root * star (T.codeAtomLength DR.root) * star (T.codeAtomLength DR.root)

/-- **The compressed placed product** (Section 14): in the letter coordinates the placed product of two
currents of `Bank_R` is `κ B₁₂ R₁₂ (B₁ ⊗ B₂)ᴴ`. -/
theorem productReadR (M₁ M₂ : TableBank DL DR true) (a b n : ℕ)
    (ha : a < (E.letter (bankKey DL DR true M₁)).dim) (hb : b < (E.letter (bankKey DL DR true M₂)).dim)
    (hn : n < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim) :
    E.K.complexEmbedding (compress E.ι E.fine E.embed [(E.bankN true M₁, false), (E.bankN true M₂, false)]
        [(E.bankN true (E.bankProductR M₁ M₂).output, false)] (E.productGadgetR M₁ M₂).table [n] [a, b]) =
      E.productScaleR M₁ M₂ * (E.bankBR (E.bankProductR M₁ M₂).output * (E.bankProductR M₁ M₂).product *
        (E.bankBR M₁ ⊗ₖ E.bankBR M₂)ᴴ) ((E.eX (bankKey DL DR true (E.bankProductR M₁ M₂).output)).symm ⟨n, hn⟩)
        ((E.eX (bankKey DL DR true M₁)).symm ⟨a, ha⟩, (E.eX (bankKey DL DR true M₂)).symm ⟨b, hb⟩) := by
  let G := T.markedBankCurrentProduct DR.control (show DR.Label from M₁).selected
      (show DR.Label from M₂).selected (E.bankProductR M₁ M₂).output.selected
  have hTab : ∀ y x, D.presentation.field.complexEmbedding ((E.productGadgetR M₁ M₂).table y x) =
      (Matrix.of fun y x => D.presentation.field.complexEmbedding (G.table y x))
        (y ∘ Fin.cast (E.length_singleR _).symm) (x ∘ Fin.cast (E.length_pairR M₁ M₂).symm) := by
    intro y x
    unfold productGadgetR
    rw [recastOperator_table]
    rfl
  rw [compress_pairSingle E.ι E.ι_emb E.star_emb E.fine E.embed (E.bank_fine_length_r M₁) (E.bank_fine_length_r M₂)
    (E.bank_fine_length_r (E.bankProductR M₁ M₂).output) (E.bankJR M₁) (E.bankJR M₂) (E.bankJR (E.bankProductR M₁ M₂).output)
    (E.eX (bankKey DL DR true M₁)) (E.eX (bankKey DL DR true M₂))
    (E.eX (bankKey DL DR true (E.bankProductR M₁ M₂).output))
    (E.embed_read (bankKey DL DR true M₁)) (E.embed_read (bankKey DL DR true M₂))
    (E.embed_read (bankKey DL DR true (E.bankProductR M₁ M₂).output)) _
    (Matrix.of fun y x => D.presentation.field.complexEmbedding (G.table y x)) (E.length_singleR _) (E.length_pairR M₁ M₂) hTab
    a b n ha hb hn]
  have read := (E.bankProductR M₁ M₂).read.1
  have hF : (Matrix.of fun y x => D.presentation.field.complexEmbedding (G.table y x)) =
      D.presentation.field.complexEmbedding ((E.bankProductR M₁ M₂).scale : D.presentation.field.K) •
        (T.unnormalizedPhysicalAtomChart (E.bankProductR M₁ M₂).output.selected.representative DR.root *
          (E.bankProductR M₁ M₂).product *
          (orderedProductChart (T.unnormalizedPhysicalAtomChart (show DR.Label from M₁).selected.representative DR.root)
            (T.unnormalizedPhysicalAtomChart (show DR.Label from M₂).selected.representative DR.root))ᴴ) := by
    rw [← read]
    rfl
  rw [hF, pairSingle_chartSum, unnormalized_chart_r (DL := DL) M₁, unnormalized_chart_r (DL := DL) M₂,
    unnormalized_chart_r (DL := DL) (show TableBank DL DR true from (E.bankProductR M₁ M₂).output)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul, productScaleR]
  ring

/-- The product map of two currents of `Bank_R` in the table: the compression of the placed product. -/
def productMapR (M₁ M₂ : TableBank DL DR true) (y x : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [(E.bankN true M₁, false), (E.bankN true M₂, false)]
    [(E.bankN true (E.bankProductR M₁ M₂).output, false)] (E.productGadgetR M₁ M₂).table y x

/-- The passage of the strand `s` through a current of `Bank_R`: own for `s = false`, opposite for `s = true`. -/
def bankStrandR (s : Bool) (M : TableBank DL DR true) : Matrix (Fin T.split.blockCount × Fin q) (Fin q × Fin T.split.blockCount) ℂ :=
  if s then (bankPacketR (C := C) M).own.operator else (bankPacketR (C := C) M).opposite.operator

/-- The pass matrix of a right bank letter transports the bank strand. -/
theorem bank_transport_r (s : Bool) (M : TableBank DL DR true) :
    IsBlockTransport (E.passMatrix s (E.bankN true M, false)) (bankStrandR (DL := DL) (C := C) s M) (E.bankTR M) := by
  cases s
  · exact E.bank_opp_transport_r M
  · exact E.bankOwnTransportR M

/-- **The product intertwines the passages** (Section 14): `R₁₂` intertwines the successive passage of
`M₁ ⊗ M₂` with the passage of `M₁₂`, for the own and the opposite strand. -/
theorem product_intertwineR (s : Bool) (M₁ M₂ : TableBank DL DR true) :
    bankStrandR (DL := DL) (C := C) s (E.bankProductR M₁ M₂).output *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (E.bankProductR M₁ M₂).product) =
      ((E.bankProductR M₁ M₂).product ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        successiveCarrierPassage (bankStrandR (DL := DL) (C := C) s M₁) (bankStrandR (DL := DL) (C := C) s M₂) := by
  cases s
  · simp only [bankStrandR, Bool.false_eq_true, ite_false]
    rw [(bankPacketR (C := C) (E.bankProductR M₁ M₂).output).oppositeRead, (bankPacketR (C := C) M₁).oppositeRead,
      (bankPacketR (C := C) M₂).oppositeRead]
    exact (E.bankProductR M₁ M₂).opposite.1
  · simp only [bankStrandR, ite_true]
    rw [(bankPacketR (C := C) (E.bankProductR M₁ M₂).output).ownRead, (bankPacketR (C := C) M₁).ownRead,
      (bankPacketR (C := C) M₂).ownRead]
    exact (E.bankProductR M₁ M₂).own.1

/-- **The product of two currents of `Bank_R` is natural for both strands** (Section 14), read in the table. -/
theorem productMapR_natural (s : Bool) (M₁ M₂ : TableBank DL DR true) :
    IsNaturalMap E.dim q (E.pass s) [(E.bankN true M₁, false), (E.bankN true M₂, false)]
      [(E.bankN true (E.bankProductR M₁ M₂).output, false)] (E.productMapR M₁ M₂) := by
  apply E.isNaturalMap_of_passMatrix s
  refine isNaturalMap_of_transport (E.passMatrix s) _ _
    (isBlockTransport_single _ (E.bank_transport_r s (E.bankProductR M₁ M₂).output))
    (isBlockTransport_pair _ (E.bank_transport_r s M₁) (E.bank_transport_r s M₂))
    (E.productScaleR M₁ M₂ • (E.bankProductR M₁ M₂).product) (fun j i => ?_) _ (fun y x => ?_)
  · rw [Matrix.smul_mul, Matrix.mul_smul, passageBlock_mul_of_intertwine _ _ _ (E.product_intertwineR s M₁ M₂)]
  · obtain ⟨n, ⟨⟩⟩ := y
    obtain ⟨a, b, ⟨⟩⟩ := x
    have hn : n.val < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim :=
      (E.dim_index _) ▸ n.isLt
    have ha : a.val < (E.letter (bankKey DL DR true M₁)).dim := (E.dim_index _) ▸ a.isLt
    have hb : b.val < (E.letter (bankKey DL DR true M₂)).dim := (E.dim_index _) ▸ b.isLt
    change E.K.complexEmbedding (E.productMapR M₁ M₂ [n.val] [a.val, b.val]) = _
    unfold productMapR
    rw [E.productReadR M₁ M₂ a.val b.val n.val ha hb hn]
    rw [transport_pairSingle (E.bankN true M₁, false) (E.bankN true M₂, false)
      (E.bankN true (E.bankProductR M₁ M₂).output, false) (E.bankTR M₁) (E.bankTR M₂)
      (E.bankTR (E.bankProductR M₁ M₂).output) _ _ n a b]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, bankTR, Matrix.of_apply]
    rfl

/-- The placed vacuum of a current of `Bank_R` (for Lemma 14.20) with its field scale. -/
def vacNativeR (M : TableBank DL DR true) :
    Σ' G : MarkedRectangularOperator D.residuePalette Fin.elim0 (neutralChannelWord true) 0 0,
      { s : D.presentation.field.Kˣ // ∀ y x, D.presentation.field.complexEmbedding (G.table y x) =
        D.presentation.field.complexEmbedding (s : D.presentation.field.K) *
          T.unnormalizedPhysicalAtomChart (show DR.Label from M).selected.representative DR.root y DR.root } :=
  let h := T.exists_markedBankVacuum DR.control DR.typed DR.line (show DR.Label from M).selected
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

/-- **The placed vacuum of a current of `Bank_R` on the words of the table**: a placed map from the empty word
to the physical word of `[M]`. -/
def vacGadgetR (M : TableBank DL DR true) :
    MarkedRectangularOperator D.residuePalette (wordFine E.fine []).get (wordFine E.fine [(E.bankN true M, false)]).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current []))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current [(E.bankN true M, false)])) :=
  recastOperator (vacNativeR M).1 rfl (E.length_singleR M) (funext fun k => k.elim0)
    (comp_cast_of_ofFn _ _ (E.wordFine_singleR M) _) (funext fun k => k.elim0)
    (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_singleR M) _)

/-- The vacuum map of a current of `Bank_R`: the compression of its placed vacuum, a map from the empty word. -/
def vacMapR (M : TableBank DL DR true) (y x : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [] [(E.bankN true M, false)] (E.vacGadgetR M).table y x

/-- The scale of the vacuum of a current of `Bank_R` read in the letter coordinates. -/
def vacScaleR (M : TableBank DL DR true) : ℂ :=
  D.presentation.field.complexEmbedding (((vacNativeR M).2 : D.presentation.field.Kˣ) : D.presentation.field.K) *
    T.codeAtomLength DR.root

/-- The right vacuum map, as a sum over colourings. -/
theorem vacMapR_sum (M : TableBank DL DR true) (a : ℕ) :
    E.vacMapR M [a] [] = ∑ y : Fin 2 → Fin q ⊕ Fin q,
      star (E.embed (E.bankN true M) a (List.ofFn y)) * E.ι ((vacNativeR M).1.table y Fin.elim0) := by
  unfold vacMapR
  refine compress_nil_single_recast E.ι E.fine E.embed _ 2 (E.length_singleR M) _ _ (fun y x => ?_) a
  unfold vacGadgetR
  rw [recastOperator_table]
  congr 1
  funext k
  exact k.elim0

/-- **The compressed vacuum** (for Lemma 14.20): `κ_M B_M(a, root)`. -/
theorem vacMapR_read (M : TableBank DL DR true) (a : ℕ) (ha : a < (E.letter (bankKey DL DR true M)).dim) :
    E.K.complexEmbedding (E.vacMapR M [a] []) =
      vacScaleR M * E.bankBR M ((E.eX (bankKey DL DR true M)).symm ⟨a, ha⟩) DR.root := by
  rw [E.vacMapR_sum, map_sum]
  simp only [map_mul, E.star_emb, E.ι_emb, (vacNativeR M).2.2]
  have e := fun y => E.embed_read (bankKey DL DR true M) ⟨a, ha⟩ y
  simp only at e
  simp only [unnormalized_chart_r (DL := DL) M, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, vacScaleR, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by erw [e y]; ring

/-- **The flagged vacuum of a current of `Bank_R` is natural for the opposite strand** (Lemma 14.13). -/
theorem vacStateR_natural (M : TableBank DL DR true) :
    IsNaturalState E.dim q (E.pass false) [(E.bankN true M, true)] (bendState [] (E.vacMapR M)) := by
  have nat := isNaturalState_placed E.K.complexEmbedding_injective E.star_emb E.ι E.ι_emb
    (DR.labelPacketCut M).chart (E.bankJR M) (E.eX (bankKey DL DR true M)) (E.bank_iso_r M)
    (E.embed (E.bankN true M)) (E.embed_read (bankKey DL DR true M)) (x := (E.bankN true M, false))
    (E.dim_index (bankKey DL DR true M)) (E.pass false) (bankPacketR (C := C) M).opposite.operator
    (fun j i a b => E.bank_opp_r M j i a b) (fun y => (vacNativeR M).1.table y Fin.elim0) (vacScaleR M)
    (Pi.single DR.root 1) (fun y => ?_) (fun j i => ?_)
  · have sa : ∀ j i a b, star (E.pass false (E.bankN true M, false) j i a b) = E.pass false (E.bankN true M, false) j i b a :=
      fun j i a b => (E.magic false).selfAdjoint _ (E.bankKey_mem true M) j i a b
    refine IsNaturalState.congr_valid (fun l vl => ?_) (IsNaturalState.flag sa
      (fun j i a b => E.mate false (E.bankN true M, false) (E.bankKey_mem true M) j i a b) nat)
    obtain ⟨a, rfl⟩ : ∃ a, l = [a] := by
      rcases vl with _ | ⟨_, hrest⟩
      rcases hrest
      exact ⟨_, rfl⟩
    simp only [bendState, List.drop_zero, List.take_zero, List.reverse_singleton, List.length_nil]
    rw [E.vacMapR_sum]
    rfl
  · have hu := congrFun (congrFun (unnormalized_chart_r (DL := DL) M) y) DR.root
    rw [Matrix.smul_apply, smul_eq_mul] at hu
    rw [(vacNativeR M).2.2, hu, Matrix.mulVec_single_one, vacScaleR]
    simp only [Matrix.col_apply]
    ring
  · rw [(bankPacketR (C := C) M).oppositeRead]
    exact DR.opposite_vacuum_natural DL.control M E.srcR j i

/-- **The placed adjoint product of two currents of `Bank_R` on the words of the table** (Section 14): the
mirror adjoint of the placed product, from the physical word of `[M₁₂]` to that of `[M₁, M₂]`. -/
def productAdjGadgetR (M₁ M₂ : TableBank DL DR true) :
    MarkedRectangularOperator D.residuePalette
      (wordFine E.fine [(E.bankN true (E.bankProductR M₁ M₂).output, false)]).get
      (wordFine E.fine [(E.bankN true M₁, false), (E.bankN true M₂, false)]).get
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN true (E.bankProductR M₁ M₂).output, false)]))
      (currentAt D.residuePalette (wordCurrent D.residuePalette E.current
        [(E.bankN true M₁, false), (E.bankN true M₂, false)])) :=
  recastOperator ((T.markedBankCurrentProduct DR.control (show DR.Label from M₁).selected
      (show DR.Label from M₂).selected (E.bankProductR M₁ M₂).output.selected).adjoint DR.control.mirror)
    (E.length_singleR _) (E.length_pairR M₁ M₂)
    (comp_cast_of_ofFn _ _ (E.wordFine_singleR _) _) (comp_cast_of_ofFn _ _ (E.wordFine_pairR M₁ M₂) _)
    (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_singleR _) _) (currentAt_comp_cast_ofFn _ _ (E.wordCurrent_pairR M₁ M₂) _)

/-- The scale of the adjoint product of two currents of `Bank_R` read in the letter coordinates. -/
def productAdjScaleR (M₁ M₂ : TableBank DL DR true) : ℂ :=
  D.presentation.field.complexEmbedding (DR.control.conjugate ((E.bankProductR M₁ M₂).scale : D.presentation.field.K)) *
    T.codeAtomLength DR.root * T.codeAtomLength DR.root * star (T.codeAtomLength DR.root)

/-- **The compressed adjoint product** (Section 14): `κ' (B₁ ⊗ B₂) R₁₂ᴴ B₁₂ᴴ`. -/
theorem productAdjReadR (M₁ M₂ : TableBank DL DR true) (a b n : ℕ)
    (ha : a < (E.letter (bankKey DL DR true M₁)).dim) (hb : b < (E.letter (bankKey DL DR true M₂)).dim)
    (hn : n < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim) :
    E.K.complexEmbedding (compress E.ι E.fine E.embed [(E.bankN true (E.bankProductR M₁ M₂).output, false)]
        [(E.bankN true M₁, false), (E.bankN true M₂, false)] (E.productAdjGadgetR M₁ M₂).table [a, b] [n]) =
      E.productAdjScaleR M₁ M₂ * ((E.bankBR M₁ ⊗ₖ E.bankBR M₂) * (E.bankProductR M₁ M₂).productᴴ *
        (E.bankBR (E.bankProductR M₁ M₂).output)ᴴ)
        ((E.eX (bankKey DL DR true M₁)).symm ⟨a, ha⟩, (E.eX (bankKey DL DR true M₂)).symm ⟨b, hb⟩)
        ((E.eX (bankKey DL DR true (E.bankProductR M₁ M₂).output)).symm ⟨n, hn⟩) := by
  let G := (T.markedBankCurrentProduct DR.control (show DR.Label from M₁).selected
      (show DR.Label from M₂).selected (E.bankProductR M₁ M₂).output.selected).adjoint DR.control.mirror
  have hTab : ∀ x y, D.presentation.field.complexEmbedding ((E.productAdjGadgetR M₁ M₂).table x y) =
      (Matrix.of fun x y => D.presentation.field.complexEmbedding (G.table x y))
        (x ∘ Fin.cast (E.length_pairR M₁ M₂).symm) (y ∘ Fin.cast (E.length_singleR _).symm) := by
    intro x y
    unfold productAdjGadgetR
    rw [recastOperator_table]
    rfl
  rw [compress_singlePair E.ι E.ι_emb E.star_emb E.fine E.embed (E.bank_fine_length_r M₁) (E.bank_fine_length_r M₂)
    (E.bank_fine_length_r (E.bankProductR M₁ M₂).output) (E.bankJR M₁) (E.bankJR M₂) (E.bankJR (E.bankProductR M₁ M₂).output)
    (E.eX (bankKey DL DR true M₁)) (E.eX (bankKey DL DR true M₂))
    (E.eX (bankKey DL DR true (E.bankProductR M₁ M₂).output))
    (E.embed_read (bankKey DL DR true M₁)) (E.embed_read (bankKey DL DR true M₂))
    (E.embed_read (bankKey DL DR true (E.bankProductR M₁ M₂).output)) _
    (Matrix.of fun x y => D.presentation.field.complexEmbedding (G.table x y)) (E.length_singleR _) (E.length_pairR M₁ M₂)
    hTab a b n ha hb hn]
  have read := (E.bankProductR M₁ M₂).read.2
  have hF : (Matrix.of fun x y => D.presentation.field.complexEmbedding (G.table x y)) =
      D.presentation.field.complexEmbedding (DR.control.conjugate ((E.bankProductR M₁ M₂).scale : D.presentation.field.K)) •
        (orderedProductChart (T.unnormalizedPhysicalAtomChart (show DR.Label from M₁).selected.representative DR.root)
            (T.unnormalizedPhysicalAtomChart (show DR.Label from M₂).selected.representative DR.root) *
          (E.bankProductR M₁ M₂).productᴴ *
          (T.unnormalizedPhysicalAtomChart (E.bankProductR M₁ M₂).output.selected.representative DR.root)ᴴ) := by
    rw [← read]
    rfl
  rw [hF, singlePair_chartSum, unnormalized_chart_r (DL := DL) M₁, unnormalized_chart_r (DL := DL) M₂,
    unnormalized_chart_r (DL := DL) (show TableBank DL DR true from (E.bankProductR M₁ M₂).output)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.kronecker_smul, Matrix.smul_kronecker,
    Matrix.conjTranspose_smul, Matrix.smul_apply, smul_eq_mul, productAdjScaleR]
  ring

/-- The adjoint product map of two currents of `Bank_R` in the table. -/
def productAdjMapR (M₁ M₂ : TableBank DL DR true) (y x : List ℕ) : E.K.K :=
  compress E.ι E.fine E.embed [(E.bankN true (E.bankProductR M₁ M₂).output, false)]
    [(E.bankN true M₁, false), (E.bankN true M₂, false)] (E.productAdjGadgetR M₁ M₂).table y x

/-- **The adjoint product intertwines the passages** (Section 14). -/
theorem productAdj_intertwineR (s : Bool) (M₁ M₂ : TableBank DL DR true) :
    successiveCarrierPassage (bankStrandR (DL := DL) (C := C) s M₁) (bankStrandR (DL := DL) (C := C) s M₂) *
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (E.bankProductR M₁ M₂).productᴴ) =
      ((E.bankProductR M₁ M₂).productᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        bankStrandR (DL := DL) (C := C) s (E.bankProductR M₁ M₂).output := by
  cases s
  · simp only [bankStrandR, Bool.false_eq_true, ite_false]
    rw [(bankPacketR (C := C) (E.bankProductR M₁ M₂).output).oppositeRead, (bankPacketR (C := C) M₁).oppositeRead,
      (bankPacketR (C := C) M₂).oppositeRead]
    exact (E.bankProductR M₁ M₂).opposite.2
  · simp only [bankStrandR, ite_true]
    rw [(bankPacketR (C := C) (E.bankProductR M₁ M₂).output).ownRead, (bankPacketR (C := C) M₁).ownRead,
      (bankPacketR (C := C) M₂).ownRead]
    exact (E.bankProductR M₁ M₂).own.2

/-- **The adjoint product is natural for both strands** (Section 14), read in the table. -/
theorem productAdjMapR_natural (s : Bool) (M₁ M₂ : TableBank DL DR true) :
    IsNaturalMap E.dim q (E.pass s) [(E.bankN true (E.bankProductR M₁ M₂).output, false)]
      [(E.bankN true M₁, false), (E.bankN true M₂, false)] (E.productAdjMapR M₁ M₂) := by
  apply E.isNaturalMap_of_passMatrix s
  refine isNaturalMap_of_transport (E.passMatrix s) _ _
    (isBlockTransport_pair _ (E.bank_transport_r s M₁) (E.bank_transport_r s M₂))
    (isBlockTransport_single _ (E.bank_transport_r s (E.bankProductR M₁ M₂).output))
    (E.productAdjScaleR M₁ M₂ • (E.bankProductR M₁ M₂).productᴴ) (fun j i => ?_) _ (fun y x => ?_)
  · rw [Matrix.smul_mul, Matrix.mul_smul, passageBlock_mul_of_intertwine _ _ _ (E.productAdj_intertwineR s M₁ M₂)]
  · obtain ⟨a, b, ⟨⟩⟩ := y
    obtain ⟨n, ⟨⟩⟩ := x
    have hn : n.val < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim :=
      (E.dim_index _) ▸ n.isLt
    have ha : a.val < (E.letter (bankKey DL DR true M₁)).dim := (E.dim_index _) ▸ a.isLt
    have hb : b.val < (E.letter (bankKey DL DR true M₂)).dim := (E.dim_index _) ▸ b.isLt
    change E.K.complexEmbedding (E.productAdjMapR M₁ M₂ [a.val, b.val] [n.val]) = _
    unfold productAdjMapR
    rw [E.productAdjReadR M₁ M₂ a.val b.val n.val ha hb hn]
    rw [transport_singlePair (E.bankN true M₁, false) (E.bankN true M₂, false)
      (E.bankN true (E.bankProductR M₁ M₂).output, false) (E.bankTR M₁) (E.bankTR M₂)
      (E.bankTR (E.bankProductR M₁ M₂).output) _ _ n a b]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, bankTR, Matrix.of_apply]
    rfl

/-- The product state of two currents of `Bank_R`: the product map bent along its output, on
`[(M₁, false), (M₂, false), (M₁₂, true)]`. -/
def productStateR (M₁ M₂ : TableBank DL DR true) : List ℕ → E.K.K :=
  bendState [(E.bankN true M₁, false), (E.bankN true M₂, false)] (E.productMapR M₁ M₂)

/-- The adjoint product state: the adjoint product map bent along its output, on
`[(M₁₂, false), (M₂, true), (M₁, true)]`. -/
def productAdjStateR (M₁ M₂ : TableBank DL DR true) : List ℕ → E.K.K :=
  bendState [(E.bankN true (E.bankProductR M₁ M₂).output, false)] (E.productAdjMapR M₁ M₂)

/-- The flagged vacuum of a current of `Bank_R`, on `[(M, true)]`. -/
def vacStateR (M : TableBank DL DR true) : List ℕ → E.K.K := bendState [] (E.vacMapR M)

/-- The embedded right vacuum state at a coordinate is the conjugate of the scaled right bank entry
    at the root. -/
theorem vacStateR_read (M : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M))) :
    E.K.complexEmbedding (E.vacStateR M [a.val]) =
      star (vacScaleR M * E.bankBR M (E.coordEquiv (bankKey DL DR true M) a) DR.root) := by
  have ha : a.val < (E.letter (bankKey DL DR true M)).dim := (E.dim_index _) ▸ a.isLt
  rw [vacStateR, show [a.val] = ([] : List ℕ) ++ [a.val] from rfl, bendState_append [] _ [] [a.val] rfl,
    E.star_emb, List.reverse_singleton, E.vacMapR_read M a.val ha, E.coordEquiv_apply _ a ha]

/-- The right product state read through the embedding. -/
theorem productStateR_read (M₁ M₂ : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M₁)))
    (b : Fin (E.dim (E.bankN true M₂))) (n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output))) :
    E.K.complexEmbedding (E.productStateR M₁ M₂ [a.val, b.val, n.val]) =
      star (E.productScaleR M₁ M₂ * (E.bankBR (E.bankProductR M₁ M₂).output * (E.bankProductR M₁ M₂).product *
        (E.bankBR M₁ ⊗ₖ E.bankBR M₂)ᴴ) (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n)
        (E.coordEquiv (bankKey DL DR true M₁) a, E.coordEquiv (bankKey DL DR true M₂) b)) := by
  have ha : a.val < (E.letter (bankKey DL DR true M₁)).dim := (E.dim_index _) ▸ a.isLt
  have hb : b.val < (E.letter (bankKey DL DR true M₂)).dim := (E.dim_index _) ▸ b.isLt
  have hn : n.val < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim := (E.dim_index _) ▸ n.isLt
  rw [productStateR, show [a.val, b.val, n.val] = [a.val, b.val] ++ [n.val] from rfl,
    bendState_append _ _ [a.val, b.val] [n.val] rfl, E.star_emb, List.reverse_singleton]
  unfold productMapR
  rw [E.productReadR M₁ M₂ a.val b.val n.val ha hb hn, E.coordEquiv_apply _ a ha, E.coordEquiv_apply _ b hb,
    E.coordEquiv_apply _ n hn]

/-- The right product adjoint state read through the embedding. -/
theorem productAdjStateR_read (M₁ M₂ : TableBank DL DR true) (a : Fin (E.dim (E.bankN true M₁)))
    (b : Fin (E.dim (E.bankN true M₂))) (n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output))) :
    E.K.complexEmbedding (E.productAdjStateR M₁ M₂ [n.val, b.val, a.val]) =
      star (E.productAdjScaleR M₁ M₂ * ((E.bankBR M₁ ⊗ₖ E.bankBR M₂) * (E.bankProductR M₁ M₂).productᴴ *
        (E.bankBR (E.bankProductR M₁ M₂).output)ᴴ)
        (E.coordEquiv (bankKey DL DR true M₁) a, E.coordEquiv (bankKey DL DR true M₂) b)
        (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n)) := by
  have ha : a.val < (E.letter (bankKey DL DR true M₁)).dim := (E.dim_index _) ▸ a.isLt
  have hb : b.val < (E.letter (bankKey DL DR true M₂)).dim := (E.dim_index _) ▸ b.isLt
  have hn : n.val < (E.letter (bankKey DL DR true (E.bankProductR M₁ M₂).output)).dim := (E.dim_index _) ▸ n.isLt
  rw [productAdjStateR, show [n.val, b.val, a.val] = [n.val] ++ [b.val, a.val] from rfl,
    bendState_append _ _ [n.val] [b.val, a.val] rfl, E.star_emb]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold productAdjMapR
  rw [E.productAdjReadR M₁ M₂ a.val b.val n.val ha hb hn, E.coordEquiv_apply _ a ha, E.coordEquiv_apply _ b hb,
    E.coordEquiv_apply _ n hn]

/-- The right vacuum scale is nonzero. -/
theorem vacScaleR_ne_zero (M : TableBank DL DR true) : vacScaleR (DL := DL) M ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) (T.atomChartLength_live DR.root)

/-- The right product scale is nonzero. -/
theorem productScaleR_ne_zero (M₁ M₂ : TableBank DL DR true) : E.productScaleR M₁ M₂ ≠ 0 := by
  have h := T.atomChartLength_live DR.root
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr (Units.ne_zero _)) h) (star_ne_zero.mpr h))
    (star_ne_zero.mpr h)

/-- The right product adjoint scale is nonzero. -/
theorem productAdjScaleR_ne_zero (M₁ M₂ : TableBank DL DR true) : E.productAdjScaleR M₁ M₂ ≠ 0 := by
  have h := T.atomChartLength_live DR.root
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr ?_) h) h) (star_ne_zero.mpr h)
  exact (map_ne_zero _).mpr (Units.ne_zero _)

/-- The right vacuum state has a nonzero entry. -/
theorem vacStateR_exists_ne (M : TableBank DL DR true) :
    ∃ n : Fin (E.dim (E.bankN true M)), E.vacStateR M [n.val] ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_ne_zero_of_iso (E.bankBR M) (E.bank_iso_r M) DR.root
  refine ⟨(E.coordEquiv (bankKey DL DR true M)).symm s, fun h => ?_⟩
  have e := E.vacStateR_read M ((E.coordEquiv (bankKey DL DR true M)).symm s)
  rw [h, map_zero, Equiv.apply_symm_apply] at e
  exact (mul_ne_zero (vacScaleR_ne_zero M) hs) (star_eq_zero.mp e.symm)

/-- **`R₁₂(ω₁ ⊗ ω₂) = ω₁₂` in the table** (Section 14), read on the flagged vacua, up to a unit of the table
field. -/
theorem productVacuumR (M₁ M₂ : TableBank DL DR true) :
    ∃ σ : E.K.Kˣ, ∀ n, n < E.dim (E.bankN true (E.bankProductR M₁ M₂).output) →
      ∑ a : Fin (E.dim (E.bankN true M₁)), ∑ b : Fin (E.dim (E.bankN true M₂)),
          E.productStateR M₁ M₂ [a.val, b.val, n] * (E.vacStateR M₁ [a.val] * E.vacStateR M₂ [b.val]) =
        σ * E.vacStateR (E.bankProductR M₁ M₂).output [n] := by
  obtain ⟨n₀, hn₀⟩ := E.vacStateR_exists_ne (E.bankProductR M₁ M₂).output
  refine exists_unit_of_proportional E.K.complexEmbedding_injective
    (fun n => n < E.dim (E.bankN true (E.bankProductR M₁ M₂).output)) _ _
    (star (E.productScaleR M₁ M₂ * vacScaleR (DL := DL) M₁ * vacScaleR (DL := DL) M₂) /
      star (vacScaleR (DL := DL) (E.bankProductR M₁ M₂).output))
    (div_ne_zero (star_ne_zero.mpr (mul_ne_zero (mul_ne_zero (E.productScaleR_ne_zero M₁ M₂)
      (vacScaleR_ne_zero M₁)) (vacScaleR_ne_zero M₂))) (star_ne_zero.mpr (vacScaleR_ne_zero _)))
    (fun n hn => ?_) n₀.val n₀.isLt hn₀
  let nf : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)) := ⟨n, hn⟩
  change E.K.complexEmbedding (∑ a : Fin (E.dim (E.bankN true M₁)), ∑ b : Fin (E.dim (E.bankN true M₂)),
      E.productStateR M₁ M₂ [a.val, b.val, nf.val] * (E.vacStateR M₁ [a.val] * E.vacStateR M₂ [b.val])) =
    _ * E.K.complexEmbedding (E.vacStateR (E.bankProductR M₁ M₂).output [nf.val])
  simp only [map_sum, map_mul, E.productStateR_read, E.vacStateR_read]
  set X := E.bankBR (E.bankProductR M₁ M₂).output * (E.bankProductR M₁ M₂).product * (E.bankBR M₁ ⊗ₖ E.bankBR M₂)ᴴ
  have sum : ∑ a : Fin (E.dim (E.bankN true M₁)), ∑ b : Fin (E.dim (E.bankN true M₂)),
      X (E.coordEquiv _ nf) (E.coordEquiv (bankKey DL DR true M₁) a, E.coordEquiv (bankKey DL DR true M₂) b) *
        (E.bankBR M₁ (E.coordEquiv (bankKey DL DR true M₁) a) DR.root *
          E.bankBR M₂ (E.coordEquiv (bankKey DL DR true M₂) b) DR.root) =
      E.bankBR (E.bankProductR M₁ M₂).output (E.coordEquiv _ nf) DR.root := by
    rw [← chartProduct_vacuum (E.bankBR M₁) (E.bankBR M₂) (E.bankBR (E.bankProductR M₁ M₂).output) (E.bank_iso_r M₁)
      (E.bank_iso_r M₂) (E.bankProductR M₁ M₂).product DR.root DR.root DR.root (E.bankProductR M₁ M₂).vacuum]
    rw [← (E.coordEquiv (bankKey DL DR true M₁)).sum_comp]
    exact Finset.sum_congr rfl fun a _ => Equiv.sum_comp (E.coordEquiv (bankKey DL DR true M₂))
      (fun s₂ => X (E.coordEquiv _ nf) (E.coordEquiv (bankKey DL DR true M₁) a, s₂) *
        (E.bankBR M₁ (E.coordEquiv (bankKey DL DR true M₁) a) DR.root * E.bankBR M₂ s₂ DR.root))
  have hk := star_ne_zero.mpr (vacScaleR_ne_zero (DL := DL) (E.bankProductR M₁ M₂).output)
  calc _ = star (E.productScaleR M₁ M₂ * vacScaleR (DL := DL) M₁ * vacScaleR (DL := DL) M₂) *
        star (∑ a : Fin (E.dim (E.bankN true M₁)), ∑ b : Fin (E.dim (E.bankN true M₂)),
          X (E.coordEquiv _ nf) (E.coordEquiv (bankKey DL DR true M₁) a, E.coordEquiv (bankKey DL DR true M₂) b) *
            (E.bankBR M₁ (E.coordEquiv (bankKey DL DR true M₁) a) DR.root *
              E.bankBR M₂ (E.coordEquiv (bankKey DL DR true M₂) b) DR.root)) := by
        simp only [star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = _ := by
        rw [sum, star_mul' (vacScaleR (DL := DL) (E.bankProductR M₁ M₂).output)]
        field_simp

/-- **`R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` read in `ℂ`** (Section 14): on the flagged vacua the adjoint product state read at
`[n, b, a]` and contracted with the vacuum of `M₁₂` is `conj (κ' c₁₂) / conj (c₁ c₂)` times the vacua of `M₁` and `M₂`,
`κ'` the scale of the compressed adjoint product and `c` the scales of the vacua. -/
theorem productAdjointVacuumR_emb (M₁ M₂ : TableBank DL DR true) (a b : ℕ) (ha : a < E.dim (E.bankN true M₁))
    (hb : b < E.dim (E.bankN true M₂)) :
    E.K.complexEmbedding (∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
        E.productAdjStateR M₁ M₂ [n.val, b, a] * E.vacStateR (E.bankProductR M₁ M₂).output [n.val]) =
      (star (E.productAdjScaleR M₁ M₂ * vacScaleR (DL := DL) (E.bankProductR M₁ M₂).output) /
        star (vacScaleR (DL := DL) M₁ * vacScaleR (DL := DL) M₂)) *
        E.K.complexEmbedding (E.vacStateR M₁ [a] * E.vacStateR M₂ [b]) := by
  let af : Fin (E.dim (E.bankN true M₁)) := ⟨a, ha⟩
  let bf : Fin (E.dim (E.bankN true M₂)) := ⟨b, hb⟩
  change E.K.complexEmbedding (∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
      E.productAdjStateR M₁ M₂ [n.val, bf.val, af.val] * E.vacStateR (E.bankProductR M₁ M₂).output [n.val]) =
    _ * E.K.complexEmbedding (E.vacStateR M₁ [af.val] * E.vacStateR M₂ [bf.val])
  simp only [map_sum, map_mul, E.productAdjStateR_read, E.vacStateR_read]
  set Y := (E.bankBR M₁ ⊗ₖ E.bankBR M₂) * (E.bankProductR M₁ M₂).productᴴ *
    (E.bankBR (E.bankProductR M₁ M₂).output)ᴴ
  have sum : ∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
      Y (E.coordEquiv (bankKey DL DR true M₁) af, E.coordEquiv (bankKey DL DR true M₂) bf)
          (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n) *
        E.bankBR (E.bankProductR M₁ M₂).output
          (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n) DR.root =
      E.bankBR M₁ (E.coordEquiv (bankKey DL DR true M₁) af) DR.root *
        E.bankBR M₂ (E.coordEquiv (bankKey DL DR true M₂) bf) DR.root := by
    rw [← chartAdjoint_vacuum (E.bankBR M₁) (E.bankBR M₂) (E.bankBR (E.bankProductR M₁ M₂).output)
      (E.bank_iso_r _) (E.bankProductR M₁ M₂).product DR.root DR.root DR.root (E.bankProductR M₁ M₂).adjointVacuum]
    exact Equiv.sum_comp (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output))
      (fun s => Y (E.coordEquiv (bankKey DL DR true M₁) af, E.coordEquiv (bankKey DL DR true M₂) bf) s *
        E.bankBR (E.bankProductR M₁ M₂).output s DR.root)
  have hk := star_ne_zero.mpr (mul_ne_zero (vacScaleR_ne_zero (DL := DL) M₁) (vacScaleR_ne_zero (DL := DL) M₂))
  calc _ = star (E.productAdjScaleR M₁ M₂ * vacScaleR (DL := DL) (E.bankProductR M₁ M₂).output) *
        star (∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
          Y (E.coordEquiv (bankKey DL DR true M₁) af, E.coordEquiv (bankKey DL DR true M₂) bf)
              (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n) *
            E.bankBR (E.bankProductR M₁ M₂).output
              (E.coordEquiv (bankKey DL DR true (E.bankProductR M₁ M₂).output) n) DR.root) := by
        simp only [star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
    _ = _ := by
        rw [sum]
        field_simp
        simp only [star_mul']
        ring

/-- **`R₁₂^* ω₁₂ = ω₁ ⊗ ω₂` in the table** (Section 14), read on the flagged vacua, up to a unit of the table
field; the adjoint product state is read at `[n, b, a]` (its plane type `[(M₁₂, false), (M₂, true), (M₁, true)]`). -/
theorem productAdjointVacuumR (M₁ M₂ : TableBank DL DR true) :
    ∃ σ : E.K.Kˣ, ∀ a b, a < E.dim (E.bankN true M₁) → b < E.dim (E.bankN true M₂) →
      ∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
          E.productAdjStateR M₁ M₂ [n.val, b, a] * E.vacStateR (E.bankProductR M₁ M₂).output [n.val] =
        σ * E.vacStateR M₁ [a] * E.vacStateR M₂ [b] := by
  obtain ⟨a₀, ha₀⟩ := E.vacStateR_exists_ne M₁
  obtain ⟨b₀, hb₀⟩ := E.vacStateR_exists_ne M₂
  have key : ∀ p : ℕ × ℕ, (p.1 < E.dim (E.bankN true M₁) ∧ p.2 < E.dim (E.bankN true M₂)) →
      E.K.complexEmbedding (∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
        E.productAdjStateR M₁ M₂ [n.val, p.2, p.1] * E.vacStateR (E.bankProductR M₁ M₂).output [n.val]) =
      (star (E.productAdjScaleR M₁ M₂ * vacScaleR (DL := DL) (E.bankProductR M₁ M₂).output) /
        star (vacScaleR (DL := DL) M₁ * vacScaleR (DL := DL) M₂)) *
        E.K.complexEmbedding (E.vacStateR M₁ [p.1] * E.vacStateR M₂ [p.2]) :=
    fun p hp => E.productAdjointVacuumR_emb M₁ M₂ p.1 p.2 hp.1 hp.2
  obtain ⟨σ, hσ⟩ := exists_unit_of_proportional E.K.complexEmbedding_injective
    (fun p : ℕ × ℕ => p.1 < E.dim (E.bankN true M₁) ∧ p.2 < E.dim (E.bankN true M₂))
    (fun p => ∑ n : Fin (E.dim (E.bankN true (E.bankProductR M₁ M₂).output)),
      E.productAdjStateR M₁ M₂ [n.val, p.2, p.1] * E.vacStateR (E.bankProductR M₁ M₂).output [n.val])
    (fun p => E.vacStateR M₁ [p.1] * E.vacStateR M₂ [p.2])
    (star (E.productAdjScaleR M₁ M₂ * vacScaleR (DL := DL) (E.bankProductR M₁ M₂).output) /
      star (vacScaleR (DL := DL) M₁ * vacScaleR (DL := DL) M₂))
    (div_ne_zero (star_ne_zero.mpr (mul_ne_zero (E.productAdjScaleR_ne_zero M₁ M₂) (vacScaleR_ne_zero _)))
      (star_ne_zero.mpr (mul_ne_zero (vacScaleR_ne_zero M₁) (vacScaleR_ne_zero M₂))))
    key (a₀.val, b₀.val) ⟨a₀.isLt, b₀.isLt⟩ (mul_ne_zero ha₀ hb₀)
  exact ⟨σ, fun a b ha hb => by rw [hσ (a, b) ⟨ha, hb⟩, mul_assoc]⟩

/-- The right bank letters are old letters. -/
theorem bankLetters_oldR (M : TableBank DL DR true) : (E.bankN true M) ∈ E.oldLetters := E.bankKey_mem true M

/-- **The product state is natural for both strands** (Section 14). -/
theorem productStateR_natural (s : Bool) (M₁ M₂ : TableBank DL DR true) :
    IsNaturalState E.dim q (E.pass s)
      [(E.bankN true M₁, false), (E.bankN true M₂, false), (E.bankN true (E.bankProductR M₁ M₂).output, true)]
      (E.productStateR M₁ M₂) :=
  isNaturalState_bend (E.magic s) (E.mate s) [(E.bankN true M₁, false), (E.bankN true M₂, false)]
    [(E.bankN true (E.bankProductR M₁ M₂).output, false)]
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact E.bankLetters_oldR _)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl; exact E.bankLetters_oldR _)
    _ (E.productMapR_natural s M₁ M₂)

/-- **The product state is actual** (Theorem 14.1). -/
theorem productStateR_actual (M₁ M₂ : TableBank DL DR true) :
    E.ActualState
      [(E.bankN true M₁, false), (E.bankN true M₂, false), (E.bankN true (E.bankProductR M₁ M₂).output, true)]
      (E.productStateR M₁ M₂) :=
  E.actualState_bend DR.control.mirror DR.control.edge DR.control.left DR.control.right
    [(E.bankN true M₁, false), (E.bankN true M₂, false)] [(E.bankN true (E.bankProductR M₁ M₂).output, false)]
    (by intro a ha; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact E.bankLetters_oldR _)
    (E.productGadgetR M₁ M₂)

/-- **The adjoint product state is natural for both strands** (Section 14). -/
theorem productAdjStateR_natural (s : Bool) (M₁ M₂ : TableBank DL DR true) :
    IsNaturalState E.dim q (E.pass s)
      [(E.bankN true (E.bankProductR M₁ M₂).output, false), (E.bankN true M₂, true), (E.bankN true M₁, true)]
      (E.productAdjStateR M₁ M₂) :=
  isNaturalState_bend (E.magic s) (E.mate s) [(E.bankN true (E.bankProductR M₁ M₂).output, false)]
    [(E.bankN true M₁, false), (E.bankN true M₂, false)]
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl; exact E.bankLetters_oldR _)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> exact E.bankLetters_oldR _)
    _ (E.productAdjMapR_natural s M₁ M₂)

/-- **The adjoint product state is actual** (Theorem 14.1). -/
theorem productAdjStateR_actual (M₁ M₂ : TableBank DL DR true) :
    E.ActualState
      [(E.bankN true (E.bankProductR M₁ M₂).output, false), (E.bankN true M₂, true), (E.bankN true M₁, true)]
      (E.productAdjStateR M₁ M₂) :=
  E.actualState_bend DR.control.mirror DR.control.edge DR.control.left DR.control.right
    [(E.bankN true (E.bankProductR M₁ M₂).output, false)] [(E.bankN true M₁, false), (E.bankN true M₂, false)]
    (by intro a ha; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> exact E.bankLetters_oldR _)
    (E.productAdjGadgetR M₁ M₂)

/-- **The flagged vacuum is actual** (Lemma 14.13). -/
theorem vacStateR_actual (M : TableBank DL DR true) :
    E.ActualState [(E.bankN true M, true)] (E.vacStateR M) :=
  E.actualState_bend DR.control.mirror DR.control.edge DR.control.left DR.control.right
    [] [(E.bankN true M, false)]
    (by intro a ha; simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl; exact E.bankLetters_oldR _)
    (E.vacGadgetR M)

end EvenTableLetters

end SymPlGH.Record.Direct
