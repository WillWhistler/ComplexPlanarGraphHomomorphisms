module

public import SymPlGH.Even.Direct.EntranceLetterCarrier
public import SymPlGH.Even.Direct.CarrierWReader

/-!
# The carrier `W` of the even code family on its class passages

See Section 14.

The passages of the three codes through a right carrier `W` of a tag, read on the paid placements
`carrierPass` (`Q_R`, `Q_L` by the restricted cables of the physical passages, `D_R` by the class
passage `τ`), are code-letter reads (`carrierPass_letterReads`). With the anchors of the roots in the
exchanges and the probe placements of the codes through `A_R`, they are the passages of a carrier of
the code family of the entrance exchanges (`entranceCarrierW`, by `entranceLetterCarrier`), whose
passages are exactly `carrierPass` (`entranceCarrierW_pass`). This is the carrier read by the class
reader `carrierClassReader` and, through its mate, by `carrierMateClassReader`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)

/-- The code-letter read of a paid placement whose code chart is rewritten. -/
def CodeLetterRead.rechartCode {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {emb : P.field.K →+* ℂ} {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
    {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent}
    {J J' : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ} (h : J = J')
    (W : CodeLetterRead R emb u p chart codeWord codeCurrent J) : CodeLetterRead R emb u p chart codeWord codeCurrent J' :=
  h ▸ W

/-- Recharting a code letter read keeps its operator. -/
theorem CodeLetterRead.rechartCode_operator {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {emb : P.field.K →+* ℂ} {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
    {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent}
    {J J' : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ} (h : J = J')
    (W : CodeLetterRead R emb u p chart codeWord codeCurrent J) : (CodeLetterRead.rechartCode h W).operator = W.operator := by
  subst h
  rfl

/-- **The class passages of a carrier are code-letter reads** (Corollary 13.8): reads of the three codes
through the right carrier of `tag` whose operators are `carrierPass`. -/
theorem carrierPass_letterReads :
    ∃ W : ∀ c, CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (fun _ : Fin 1 => true)
        (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent))
        (C.packetAt DL.control tag).val.cut.chart (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c),
      ∀ c, (W c).operator = carrierPass D DL DR C tag c := by
  obtain ⟨⟨Gr, sr, readr, ⟨paidr⟩⟩, blocksr, -⟩ := carrierPass_right D DL DR C tag
  obtain ⟨⟨Gl, sl, readl, ⟨paidl⟩⟩, blocksl, -⟩ := carrierPass_left D DL DR C tag
  obtain ⟨⟨paidd⟩, blocksd, -⟩ := carrierPass_classCode D DL DR C tag
  have code : (C.originalNeutralCarryReader DL.control tag).chart = D.classCodeChart DR C :=
    D.originalNeutralCarryReader_chart_classCode DR C DL.control tag
  let Wd := CodeLetterRead.ofPaid _ _ paidd blocksd
  let W : ∀ c, CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (fun _ : Fin 1 => true)
      (fun _ : Fin 1 => -((2 * tag.power.val : ℕ) : D.residuePalette.PortCurrent))
      (C.packetAt DL.control tag).val.cut.chart (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c)
    | .right => CodeLetterRead.ofPaid _ _ paidr blocksr
    | .left => CodeLetterRead.ofPaid _ _ paidl blocksl
    | .classCode => CodeLetterRead.rechartCode code Wd
  refine ⟨W, fun c => ?_⟩
  cases c
  · rfl
  · rfl
  · exact CodeLetterRead.rechartCode_operator code Wd

variable (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)

/-- **The carrier `W` of a tag** (for Lemma 14.32): the class passages `carrierPass` are the
passages of a carrier of the code family of the entrance exchanges, given the anchors of the roots of
`Q_R`, `Q_L` in their exchanges and probe placements of the three codes through `A_R`. -/
def entranceCarrierW
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)) :
    (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier (carrierFine D DR) :=
  entranceLetterCarrier D DL DR C ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U
    (C.packetAt DL.control tag).val.cut (Classical.choose (carrierPass_letterReads D DL DR C tag))
    (fun k => (congrArg (fun f => passageBlock f k DR.root)
      (Classical.choose_spec (carrierPass_letterReads D DL DR C tag) .right)).trans
        ((carrierPass_right D DL DR C tag).2.2 k))
    (fun k => (congrArg (fun f => passageBlock f k DL.root)
      (Classical.choose_spec (carrierPass_letterReads D DL DR C tag) .left)).trans
        ((carrierPass_left D DL DR C tag).2.2 k))

/-- **The passages of the carrier `W` are the class passages** (Corollary 13.8). -/
theorem entranceCarrierW_pass
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    (c : EntranceCode) :
    (entranceCarrierW D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite anchorR anchorL U).pass c =
      carrierPass D DL DR C tag c :=
  Classical.choose_spec (carrierPass_letterReads D DL DR C tag) c

end SymPlGH.Record.Direct
