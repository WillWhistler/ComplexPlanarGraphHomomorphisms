module

public import SymPlGH.Even.Direct.CarrierWReader
public import SymPlGH.Evaluation.Odd.Record.DiagonalReaderCarried

/-!
# The carriers `W` and `Wᵛ` are lines

See Section 14.

The class reader of a right carrier `W` (`carrierClassReader`, `E_J`) and of its mate `Wᵛ`
(`carrierMateClassReader`) are diagonal, and the class passage `τ` (`carrierPass_classCode`) and its
opposite (`oppositeProbePassage_matched`) fix the matched diagonal. So their fibres are idempotents of
rank one and their carried fibres are the readers themselves (`carrierClassReader_lineFacts`,
`carrierMateClassReader_lineFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod) (tag : RightCarryLabel period phasePeriod)

variable (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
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


/-- **The class reader of `W` reads a line** (Lemmas 13.23 and 14.32): rank-one fibres `E_J`, carried
to themselves by the matched class passage. -/
theorem carrierClassReader_lineFacts
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (W : (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (carrierFine D DR))
    (pass : ∀ t, W.pass t = carrierPass D DL DR C tag t) :
    (∀ x, ((carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
        colR colL W pass).proj x).rank ≤ 1) ∧
    (∀ x, SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre (W.pass .classCode)
        (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x *
      SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre (W.pass .classCode)
        (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x =
      SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre (W.pass .classCode)
        (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x) ∧
    (∀ x, (SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre (W.pass .classCode)
        (carrierClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x).rank ≤ 1) :=
  SymPlGH.Evaluation.Odd.Record.ComplexRecordData.diagonal_lineFacts (Equiv.refl _) (Equiv.refl _)
    (W.pass .classCode) (fun x => by rw [pass]; exact (carrierPass_classCode D DL DR C tag).2.2 x) _
    (fun J x y => carrierClassReader_proj D DL DR C tag ex opposite fixes probes M edge left right conjK keep
      finite colR colL W pass J x y)

/-- **The class reader of `Wᵛ` reads a line** (Lemmas 13.23 and 14.32): the mate passage is the
opposite of `τ`, which fixes the matched diagonal. -/
theorem carrierMateClassReader_lineFacts
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (W : (carrierCodes D DL DR C ex opposite fixes probes M edge left right conjK keep finite).Carrier
      (carrierFine D DR))
    (pass : ∀ t, W.pass t = carrierPass D DL DR C tag t) :
    (∀ x, ((carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
        colR colL W pass).proj x).rank ≤ 1) ∧
    (∀ x, SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((CodeFamily.Carrier.mate W).pass .classCode)
        (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x *
      SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((CodeFamily.Carrier.mate W).pass .classCode)
        (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x =
      SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((CodeFamily.Carrier.mate W).pass .classCode)
        (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x) ∧
    (∀ x, (SymPlGH.Evaluation.Odd.Record.ComplexRecordData.carriedFibre
        ((CodeFamily.Carrier.mate W).pass .classCode)
        (carrierMateClassReader D DL DR C tag ex opposite fixes probes M edge left right conjK keep finite
          colR colL W pass).proj x).rank ≤ 1) := by
  obtain ⟨-, blocks, matched⟩ := carrierPass_classCode D DL DR C tag
  refine SymPlGH.Evaluation.Odd.Record.ComplexRecordData.diagonal_lineFacts (Equiv.refl _) (Equiv.refl _)
    ((CodeFamily.Carrier.mate W).pass .classCode) (fun x => ?_) _ (fun J x y => rfl)
  change oppositeProbePassage (W.pass .classCode) *ᵥ _ = _
  rw [pass]
  exact oppositeProbePassage_matched blocks matched x

end SymPlGH.Record.Direct
