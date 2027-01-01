module

public import SymPlGH.Even.Direct.EntranceCodes
public import SymPlGH.Even.Direct.CarrierMaximalCodePassage

/-!
# The maximal codes through the right carriers

Corollary 13.8 and Lemma 14.24: the maximal codes `Q_R`
and `Q_L` pass every carrier `W_(R,−r)`. The passage of `Q_s` is the restriction of the cable of the
physical passage of `A_s` through the packet of the carrier (`packetAt.right` for `s = R`,
`packetAt.left` for `s = L`), by `NativePacketPassage.exists_maximalCodeRead`.

* `carrierMaximalCodeReads`: `CarrierMaximalCodeReads D DL DR C`, the input of
  `exists_entranceCodeReads`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open scoped Matrix

variable {q : ℕ} {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **The maximal codes pass every right carrier** (Corollary 13.8): for every label of the carriers,
`Q_R` passes the packet of the carrier by the restricted cable of its right passage and `Q_L` by the
restricted cable of its left passage. -/
theorem carrierMaximalCodeReads : CarrierMaximalCodeReads D DL DR C := by
  intro tag
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  have : Nonempty (SymPlGH.Envelope.FieldReaderClass (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) :=
    ⟨SymPlGH.Envelope.fieldReaderClass _ ⟨0, C.positive⟩⟩
  obtain ⟨right, -⟩ := (C.packetAt DL.control tag).val.right.exists_maximalCodeRead DR
  obtain ⟨left, -⟩ := (C.packetAt DL.control tag).val.left.exists_maximalCodeRead DL
  exact ⟨⟨right⟩, ⟨left⟩⟩

end SymPlGH.Record.Direct
