module

public import SymPlGH.Even.Direct.EntranceCodes
public import SymPlGH.Even.Direct.EntranceTableLetters
public import SymPlGH.Problem.Source.SourceOneIdentityReference

/-!
# Every code passes every letter of the table, the pads included

Lemmas 14.21 and 14.24. The table letters are the carries, the
bank currents and the pads `N_t[a → b]` (`EntranceTableKey`). A pad of the shore `t` is the identity current of
`Bank_t` on a source path; its packet cut is the selected packet cut of the identity label of the bank, so the
passages of the three codes through the bank currents Section 13 give its passages.

* `exists_entranceTableCodeReads`: given the passages of the maximal codes through the carriers, every code
  passes every table letter on the chart of its packet.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle SymPlGH.Envelope
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)

/-- **Every code passes every table letter** (Lemmas 14.21 and 14.24): the passages of the maximal codes
through the carriers given, every code of the family passes every letter of the table, the pads
included, with a placed crossing on the chart of the packet of the letter. -/
theorem exists_entranceTableCodeReads
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (carriers : CarrierMaximalCodeReads D DL DR C) (k : EntranceTableKey D period phasePeriod DL DR)
    (c : EntranceCode) :
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
      (entranceTableSegment D DL DR C k).word (entranceTableSegment D DL DR C k).currents
      (entranceTableSegment D DL DR C k).packet.cut.chart (entranceCodeWord c) 0 (entranceCodeChart D DL DR C c)) := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  rcases k with k | (⟨side, a, b⟩ | ⟨x, u⟩ | ⟨y, u⟩)
  · exact exists_entranceCodeReads D DL DR C fixed carriers k c
  · cases side
    · obtain ⟨rr, ll, cc⟩ := D.exists_bankCodeReads_left DL DR C fixed
        (C.source DL.control (nativeSourceOne C.large)) DL.identityBankLabel
      have chart : (entranceTableSegment D DL DR C (.inr (.inl (false, a, b)))).packet.cut.chart =
          L.physicalCarriedAtomChart DL.identityBankLabel.selected.representative DL.root :=
        DL.labelPacketCut_chart DL.identityBankLabel
      cases c
      · obtain ⟨W⟩ := ll
        exact ⟨W.castChart chart.symm⟩
      · obtain ⟨W⟩ := rr
        exact ⟨W.castChart chart.symm⟩
      · obtain ⟨W⟩ := cc
        exact ⟨W.castChart chart.symm⟩
    · obtain ⟨ll, rr, cc⟩ := D.exists_bankCodeReads_right DL DR C fixed
        ((C.source DL.control (nativeSourceOne C.large)).mirrorSource DL.control) DR.identityBankLabel
      have chart : (entranceTableSegment D DL DR C (.inr (.inl (true, a, b)))).packet.cut.chart =
          T.physicalCarriedAtomChart DR.identityBankLabel.selected.representative DR.root := by
        change (DR.rightIdentitySourcePath DL.control (C.source DL.control) a b).1.cut.chart = _
        rw [DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a b,
          ← DR.labelPacketCut_identity]
        exact DR.labelPacketCut_chart DR.identityBankLabel
      cases c
      · obtain ⟨W⟩ := rr
        exact ⟨W.castChart chart.symm⟩
      · obtain ⟨W⟩ := ll
        exact ⟨W.castChart chart.symm⟩
      · obtain ⟨W⟩ := cc
        exact ⟨W.castChart chart.symm⟩
  · exact exists_entranceCodeReads D DL DR C fixed carriers (.inr (.inl x)) c
  · exact exists_entranceCodeReads D DL DR C fixed carriers (.inr (.inr y)) c

end SymPlGH.Record.Direct
