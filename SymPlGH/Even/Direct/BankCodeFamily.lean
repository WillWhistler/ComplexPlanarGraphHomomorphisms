module

public import SymPlGH.Even.Direct.BankCodePassage
public import SymPlGH.Problem.Native.NativeOriginalThreeCodeBank
public import SymPlGH.Problem.Native.NativeOriginalBankRoots
public import SymPlGH.Problem.Original.OriginalRightNeutralCarryReader

/-!
# The three codes pass every current of both banks

Section 14: every code of the
family `Q_R`, `Q_L`, `D_R` has an actual passage through each physical strand: its own rectangle on
its own strand, the restriction of the mixed four-cycle on the opposite strand, and for the class
code `D_R` the class restriction of the four-cycle on `A_L` and its own passage on `A_R`. By
Section 14 each of these passes every saturated current of the bank of that strand.

The codes are read on the charts of the record frame (`exists_originalGroupedRegularBank`): the
normalized atoms of `Q_R` at the root of `Bank_R`, those of `Q_L` at the root of `Bank_L`, and the
neutral fine class chart of the right carriers.

* `classCodeChart`: the chart of the class code.
* `exists_codeProbes_left`, `exists_codeProbes_right`: the probe placements of the three codes
  through `A_L` and through `A_R`.
* `exists_bankCodeReads_left`, `exists_bankCodeReads_right`: the three code passages through
  every current of `Bank_L` and of `Bank_R` (`CodeLetterRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Envelope
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {QL : NativeUniformCodeModel D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {QR : NativeUniformCodeModel D.residuePalette true (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (BL : NativeBankShoreData QL) (BR : NativeBankShoreData QR)
  (C : D.RightEntranceCarriers BR.control period phasePeriod)

variable [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2))]

/-- The neutral fine class chart of the right carriers, on one right site: the chart of the class
code `D_R` in the record frame. -/
abbrev classCodeChart : Matrix (Fin 1 → Fin q ⊕ Fin q)
    (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2)) ℂ :=
  physicalPinChart (singleHostNumbering (rightCarryColour q q)) *
    NativeCarryChart.neutralChart (rightCarryChartForControl (half := 1) D BR.control C.positive C.hadamard C.fine
        C.fine)

/-- **The three codes pass `A_L`** (Section 13): probe placements through the left strand
of `Q_L` (its own rectangle), of `Q_R` (the opposite passage at the source `s`) and of `D_R` (the
class restriction of the mirrored four-cycle). -/
theorem exists_codeProbes_left
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (s : PlacedCheckerboardSource D.residuePalette false true
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) (rightCarryColour q q)
      D.presentation.field.complexEmbedding) :
    Nonempty (NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (neutralChannelWord false)
            (QL.physicalCodeAtomProbeChart BL.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (neutralChannelWord true) (QR.physicalCodeAtomProbeChart BR.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (fun _ : Fin 1 => true) (D.classCodeChart BR C)) := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ := D.exists_originalBankRootCoefficients BL BR C fixed
  obtain ⟨VL, -, -⟩ := BL.exists_originalOwnCodeProbe lRoot lRead
  obtain ⟨VR, -, -⟩ := BR.exists_originalOwnCodeProbe rRoot rRead
  obtain ⟨TR, -⟩ := BR.exists_originalOppositeCodeProbe BL.control s VR
  let T := rightCarryChartForControl (half := 1) D BR.control C.positive C.hadamard C.fine C.fine
  have finite : (ResidueBoundaryGadget.rays D.residuePalette
      (operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))).Finite := by
    rw [show operatorContour (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) = (fun _ : Fin 2 => true) from by
      funext i; fin_cases i <;> rfl]
    exact C.finiteR
  obtain ⟨X, -, -, -⟩ := T.exists_paidOppositeNeutralFineExchange BL.control s finite
  obtain ⟨VD, -⟩ := T.exists_originalRightFineProbeAt BR.control BL.control X dRoot dRead
  exact ⟨⟨VL⟩, ⟨TR⟩, ⟨VD⟩⟩

/-- **The three codes pass `A_R`** (Section 13): probe placements through the right
strand of `Q_R` (its own rectangle), of `Q_L` (the opposite passage at the mirrored source `s`) and
of `D_R` (its own one-site passage of the fundamental square). -/
theorem exists_codeProbes_right
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (s : PlacedCheckerboardSource D.residuePalette true false (rightCarryColour q q)
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding) :
    Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (neutralChannelWord true) (QR.physicalCodeAtomProbeChart BR.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (neutralChannelWord false) (QL.physicalCodeAtomProbeChart BL.root)) ∧
      Nonempty (NativeProbePlacement D.residuePalette (rightCarryColour q q)
        D.presentation.field.complexEmbedding true (fun _ : Fin 1 => true) (D.classCodeChart BR C)) := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  obtain ⟨lRoot, rRoot, dRoot, lRead, rRead, dRead⟩ := D.exists_originalBankRootCoefficients BL BR C fixed
  obtain ⟨VL, -, -⟩ := BL.exists_originalOwnCodeProbe lRoot lRead
  obtain ⟨VR, -, -⟩ := BR.exists_originalOwnCodeProbe rRoot rRead
  obtain ⟨TL, -⟩ := BL.exists_originalOppositeCodeProbe BR.control s VL
  let T := rightCarryChartForControl (half := 1) D BR.control C.positive C.hadamard C.fine C.fine
  obtain ⟨X, -, -⟩ := D.exists_originalBankRightFineOwnPassage BL BR C
  obtain ⟨VD, -⟩ := T.exists_originalRightFineProbe BR.control X dRoot dRead
  exact ⟨⟨VR⟩, ⟨TL⟩, ⟨VD⟩⟩

/-- **The three codes pass every current of `Bank_L`** (Section 13). -/
theorem exists_bankCodeReads_left
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (s : PlacedCheckerboardSource D.residuePalette false true
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) (rightCarryColour q q)
      D.presentation.field.complexEmbedding) (x : BL.Label) :
    let chart := QL.physicalCarriedAtomChart x.selected.representative BL.root
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord false) 0 chart
        (neutralChannelWord false) 0 (QL.physicalCodeAtomProbeChart BL.root)) ∧
      Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord false) 0 chart
        (neutralChannelWord true) 0 (QR.physicalCodeAtomProbeChart BR.root)) ∧
      Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord false) 0 chart
        (fun _ : Fin 1 => true) 0 (D.classCodeChart BR C)) := by
  intro chart
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  have : Nonempty (Fin QL.split.blockCount) := ⟨BL.root⟩
  have : Nonempty (Fin QR.split.blockCount) := ⟨BR.root⟩
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2)) :=
    ⟨fieldReaderClass _ ⟨0, C.positive⟩⟩
  obtain ⟨⟨VL⟩, ⟨VR⟩, ⟨VD⟩⟩ := D.exists_codeProbes_left BL BR C fixed s
  obtain ⟨_, AL⟩ := BL.exists_restrictedCodeProbe x VL
  obtain ⟨_, AR⟩ := BL.exists_restrictedCodeProbe x VR
  obtain ⟨_, AD⟩ := BL.exists_restrictedCodeProbe x VD
  exact ⟨⟨CodeLetterRead.ofRestricted AL⟩, ⟨CodeLetterRead.ofRestricted AR⟩, ⟨CodeLetterRead.ofRestricted AD⟩⟩

/-- **The three codes pass every current of `Bank_R`** (Section 13). -/
theorem exists_bankCodeReads_right
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n)
    (s : PlacedCheckerboardSource D.residuePalette true false (rightCarryColour q q)
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding) (y : BR.Label) :
    let chart := QR.physicalCarriedAtomChart y.selected.representative BR.root
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord true) 0 chart
        (neutralChannelWord false) 0 (QL.physicalCodeAtomProbeChart BL.root)) ∧
      Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord true) 0 chart
        (neutralChannelWord true) 0 (QR.physicalCodeAtomProbeChart BR.root)) ∧
      Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding (neutralChannelWord true) 0 chart
        (fun _ : Fin 1 => true) 0 (D.classCodeChart BR C)) := by
  intro chart
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  have : Nonempty (Fin QL.split.blockCount) := ⟨BL.root⟩
  have : Nonempty (Fin QR.split.blockCount) := ⟨BR.root⟩
  have : Nonempty (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2)) :=
    ⟨fieldReaderClass _ ⟨0, C.positive⟩⟩
  obtain ⟨⟨VR⟩, ⟨VL⟩, ⟨VD⟩⟩ := D.exists_codeProbes_right BL BR C fixed s
  obtain ⟨_, AL⟩ := BR.exists_restrictedCodeProbe y VL
  obtain ⟨_, AR⟩ := BR.exists_restrictedCodeProbe y VR
  obtain ⟨_, AD⟩ := BR.exists_restrictedCodeProbe y VD
  exact ⟨⟨CodeLetterRead.ofRestricted AL⟩, ⟨CodeLetterRead.ofRestricted AR⟩, ⟨CodeLetterRead.ofRestricted AD⟩⟩

end SymPlGH.TwoSorted.FramedProductData

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Envelope
open scoped Classical Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {QR : NativeUniformCodeModel D.residuePalette true (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (BR : NativeBankShoreData QR) (C : D.RightEntranceCarriers BR.control period phasePeriod)

/-- The neutral chart of a right carry chart is the neutral phased class chart of its fine classes, whatever the
half power and the coarse classes. -/
theorem neutralChart_rightCarryChartForControl (h : ℕ)
    (coarse : FieldReaderClassChart BR.control.conjugate
      (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate (2 * h)) q)
    {_ : Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2))}
    {_ : Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate (2 * h)))} :
    (rightCarryChartForControl (half := h) D BR.control C.positive C.hadamard C.fine coarse).neutralChart =
      phasedClassChart (fieldReaderClass (rightPowerConjugateRows (P := D.presentation) BR.control.conjugate 2))
        C.fine.width (fun _ => 1) := rfl

/-- **The neutral class reader of a carry reads on the chart of the class code.** -/
theorem originalNeutralCarryReader_chart_classCode
    (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding)
    (tag : RightCarryLabel period phasePeriod) :
    (C.originalNeutralCarryReader leftControl tag).chart = D.classCodeChart BR C := by
  rw [C.originalNeutralCarryReader_chart leftControl tag]
  exact congrArg (_ * ·) ((D.neutralChart_rightCarryChartForControl BR C _ _).trans
    (D.neutralChart_rightCarryChartForControl BR C 1 C.fine).symm)

end SymPlGH.TwoSorted.FramedProductData
