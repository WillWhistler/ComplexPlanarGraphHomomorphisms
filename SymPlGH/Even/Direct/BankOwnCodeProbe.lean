module

public import SymPlGH.Even.Direct.BankCodeFamily

/-!
# The own rectangles of the maximal codes with their vacuum rows

Section 14: the probe placement of `Q_R`
through `A_R` and of `Q_L` through `A_L` is the own rectangle of the code, whose vacuum row reads the
atoms, `C_(root,a) = P_a`. This is the form of `exists_codeProbes_right/_left` used by the readers of the
currents (`bankAtomReader`).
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

include BL C in
/-- **The own rectangle of `Q_R` through `A_R` with its vacuum row** (for Lemma 14.32). -/
theorem exists_ownCodeProbe_right
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ V : NativeProbePlacement D.residuePalette (rightCarryColour q q) D.presentation.field.complexEmbedding true
        (neutralChannelWord true) (QR.physicalCodeAtomProbeChart BR.root),
      V.passage = BR.originalOwnCodePassage ∧ ∀ a, passageBlock V.passage BR.root a = QR.split.codeAtom a := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  obtain ⟨_, rRoot, _, _, rRead, _⟩ := D.exists_originalBankRootCoefficients BL BR C fixed
  exact BR.exists_originalOwnCodeProbe rRoot rRead

include BR C in
/-- **The own rectangle of `Q_L` through `A_L` with its vacuum row** (for Lemma 14.32). -/
theorem exists_ownCodeProbe_left
    (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root = balancedCopyScale n) :
    ∃ V : NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective)
        D.presentation.field.complexEmbedding false (neutralChannelWord false) (QL.physicalCodeAtomProbeChart BL.root),
      V.passage = BL.originalOwnCodePassage ∧ ∀ a, passageBlock V.passage BL.root a = QL.split.codeAtom a := by
  have : Nonempty (Fin q) := ⟨⟨0, C.positive⟩⟩
  obtain ⟨lRoot, _, _, lRead, _, _⟩ := D.exists_originalBankRootCoefficients BL BR C fixed
  exact BL.exists_originalOwnCodeProbe lRoot lRead

end SymPlGH.TwoSorted.FramedProductData
