module

public import SymPlGH.Problem.Original.OriginalRightNeutralCarryReader
public import SymPlGH.Even.Direct.CodeLetterPassage

/-!
# The class code through the right carriers

Lemma 14.24: the passage of the class code
`D_R` through a carrier `W` is the class restriction `τ^(a)` of the physical passage of `A_R`
through `W`; it is a passage natural for the COPY of `D_R`. In the library the class code is the
neutral fine class reader of the carriers (`originalNeutralCarryReader`, the same cut for every
label), and the restriction is `exists_originalRightNeutralCarryPassage`.

* `RightEntranceCarriers.exists_classCodeRead`: the class code passes every right carrier as a
  code passage (`CodeLetterRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

/-- **The class code passes every right carrier** (Section 13): the class restriction
of the physical passage of `A_R` through the carrier is a code passage of the neutral fine class
code, read on the cut of the carrier and the cut of the class code. -/
theorem exists_classCodeRead (tag : RightCarryLabel period phasePeriod) :
    Nonempty (CodeLetterRead D.residuePalette D.presentation.field.complexEmbedding
      (fun _ : Fin 1 => true) (fun _ : Fin 1 => -((2*tag.power.val : ℕ) : D.residuePalette.PortCurrent))
      (C.packetAt leftControl tag).val.cut.chart (fun _ : Fin 1 => true) 0
      (C.originalNeutralCarryReader leftControl tag).chart) := by
  obtain ⟨-, blocks, -, paid, -⟩ := C.exists_originalRightNeutralCarryPassage leftControl tag
  exact ⟨CodeLetterRead.ofPaid _ _ paid blocks⟩

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
