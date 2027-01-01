module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers

/-!
# The original complex matrix in the source-one chart
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

/-- The published source-one packet uses the original matrix
in the original colour numbering. -/
theorem sourceOne_matrix :
    (C.source leftControl (nativeSourceOne C.large)).matrix = D.presentation.complexMatrix := by
  ext a b
  change D.presentation.field.complexEmbedding (D.presentation.block a b ^ 1) = _
  rw [pow_one]
  rfl

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
