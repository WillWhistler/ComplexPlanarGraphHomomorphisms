module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyLastProgram

/-!
# Fixed-width output of source-paid argument identification

The complete output code of the four public machine steps is retyped to
its checked remaining width. This form can be used as a diagonal letter
or as the input to another identification step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The complete actual code printed by the adjacent crossing,
composition, trace, and inverse-curl correction machines. -/
noncomputable def actualIdentifyLastCode
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (diagonal : ActualPaletteFixedWidthOperator palette (left + 2))
    (inverseCurl : ActualPaletteFixedWidthOperator palette (left + 1)) :
    ActualPaletteFixedWidthOperator palette (left + 1) := by
  let wide := actualAdjacentLastCode palette signatureEncoding left
    crossing hactual
  let composedInput : ActualPaletteAnyWidthVerticalInput palette :=
    ⟨⟨left + 2, (diagonal.val, wide.val)⟩,
      ⟨diagonal.property, wide.property⟩⟩
  let composed := (actualPaletteAnyWidthVerticalComposeProgramRawBacked
    palette signatureEncoding).run composedInput
  let traceInput : ActualPaletteTraceLastInput palette :=
    ⟨⟨left + 1, composed.val.2⟩, composed.property⟩
  let tracedFixed : ActualPaletteFixedWidthOperator palette (left + 1) :=
    ⟨composed.val.2.partialTraceLast,
      palette_partialTraceLast_mem palette composed.val.2
        composed.property⟩
  let correctionInput : ActualPaletteAnyWidthVerticalInput palette :=
    ⟨⟨left + 1, (tracedFixed.val, inverseCurl.val)⟩,
      ⟨tracedFixed.property, inverseCurl.property⟩⟩
  let corrected := (actualPaletteAnyWidthVerticalComposeProgramRawBacked
    palette signatureEncoding).run correctionInput
  have hallowed :
      tracedFixed.val.verticalCompose inverseCurl.val ∈
        (paletteRectangularGadgetClass palette).allowed
          (left + 1) (left + 1) := by
    have h := corrected.property
    rw [actualPaletteAnyWidthVerticalComposeProgramRawBacked_run_val] at h
    exact h
  exact ⟨tracedFixed.val.verticalCompose inverseCurl.val, hallowed⟩

/-- The fixed-width output has the exact source-paid identification
reading, including the projective correction scalar. -/
theorem actualIdentifyLastCode_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (table : (Fin (left + 2) → Domain d) → F)
    (diagonal : ActualPaletteFixedWidthOperator palette (left + 2))
    (hdiagonal : diagonal.val.operatorMatrix =
      Matrix.diagonal table)
    (inverseCurl : ActualPaletteFixedWidthOperator palette (left + 1))
    (scalar : F)
    (hinverseCurl : inverseCurl.val.operatorMatrix =
      scalar • Matrix.diagonal
        (fun assignment : Fin (left + 1) → Domain d =>
          (adjacentCurlTable left weight assignment)⁻¹)) :
    (actualIdentifyLastCode palette signatureEncoding left
      crossing hactual diagonal inverseCurl).val.operatorMatrix =
        scalar • Matrix.diagonal
          (diagonalIdentifyLastTable left table) := by
  classical
  let wide := actualAdjacentLastCode palette signatureEncoding left
    crossing hactual
  let composedInput : ActualPaletteAnyWidthVerticalInput palette :=
    ⟨⟨left + 2, (diagonal.val, wide.val)⟩,
      ⟨diagonal.property, wide.property⟩⟩
  let composed := (actualPaletteAnyWidthVerticalComposeProgramRawBacked
    palette signatureEncoding).run composedInput
  let traceInput : ActualPaletteTraceLastInput palette :=
    ⟨⟨left + 1, composed.val.2⟩, composed.property⟩
  let tracedFixed : ActualPaletteFixedWidthOperator palette (left + 1) :=
    ⟨composed.val.2.partialTraceLast,
      palette_partialTraceLast_mem palette composed.val.2
        composed.property⟩
  let correctionInput : ActualPaletteAnyWidthVerticalInput palette :=
    ⟨⟨left + 1, (tracedFixed.val, inverseCurl.val)⟩,
      ⟨tracedFixed.property, inverseCurl.property⟩⟩
  have hweighted := actualPaletteIdentifyLast_weighted_matrix
    palette signatureEncoding left weight crossing hactual hmatrix
    table diagonal hdiagonal
  change tracedFixed.val.operatorMatrix =
    Matrix.diagonal (fun assignment =>
      adjacentCurlTable left weight assignment *
        diagonalIdentifyLastTable left table assignment) at hweighted
  change (tracedFixed.val.verticalCompose inverseCurl.val).operatorMatrix = _
  rw [OrderedGadget.operatorMatrix_verticalCompose,
    hinverseCurl, hweighted]
  exact inverseCurl_mul_weightedIdentify
    left weight hweight table scalar

end SymPlGH.Bridge
