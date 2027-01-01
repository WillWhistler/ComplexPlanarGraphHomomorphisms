module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedSeedLabelProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalPaddingProgram

/-!
# Chosen labels through source-paid right identity padding

The unary width is public input. Padding creates identity strands and
adds no palette-labelled vertices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- Exact chosen certificate for the standard physical right-padding
writer, with unchanged palette label stream. -/
theorem exists_chosenRightPadding
    {palette : Palette F d} {width : ℕ}
    (narrow : ChosenActualFixedWidthOperator palette width)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (padding : ℕ) :
    ∃ padded : ChosenActualFixedWidthOperator palette
        (width + padding),
      (actualDiagonalRightPaddingProgram palette
        signatureEncoding).run
          (narrow.actual.asAnyWidth, padding) =
        padded.actual.asAnyWidth ∧
      padded.labelWords = narrow.labelWords := by
  let identityCert := PaletteFlagGadget.identity palette padding
  let cert := narrow.certificate.horizontalJuxtapose identityCert
  have hstandard : cert.IsStandard :=
    PaletteFlagGadget.isStandard_horizontalJuxtapose
      narrow.certificate identityCert narrow.standard
      (PaletteFlagGadget.identity_isStandard palette padding)
  let output := (actualDiagonalRightPaddingProgram palette
    signatureEncoding).run (narrow.actual.asAnyWidth, padding)
  have hval : output.val =
      (⟨width + padding,
        narrow.actual.val.horizontalJuxtapose
          (OrderedGadget.identity F d padding)⟩ :
        AnyWidthOperator F d) :=
    actualDiagonalRightPaddingProgram_run_val palette
      signatureEncoding narrow.actual.asAnyWidth padding
  have hallowed : narrow.actual.val.horizontalJuxtapose
      (OrderedGadget.identity F d padding) ∈
      (paletteRectangularGadgetClass palette).allowed
        (width + padding) (width + padding) := by
    have h := output.property
    rw [hval] at h
    exact h
  let padded : ChosenActualFixedWidthOperator palette
      (width + padding) := {
    actual := ⟨_, hallowed⟩
    certificate := cert
    standard := hstandard }
  refine ⟨padded, ?_, ?_⟩
  · apply Subtype.ext
    exact hval
  · change LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        narrow.certificate.labelledCode
    rw [PaletteFlagGadget.horizontalJuxtapose_labelWords,
      paletteIdentity_labelWords_empty, List.append_nil]

end SymPlGH.Bridge
