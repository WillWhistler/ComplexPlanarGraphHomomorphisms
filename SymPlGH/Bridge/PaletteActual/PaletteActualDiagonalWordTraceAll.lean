module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualTraceAllProgram

/-!
# Complete source-paid closing of an actual diagonal word

The fixed-width capped word machine multiplies a supplied list of
complete actual diagonal codes. The source-paid full trace then closes
the resulting code. The exact result is the product of the supplied
scalars times the sum of the pointwise product table, including width
zero. Every intermediate code-size premise remains explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- A source-paid actual product followed by the source-paid full
trace, with exact zero-width and free-circle behaviour. -/
theorem actualPaletteDiagonalWordTraceAll_value
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width cap : ℕ)
    (initial : ActualPaletteFixedWidthOperator palette width)
    (initialScalar : F)
    (initialTable : (Fin width → Domain d) → F)
    (hinitial : initial.val.operatorMatrix =
      initialScalar • Matrix.diagonal initialTable)
    (letters : List (ActualDiagonalWordLetter palette width))
    (hprefix : ∀ consumed remaining,
      (letters.map (·.gadget)).map
          ActualPaletteFixedWidthOperator.asAnyWidth =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth consumed) ≤ cap) :
    ∃ product : ActualPaletteFixedWidthOperator palette width,
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
          ((cap, initial.asAnyWidth),
            (letters.map (·.gadget)).map
              ActualPaletteFixedWidthOperator.asAnyWidth) =
        (cap, product.asAnyWidth) ∧
      ((actualPaletteTraceAllProgram palette
        signatureEncoding).run product.asAnyWidth).val.evaluate
          Fin.elim0 =
        diagonalWordScalar initialScalar letters *
          ∑ assignment : Fin width → Domain d,
            diagonalWordTable initialTable letters assignment := by
  obtain ⟨product, hrun, hmatrix⟩ :=
    actualPaletteAnyWidthDiagonalWordCappedFoldProgram_matrix
      palette signatureEncoding width cap initial initialScalar
      initialTable hinitial letters hprefix
  refine ⟨product, hrun, ?_⟩
  exact actualPaletteTraceAllProgram_diagonal_value
    palette signatureEncoding product.asAnyWidth
      (diagonalWordTable initialTable letters)
      (diagonalWordScalar initialScalar letters) hmatrix

end SymPlGH.Bridge
