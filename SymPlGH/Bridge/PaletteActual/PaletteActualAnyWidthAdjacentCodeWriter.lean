module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentCanonicalWord
public import SymPlGH.Complexity.Structured.UnaryBoundedSubtraction
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Uniform encoded adjacent-index to actual-code writer

The retained source contains one unary cable width and one complete
actual local crossing code. Each binary index is capped by that physical
unary width, converted to a unary left-strand count, and used to derive
the right-strand count. The uniform placement TM2 then prints
one complete actual generator code. The retained-row host maps this
client over the supplied framed index word in polynomial time.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- A single source-paid adjacent-index entry becomes a complete actual
generator code. Malformed indices are clipped by the unary cable width. -/
noncomputable def actualAdjacentCodeWriterEntryProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × ActualPaletteAnyWidthOperator palette) × ℕ)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        natBitEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let R := prodBitEncoding N A
  let Input := prodBitEncoding R natBitEncoding
  let retained : Program _ _ Input R := projectFirst R natBitEncoding
  let index : Program _ _ Input natBitEncoding :=
    projectSecond R natBitEncoding
  let width : Program _ _ Input N :=
    (projectFirst N A).comp retained
  let crossing : Program _ _ Input A :=
    (projectSecond N A).comp retained
  let left : Program _ _ Input N :=
    boundedBinaryToUnary.comp (index.fanout width)
  let indexPlusTwo : Program _ _ Input natBitEncoding :=
    successor.comp (successor.comp index)
  let right : Program _ _ Input N :=
    boundedUnarySubtract.comp (indexPlusTwo.fanout width)
  exact (actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).comp
        ((left.fanout right).fanout crossing)

/-- The entry program uses exactly the clipped left and right unary
strand counts, with the supplied crossing code unchanged. -/
theorem actualAdjacentCodeWriterEntryProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width index : ℕ)
    (crossing : ActualPaletteAnyWidthOperator palette) :
    (actualAdjacentCodeWriterEntryProgram palette
      signatureEncoding).run ((width, crossing), index) =
      (actualPaletteAdjacentGeneratorProgramRawBacked palette
        signatureEncoding).run
          ((min index width, width - (index + 2)), crossing) := by
  simp [actualAdjacentCodeWriterEntryProgram]

/-- One standard TM2 maps the uniform entry writer over an entire
framed binary-index word, retaining the input-paid width and crossing
code. The complete output list contains all fixed-palette labels. -/
noncomputable def actualAdjacentCodeWriterProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      ((ℕ × ActualPaletteAnyWidthOperator palette) × List ℕ)
      (List (ActualPaletteAnyWidthOperator palette))
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        (listBitEncoding natBitEncoding))
      (listBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) :=
  retainedWordRow
    (actualAdjacentCodeWriterEntryProgram palette signatureEncoding)

/-- The adjacent code writer program writes the adjacent boundary code. -/
@[simp] theorem actualAdjacentCodeWriterProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ)
    (crossing : ActualPaletteAnyWidthOperator palette)
    (indices : List ℕ) :
    (actualAdjacentCodeWriterProgram palette
      signatureEncoding).run ((width, crossing), indices) =
        indices.map fun index =>
          (actualPaletteAdjacentGeneratorProgramRawBacked palette
            signatureEncoding).run
              ((min index width, width - (index + 2)), crossing) := by
  rw [actualAdjacentCodeWriterProgram, retainedWordRow_run]
  simp only [actualAdjacentCodeWriterEntryProgram_run]

end SymPlGH.Bridge
