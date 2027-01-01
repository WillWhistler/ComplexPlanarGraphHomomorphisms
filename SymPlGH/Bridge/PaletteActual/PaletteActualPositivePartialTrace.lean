module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPartialTraceLastProgram
public import SymPlGH.Diagram.OrderedGadgetPositivePartialTraceMachine

/-!
# Uniform positive-width trace for actual palette operators

The ordinary positive-width trace machine already changes its encoded
width by one. This module keeps the fixed-palette certificate through
that machine. The complete input operator, including its label words,
is the source-paid payload; positivity and actualness are erased.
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

/-- An actual square palette code at a positive checked width. -/
def ActualPalettePositiveOperator (palette : Palette F d) :=
  {operator : PositiveAnyWidthOperator F d //
    operator.val.2 ∈
      (paletteRectangularGadgetClass palette).allowed
        operator.val.1 operator.val.1}

/-- The bit encoding of `ActualPalettePositiveOperator palette`. -/
noncomputable def actualPalettePositiveOperatorBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPalettePositiveOperator palette) :=
  BitEncoding.restrict
    (positiveAnyWidthOperatorBitEncoding signatureEncoding) _

/-- Change only the nesting of two erased predicates on the same
complete actual operator code. -/
def actualPalettePositiveRepack
    {palette : Palette F d}
    (input : {operator : ActualPaletteAnyWidthOperator palette //
      0 < operator.val.1}) :
    ActualPalettePositiveOperator palette :=
  ⟨⟨input.val.val, input.property⟩, input.val.property⟩

/-- The repacking above has literally identical encoded bytes. -/
noncomputable def actualPalettePositiveRepackProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      {operator : ActualPaletteAnyWidthOperator palette //
        0 < operator.val.1}
      (ActualPalettePositiveOperator palette)
      (BitEncoding.restrict
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding) _)
      (actualPalettePositiveOperatorBitEncoding palette
        signatureEncoding) := by
  let source := BitEncoding.restrict
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    (fun operator : ActualPaletteAnyWidthOperator palette =>
      0 < operator.val.1)
  have hencode (input : {operator : ActualPaletteAnyWidthOperator palette //
      0 < operator.val.1}) :
      (actualPalettePositiveOperatorBitEncoding palette
        signatureEncoding).encode (actualPalettePositiveRepack input) =
        source.encode input := rfl
  exact {
    run := actualPalettePositiveRepack
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := id)
        (function := actualPalettePositiveRepack)
        (raw := (Program.identity source).outputSize)
      · intro _; rfl
      · intro input; exact (hencode input).symm
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := id)
        (function := actualPalettePositiveRepack)
        (raw := (Program.identity source).polytime)
      · intro _; rfl
      · intro input; exact (hencode input).symm }

/-- Positivity, width, and palette membership suffice to preserve
actualness under a last-wire trace. -/
theorem actualPalettePositive_trace_mem
    (palette : Palette F d)
    (input : ActualPalettePositiveOperator palette) :
    input.val.partialTraceLast.2 ∈
      (paletteRectangularGadgetClass palette).allowed
        input.val.partialTraceLast.1
        input.val.partialTraceLast.1 := by
  rcases input with ⟨⟨⟨width, gadget⟩, hpositive⟩, hallowed⟩
  change 0 < width at hpositive
  cases width with
  | zero => omega
  | succ n =>
      change (gadget.castPortCount (by omega)).partialTraceLast ∈
        (paletteRectangularGadgetClass palette).allowed n n
      have hcast : gadget.castPortCount (by omega) = gadget := by
        rfl
      rw [hcast]
      exact palette_partialTraceLast_mem palette gadget hallowed

/-- The standard TM2 prints the traced complete actual code,
with its checked width reduced by one. -/
noncomputable def actualPalettePositivePartialTraceProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPalettePositiveOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (actualPalettePositiveOperatorBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  ((positiveAnyWidthPartialTraceLastProgramRawBacked
    signatureEncoding).restrictInput).certifyOutput
      (actualPalettePositive_trace_mem palette)

/-- The positive partial trace program returns the partial trace of the operator over its last
    port. -/
@[simp] theorem actualPalettePositivePartialTraceProgram_run_val
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (input : ActualPalettePositiveOperator palette) :
    ((actualPalettePositivePartialTraceProgram palette
      signatureEncoding).run input).val =
        input.val.partialTraceLast := rfl

end SymPlGH.Bridge
