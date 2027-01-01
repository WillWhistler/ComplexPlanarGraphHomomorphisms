module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentGeneratorMachine
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Total step for a variable-width actual operator word

The state and entry each carry a complete actual fixed-palette code.
Their independently checked unary widths are compared by a standard TM2.
At equal widths the supplied entry is composed with the state. At unequal
widths an actual identity at the state's width is selected, making the
step total while preserving the state width. This totality is needed by
the generic framed-list host; well-typed words never take the fallback.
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

/-- Two actual operators with an erased equality of checked widths. -/
def ActualPaletteCompatiblePair (palette : Palette F d) :=
  {pair : ActualPaletteAnyWidthOperator palette ×
      ActualPaletteAnyWidthOperator palette //
    pair.1.val.1 = pair.2.val.1}

/-- The bit encoding of `ActualPaletteCompatiblePair palette`. -/
noncomputable def actualPaletteCompatiblePairBitEncoding
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    BitEncoding (ActualPaletteCompatiblePair palette) :=
  BitEncoding.restrict
    (prodBitEncoding
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding)) _

private theorem actualPaletteWidthProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (operator : ActualPaletteAnyWidthOperator palette) :
    ((anyWidthOperatorWidthProgram signatureEncoding).comp
      (Program.eraseSubtype
        (anyWidthOperatorBitEncoding signatureEncoding)
        (fun operator =>
          operator.2 ∈ (paletteRectangularGadgetClass palette).allowed
            operator.1 operator.1))).run operator =
      operator.val.1 := rfl

/-- Repackage the same two complete words as a single checked
shared-width vertical input. No bytes are changed. -/
def ActualPaletteCompatiblePair.toVerticalInput
    {palette : Palette F d}
    (pair : ActualPaletteCompatiblePair palette) :
    ActualPaletteAnyWidthVerticalInput palette := by
  rcases pair with ⟨⟨⟨⟨width, first⟩, hfirst⟩,
      ⟨⟨other, second⟩, hsecond⟩⟩, hwidth⟩
  cases hwidth
  exact ⟨⟨width, (first, second)⟩, ⟨hfirst, hsecond⟩⟩

private theorem compatiblePair_toVerticalInput_fixed
    (palette : Palette F d) (width : ℕ)
    (first second : OrderedGadget F d (width + width))
    (hfirst : first ∈
      (paletteRectangularGadgetClass palette).allowed width width)
    (hsecond : second ∈
      (paletteRectangularGadgetClass palette).allowed width width) :
    (ActualPaletteCompatiblePair.toVerticalInput
      (⟨(⟨⟨width, first⟩, hfirst⟩,
        ⟨⟨width, second⟩, hsecond⟩), rfl⟩ :
      ActualPaletteCompatiblePair palette)).val =
      (⟨width, (first, second)⟩ : AnyWidthVerticalInput F d) := rfl

theorem compatiblePair_toVerticalInput_encode
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (pair : ActualPaletteCompatiblePair palette) :
    (actualPaletteAnyWidthVerticalInputBitEncoding palette
      signatureEncoding).encode pair.toVerticalInput =
    (actualPaletteCompatiblePairBitEncoding palette
      signatureEncoding).encode pair := by
  rcases pair with ⟨⟨⟨⟨width, first⟩, hfirst⟩,
      ⟨⟨other, second⟩, hsecond⟩⟩, hwidth⟩
  cases hwidth
  rfl

/-- The retyping above is a zero-change standard TM2 encoding
transport, including both complete signature-label payloads. -/
noncomputable def actualPaletteCompatiblePairToVerticalInputProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (ActualPaletteCompatiblePair palette)
      (ActualPaletteAnyWidthVerticalInput palette)
      (actualPaletteCompatiblePairBitEncoding palette
        signatureEncoding)
      (actualPaletteAnyWidthVerticalInputBitEncoding palette
        signatureEncoding) where
  run := ActualPaletteCompatiblePair.toVerticalInput
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := ActualPaletteCompatiblePair.toVerticalInput)
      (raw := (Program.identity
        (actualPaletteCompatiblePairBitEncoding palette
          signatureEncoding)).outputSize)
    · intro _; rfl
    · intro pair
      exact (compatiblePair_toVerticalInput_encode palette
        signatureEncoding pair).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := ActualPaletteCompatiblePair.toVerticalInput)
      (raw := (Program.identity
        (actualPaletteCompatiblePairBitEncoding palette
          signatureEncoding)).polytime)
    · intro _; rfl
    · intro pair
      exact (compatiblePair_toVerticalInput_encode palette
        signatureEncoding pair).symm

/-- A total source-paid width guard. If the entry width differs from
the state's, it selects an actual identity at the state's width. -/
noncomputable def actualPaletteAnyWidthCompatiblePairProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        ActualPaletteAnyWidthOperator palette)
      (ActualPaletteCompatiblePair palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteCompatiblePairBitEncoding palette
        signatureEncoding) := by
  let O := anyWidthOperatorBitEncoding signatureEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Input := prodBitEncoding A A
  let current : Program _ _ Input A := projectFirst A A
  let entry : Program _ _ Input A := projectSecond A A
  let width : Program _ _ A unaryNatBitEncoding :=
    (anyWidthOperatorWidthProgram signatureEncoding).comp
      (Program.eraseSubtype O _)
  let currentWidth := width.comp current
  let entryWidth := width.comp entry
  let widthsEqual : Program _ _ Input boolBitEncoding :=
    equal.comp ((unaryToBinary.comp currentWidth).fanout
      (unaryToBinary.comp entryWidth))
  let identity : Program _ _ Input A :=
    (actualPaletteAnyWidthIdentityProgramRawBacked palette
      signatureEncoding).comp currentWidth
  let selected : Program _ _ Input A :=
    (selectByBool A).comp
      (widthsEqual.fanout (entry.fanout identity))
  let rawPair := current.fanout selected
  have hwidthRun (operator : ActualPaletteAnyWidthOperator palette) :
      width.run operator = operator.val.1 := rfl
  have hcompatible (input :
      ActualPaletteAnyWidthOperator palette ×
        ActualPaletteAnyWidthOperator palette) :
      (rawPair.run input).1.val.1 =
        (rawPair.run input).2.val.1 := by
    by_cases h : input.1.val.1 = input.2.val.1
    · simp [rawPair, selected, widthsEqual, currentWidth,
        entryWidth, current, entry, identity, hwidthRun, h]
    · simp [rawPair, selected, widthsEqual, currentWidth,
        entryWidth, current, entry, identity, hwidthRun, h]
  exact rawPair.certifyOutput
    (predicate := fun pair :
      ActualPaletteAnyWidthOperator palette ×
        ActualPaletteAnyWidthOperator palette =>
        pair.1.val.1 = pair.2.val.1) hcompatible

/-- A source-paid generator at the state width passes the width guard
unchanged. -/
theorem actualPaletteAnyWidthCompatiblePairProgram_run_val_sameWidth
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (current entry : ActualPaletteAnyWidthOperator palette)
    (hwidth : current.val.1 = entry.val.1) :
    ((actualPaletteAnyWidthCompatiblePairProgram palette
      signatureEncoding).run (current, entry)).val =
        (current, entry) := by
  have hbranch :
      ((anyWidthOperatorWidthProgram signatureEncoding).comp
        (Program.eraseSubtype
          (anyWidthOperatorBitEncoding signatureEncoding)
          (fun operator => operator.2 ∈
            (paletteRectangularGadgetClass palette).allowed
              operator.1 operator.1))).run current =
        ((anyWidthOperatorWidthProgram signatureEncoding).comp
          (Program.eraseSubtype
            (anyWidthOperatorBitEncoding signatureEncoding)
            (fun operator => operator.2 ∈
              (paletteRectangularGadgetClass palette).allowed
                operator.1 operator.1))).run entry := by
    rw [actualPaletteWidthProgram_run,
      actualPaletteWidthProgram_run]
    exact hwidth
  simp [actualPaletteAnyWidthCompatiblePairProgram]
  intro hnot
  exact False.elim (hnot hbranch)

/-- One total standard TM2 step on two complete actual codes. -/
noncomputable def actualPaletteAnyWidthWordStepProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (ActualPaletteAnyWidthOperator palette ×
        ActualPaletteAnyWidthOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  (actualPaletteAnyWidthVerticalComposeProgramRawBacked
      palette signatureEncoding).comp
    ((actualPaletteCompatiblePairToVerticalInputProgram
      palette signatureEncoding).comp
        (actualPaletteAnyWidthCompatiblePairProgram
          palette signatureEncoding))

/-- With matching supplied widths the total machine uses the source
entry and prints its literal physical vertical composite. -/
theorem actualPaletteAnyWidthWordStepProgram_run_sameWidth
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width : ℕ)
    (current entry : OrderedGadget F d (width + width))
    (hcurrent : current ∈
      (paletteRectangularGadgetClass palette).allowed width width)
    (hentry : entry ∈
      (paletteRectangularGadgetClass palette).allowed width width) :
    ((actualPaletteAnyWidthWordStepProgram palette
      signatureEncoding).run
        (⟨⟨width, current⟩, hcurrent⟩,
          ⟨⟨width, entry⟩, hentry⟩)).val =
      (⟨width, current.verticalCompose entry⟩ :
        AnyWidthOperator F d) := by
  let first : ActualPaletteAnyWidthOperator palette :=
    ⟨⟨width, current⟩, hcurrent⟩
  let second : ActualPaletteAnyWidthOperator palette :=
    ⟨⟨width, entry⟩, hentry⟩
  let canonical : ActualPaletteCompatiblePair palette :=
    ⟨(first, second), rfl⟩
  have hpair :
      (actualPaletteAnyWidthCompatiblePairProgram palette
        signatureEncoding).run (first, second) = canonical := by
    apply Subtype.ext
    exact actualPaletteAnyWidthCompatiblePairProgram_run_val_sameWidth
      palette signatureEncoding first second rfl
  change ((actualPaletteAnyWidthVerticalComposeProgramRawBacked
      palette signatureEncoding).run
        ((actualPaletteCompatiblePairToVerticalInputProgram
          palette signatureEncoding).run
            ((actualPaletteAnyWidthCompatiblePairProgram palette
              signatureEncoding).run (first, second)))).val = _
  rw [hpair]
  change (canonical.toVerticalInput.val.verticalCompose) = _
  rw [compatiblePair_toVerticalInput_fixed]
  rfl

end SymPlGH.Bridge
