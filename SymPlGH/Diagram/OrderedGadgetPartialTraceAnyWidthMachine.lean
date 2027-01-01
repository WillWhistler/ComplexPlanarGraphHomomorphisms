module

public import SymPlGH.Diagram.OrderedGadgetTraceAllAnyWidthMachine
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# One-step partial trace at an input-selected operator width

The input carries the width that remains after one last-wire trace. Its
complete gadget word must have two more ports than the corresponding
output operator. The machine computes both adjacent selected positions
from the unary width, runs the uniform raw pair-glue program, and retains
the input unary width in the output operator word.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

/-- A positive-width operator, indexed by its width after one trace. -/
def TraceLastInput (R : Type) (d : ℕ) :=
  Σ width : ℕ,
    OrderedGadget R d ((width + 1) + (width + 1))

/-- The serialized gadget and unary remaining-width field. -/
def TraceLastInput.rawInput
    (input : TraceLastInput R d) : AnyWidthGadget R d × ℕ :=
  (⟨(input.1 + 1) + (input.1 + 1), input.2⟩, input.1)

/-- The decoder checks that the encoded gadget has exactly two more
ports than twice the encoded remaining width. -/
noncomputable def traceLastInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (TraceLastInput R d) := by
  classical
  let raw := prodBitEncoding
    (anyWidthGadgetBitEncoding signatureEncoding)
    unaryNatBitEncoding
  exact {
    encode := fun input => raw.encode input.rawInput
    decode := fun bits => do
      let (gadget, width) ← raw.decode bits
      if hwidth : gadget.1 = (width + 1) + (width + 1) then
        some ⟨width, gadget.2.castPortCount hwidth⟩
      else none
    decode_encode := by
      intro ⟨width, gadget⟩
      simp [TraceLastInput.rawInput, raw, castPortCount]
  }

/-- The bit encoding of a trace-last input encodes its gadget and width as a pair. -/
@[simp]
theorem traceLastInputBitEncoding_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : TraceLastInput R d) :
    (traceLastInputBitEncoding signatureEncoding).encode input =
      (prodBitEncoding
        (anyWidthGadgetBitEncoding signatureEncoding)
        unaryNatBitEncoding).encode input.rawInput := rfl

/-- The typed one-step trace, retaining the encoded width field. -/
def TraceLastInput.partialTraceLast
    (input : TraceLastInput R d) : AnyWidthOperator R d :=
  ⟨input.1, input.2.partialTraceLast⟩

/-- The resulting operator matrix is the diagonal sum on the deleted wire. -/
theorem TraceLastInput.operatorMatrix_partialTraceLast [CommSemiring R]
    (input : TraceLastInput R d)
    (row column : Fin input.1 → Domain d) :
    input.partialTraceLast.2.operatorMatrix row column =
      ∑ value : Domain d,
        input.2.operatorMatrix
          (Fin.snoc row value) (Fin.snoc column value) :=
  OrderedGadget.operatorMatrix_partialTraceLast
    input.2 row column

/-- The one-step trace preserves planarity of the input operator. -/
theorem TraceLastInput.partialTraceLast_planar
    (input : TraceLastInput R d)
    (hplanar : input.2.IsComponentwiseOuterPlane) :
    input.partialTraceLast.2.IsComponentwiseOuterPlane :=
  OrderedGadget.partialTraceLast_planar input.2 hplanar

abbrev OrderedGadgetPartialTraceAnyWidthMachine.wordsEncoding := listBitEncoding bitstringEncoding
open OrderedGadgetPartialTraceAnyWidthMachine

abbrev OrderedGadgetPartialTraceAnyWidthMachine.rawWordEncoding :=
  prodBitEncoding RawShapeCode.bitEncoding wordsEncoding

/-- The literal raw shape, opaque signature words, and unary target width
within an input's complete encoding. -/
def TraceLastInput.rawWords
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : TraceLastInput R d) :
    (RawShapeCode × List (List Bool)) × ℕ :=
  (AnyWidthGadget.rawWords signatureEncoding input.rawInput.1,
    input.1)

theorem OrderedGadgetPartialTraceAnyWidthMachine.rawWords_input_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : TraceLastInput R d) :
    (prodBitEncoding rawWordEncoding unaryNatBitEncoding).encode
        (input.rawWords signatureEncoding) =
      (traceLastInputBitEncoding signatureEncoding).encode input := by
  rfl

/-- Expose the existing input bytes as raw words and unary width. -/
noncomputable def rawTraceLastInputWordsProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (TraceLastInput R d)
      ((RawShapeCode × List (List Bool)) × ℕ)
      (traceLastInputBitEncoding signatureEncoding)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding) where
  run := TraceLastInput.rawWords signatureEncoding
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := TraceLastInput.rawWords signatureEncoding)
      (raw := (Program.identity
        (traceLastInputBitEncoding signatureEncoding)).outputSize)
    · intro _; rfl
    · intro input
      exact rawWords_input_encode signatureEncoding input
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := TraceLastInput.rawWords signatureEncoding)
      (raw := (Program.identity
        (traceLastInputBitEncoding signatureEncoding)).polytime)
    · intro _; rfl
    · intro input
      exact rawWords_input_encode signatureEncoding input

/-- Supply the two adjacent binary positions and retain the unary output
width while running the raw pair-glue machine. -/
noncomputable def rawTraceLastWordsProgram :
    Program ((RawShapeCode × List (List Bool)) × ℕ)
      ((RawShapeCode × List (List Bool)) × ℕ)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding) := by
  let words := projectFirst rawWordEncoding unaryNatBitEncoding
  let width := projectSecond rawWordEncoding unaryNatBitEncoding
  let first := unaryToBinary.comp width
  let second := successor.comp first
  let ports := first.fanout second
  let request := words.fanout ports
  let glued := rawWordPairClosureProgram.comp request
  exact glued.fanout width

private theorem rawTraceLastWordsProgram_run
    (word : RawShapeCode × List (List Bool)) (width : ℕ) :
    rawTraceLastWordsProgram.run (word, width) =
      ((word.1.gluePair width (width + 1), word.2), width) := by
  change
    (rawWordPairClosureProgram.run
      (word, (unaryToBinary.run width,
        successor.run (unaryToBinary.run width))), width) = _
  rw [unaryToBinary_run, successor_run]
  rfl

/-- Run the one-step raw closure on the checked input bytes. -/
noncomputable def rawTraceLastProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (TraceLastInput R d)
      ((RawShapeCode × List (List Bool)) × ℕ)
      (traceLastInputBitEncoding signatureEncoding)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding) :=
  rawTraceLastWordsProgram.comp
    (rawTraceLastInputWordsProgram signatureEncoding)

theorem rawTraceLastProgram_run_valid
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : TraceLastInput R d) :
    (rawTraceLastProgram signatureEncoding).run input =
      ((RawShapeCode.ofShapeCode input.2.partialTraceLast.shape,
        LabelledCode.encodedWords signatureEncoding
          input.2.partialTraceLast.toLabelledCode), input.1) := by
  change rawTraceLastWordsProgram.run
      (input.rawWords signatureEncoding) = _
  rw [rawTraceLastWordsProgram_run]
  rw [ofShapeCode_partialTraceLast,
    encodedWords_partialTraceLast]
  rfl

/-- One standard TM2 takes a positive-width operator and traces its last
wire. The unary width and all signature payloads are included in the
complete-output polynomial bound. -/
noncomputable def anyWidthPartialTraceLastProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (TraceLastInput R d) (AnyWidthOperator R d)
      (traceLastInputBitEncoding signatureEncoding)
      (anyWidthOperatorBitEncoding signatureEncoding) where
  run := TraceLastInput.partialTraceLast
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := TraceLastInput.partialTraceLast)
      (raw := (rawTraceLastProgram
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro input
      rw [rawTraceLastProgram_run_valid]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := TraceLastInput.partialTraceLast)
      (raw := (rawTraceLastProgram
        signatureEncoding).polytime)
    · intro _; rfl
    · intro input
      rw [rawTraceLastProgram_run_valid]
      rfl

/-- The raw-backed any-width partial trace program returns the partial trace of the input over its
    last port. -/
@[simp]
theorem anyWidthPartialTraceLastProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : TraceLastInput R d) :
    (anyWidthPartialTraceLastProgramRawBacked
      signatureEncoding).run input =
        input.partialTraceLast := rfl

/-- A checked positive-width operator with an erased planarity proof. -/
def PlanarTraceLastInput (R : Type) (d : ℕ) :=
  {input : TraceLastInput R d //
    input.2.IsComponentwiseOuterPlane}

/-- The planarity proof adds no bytes to the checked input word. -/
noncomputable def planarTraceLastInputBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarTraceLastInput R d) :=
  BitEncoding.restrict
    (traceLastInputBitEncoding signatureEncoding)
    (fun input => input.2.IsComponentwiseOuterPlane)

/-- The planar one-step trace produces a certified planar operator. -/
def PlanarTraceLastInput.partialTraceLast
    (input : PlanarTraceLastInput R d) :
    PlanarAnyWidthOperator R d :=
  ⟨input.val.partialTraceLast,
    input.val.partialTraceLast_planar input.property⟩

/-- The same standard TM2 and complete-output bound operate on planar
inputs, with both planarity proofs erased from the bitstrings. -/
noncomputable def planarAnyWidthPartialTraceLastProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarTraceLastInput R d)
      (PlanarAnyWidthOperator R d)
      (planarTraceLastInputBitEncoding signatureEncoding)
      (planarAnyWidthOperatorBitEncoding signatureEncoding) where
  run := PlanarTraceLastInput.partialTraceLast
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarTraceLastInput.partialTraceLast)
      (raw := (anyWidthPartialTraceLastProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarTraceLastInput.partialTraceLast)
      (raw := (anyWidthPartialTraceLastProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The raw-backed planar any-width partial trace program returns the partial trace of the input
    over its last port. -/
@[simp]
theorem planarAnyWidthPartialTraceLastProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : PlanarTraceLastInput R d) :
    (planarAnyWidthPartialTraceLastProgramRawBacked
      signatureEncoding).run input =
        input.partialTraceLast := rfl

/-- A standard encoded operator whose checked width is positive. -/
def PositiveAnyWidthOperator (R : Type) (d : ℕ) :=
  {operator : AnyWidthOperator R d // 0 < operator.1}

/-- The positivity proof is erased from the ordinary operator word. -/
noncomputable def positiveAnyWidthOperatorBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PositiveAnyWidthOperator R d) :=
  BitEncoding.restrict
    (anyWidthOperatorBitEncoding signatureEncoding)
    (fun operator => 0 < operator.1)

/-- Interpret a positive operator with its remaining width after one
trace. Its gadget bytes are unchanged by this type-level cast. -/
def PositiveAnyWidthOperator.toTraceLastInput
    (operator : PositiveAnyWidthOperator R d) :
    TraceLastInput R d :=
  ⟨operator.val.1 - 1,
    operator.val.2.castPortCount (by
      have hpositive := operator.property
      omega)⟩

/-- One-step partial trace directly on the usual checked operator type. -/
def PositiveAnyWidthOperator.partialTraceLast
    (operator : PositiveAnyWidthOperator R d) :
    AnyWidthOperator R d :=
  operator.toTraceLastInput.partialTraceLast

/-- The direct positive-width interface has the same matrix law. -/
theorem PositiveAnyWidthOperator.operatorMatrix_partialTraceLast
    [CommSemiring R]
    (operator : PositiveAnyWidthOperator R d)
    (row column : Fin (operator.val.1 - 1) → Domain d) :
    operator.partialTraceLast.2.operatorMatrix row column =
      ∑ value : Domain d,
        operator.toTraceLastInput.2.operatorMatrix
          (Fin.snoc row value) (Fin.snoc column value) :=
  operator.toTraceLastInput.operatorMatrix_partialTraceLast row column

end SymPlGH.Diagram.OrderedGadget
