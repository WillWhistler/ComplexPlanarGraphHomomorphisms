module

public import SymPlGH.Diagram.OrderedGadgetTraceAllRawBridge
public import SymPlGH.Diagram.OrderedGadgetAnyWidthVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetPlanarAnyWidthOperatorMachine
public import SymPlGH.Complexity.Structured.Constant

/-!
# One complete-trace machine for every encoded operator width

The operator word carries a checked unary width. The uniform raw fold
uses that width as its physical loop bound, closes the middle pairs at
offset zero, and copies every opaque vertex-signature word unchanged.
The output is a closed typed gadget with its complete raw-backed word.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

abbrev OrderedGadgetTraceAllAnyWidthMachine.wordsEncoding := listBitEncoding bitstringEncoding
open OrderedGadgetTraceAllAnyWidthMachine

abbrev OrderedGadgetTraceAllAnyWidthMachine.rawWordEncoding :=
  prodBitEncoding RawShapeCode.bitEncoding wordsEncoding

noncomputable abbrev OrderedGadgetTraceAllAnyWidthMachine.gadgetEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  anyWidthGadgetBitEncoding signatureEncoding

/-- Expose the existing gadget word and checked unary width without
changing any input byte. -/
noncomputable def operatorRawInputProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d) (AnyWidthGadget R d × ℕ)
      (anyWidthOperatorBitEncoding signatureEncoding)
      (prodBitEncoding (gadgetEncoding signatureEncoding)
        unaryNatBitEncoding) where
  run := rawOperator
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawOperator)
      (function := rawOperator)
      (raw := (Program.identity
        (prodBitEncoding (gadgetEncoding signatureEncoding)
          unaryNatBitEncoding)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawOperator)
      (function := rawOperator)
      (raw := (Program.identity
        (prodBitEncoding (gadgetEncoding signatureEncoding)
          unaryNatBitEncoding)).polytime)
    · intro _; rfl
    · intro _; rfl

/-- Run the raw fold at offset zero and retain the opaque signature words. -/
noncomputable def rawTraceFoldProgram :
    Program ((RawShapeCode × List (List Bool)) × ℕ)
      (RawShapeCode × List (List Bool))
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding)
      rawWordEncoding := by
  let inputEncoding :=
    prodBitEncoding rawWordEncoding unaryNatBitEncoding
  let getWord := projectFirst rawWordEncoding unaryNatBitEncoding
  let getWidth := projectSecond rawWordEncoding unaryNatBitEncoding
  let getCode :=
    (projectFirst RawShapeCode.bitEncoding wordsEncoding).comp getWord
  let getWords :=
    (projectSecond RawShapeCode.bitEncoding wordsEncoding).comp getWord
  let zero := constant inputEncoding natBitEncoding 0
  let binaryWidth := unaryToBinary.comp getWidth
  let counts := zero.fanout binaryWidth
  let foldInput := (getCode.fanout counts).fanout getWords
  exact (RawShapeCode.verticalFoldBoundedProgram.mapFirst
    wordsEncoding).comp foldInput

private theorem rawTraceFoldProgram_run
    (word : RawShapeCode × List (List Bool)) (width : ℕ) :
    rawTraceFoldProgram.run (word, width) =
      (RawShapeCode.verticalFoldBoundedProgram.run
        (word.1, (0, width)), word.2) := by
  rcases word with ⟨code, words⟩
  change
    ((RawShapeCode.verticalFoldBoundedProgram.mapFirst
      wordsEncoding).run
        ((code, (0, unaryToBinary.run width)), words)) = _
  rw [unaryToBinary_run]
  rfl

/-- Feed the checked operator word to the uniform raw trace fold. -/
noncomputable def rawAnyWidthTraceAllProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d)
      (RawShapeCode × List (List Bool))
      (anyWidthOperatorBitEncoding signatureEncoding)
      rawWordEncoding :=
  rawTraceFoldProgram.comp
    (((anyWidthGadgetRawWordsProgram signatureEncoding).mapFirst
      unaryNatBitEncoding).comp
        (operatorRawInputProgram signatureEncoding))

private theorem rawAnyWidthTraceAllProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) :
    (rawAnyWidthTraceAllProgram signatureEncoding).run operator =
      (RawShapeCode.verticalFoldBoundedProgram.run
        ((RawShapeCode.ofShapeCode operator.2.shape),
          (0, operator.1)),
        LabelledCode.encodedWords signatureEncoding
          operator.2.toLabelledCode) := by
  change rawTraceFoldProgram.run
      (AnyWidthGadget.rawWords signatureEncoding
        (⟨operator.1 + operator.1, operator.2⟩ :
          AnyWidthGadget R d),
        operator.1) = _
  exact rawTraceFoldProgram_run _ _

/-- On every checked operator, the raw machine result is literally the
typed complete trace's serialized shape and signature list. -/
theorem rawAnyWidthTraceAllProgram_run_valid
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) :
    (rawAnyWidthTraceAllProgram signatureEncoding).run operator =
      (RawShapeCode.ofShapeCode
          (traceAll operator.1 operator.2).shape,
        LabelledCode.encodedWords signatureEncoding
          (traceAll operator.1 operator.2).toLabelledCode) := by
  have henough : operator.1 ≤
      (RawShapeCode.ofShapeCode operator.2.shape).boundaryFlag.length := by
    simp [RawShapeCode.ofShapeCode,
      operator.2.boundaryCount_eq]
  rw [rawAnyWidthTraceAllProgram_run,
    RawShapeCode.verticalFoldBoundedProgram_run
      _ _ _ henough]
  rw [ofShapeCode_traceAll, encodedWords_traceAll]

/-- One standard TM2 performs the complete trace at an input-selected
operator width. Its output-size bound covers the full shape and every
unchanged signature payload. -/
noncomputable def anyWidthTraceAllProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d)
      (OrderedGadget R d 0)
      (anyWidthOperatorBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run operator := traceAll operator.1 operator.2
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun operator : AnyWidthOperator R d =>
        traceAll operator.1 operator.2)
      (raw := (rawAnyWidthTraceAllProgram
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro operator
      rw [rawAnyWidthTraceAllProgram_run_valid]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun operator : AnyWidthOperator R d =>
        traceAll operator.1 operator.2)
      (raw := (rawAnyWidthTraceAllProgram
        signatureEncoding).polytime)
    · intro _; rfl
    · intro operator
      rw [rawAnyWidthTraceAllProgram_run_valid]
      rfl

/-- `anyWidthTraceAllProgramRawBacked` computes `traceAll`. -/
@[simp]
theorem anyWidthTraceAllProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : AnyWidthOperator R d) :
    (anyWidthTraceAllProgramRawBacked signatureEncoding).run operator =
      traceAll operator.1 operator.2 := rfl

/-- A closed gadget with an erased componentwise-planarity proof. -/
def PlanarClosedGadget (R : Type) (d : ℕ) :=
  {gadget : OrderedGadget R d 0 // gadget.IsComponentwiseOuterPlane}

/-- A planar closed gadget uses exactly the underlying gadget word. -/
noncomputable def planarClosedGadgetBitEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    BitEncoding (PlanarClosedGadget R d) :=
  BitEncoding.restrict
    (rawBackedBitEncoding signatureEncoding)
    OrderedGadget.IsComponentwiseOuterPlane

/-- Trace a certified planar operator at its checked input width. -/
def PlanarAnyWidthOperator.traceAll
    (operator : PlanarAnyWidthOperator R d) :
    PlanarClosedGadget R d :=
  ⟨OrderedGadget.traceAll operator.val.1 operator.val.2,
    OrderedGadget.traceAll_planar operator.val.1
      operator.val.2 operator.property⟩

/-- The uniform trace machine preserves the erased planarity certificate
with no change to its input or output bytes. -/
noncomputable def planarAnyWidthTraceAllProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarAnyWidthOperator R d)
      (PlanarClosedGadget R d)
      (planarAnyWidthOperatorBitEncoding signatureEncoding)
      (planarClosedGadgetBitEncoding signatureEncoding) where
  run := PlanarAnyWidthOperator.traceAll
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarAnyWidthOperator.traceAll)
      (raw := (anyWidthTraceAllProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarAnyWidthOperator.traceAll)
      (raw := (anyWidthTraceAllProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The full trace program returns the full trace of the operator. -/
@[simp]
theorem planarAnyWidthTraceAllProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (operator : PlanarAnyWidthOperator R d) :
    (planarAnyWidthTraceAllProgramRawBacked
      signatureEncoding).run operator =
        operator.traceAll := rfl

end SymPlGH.Diagram.OrderedGadget
