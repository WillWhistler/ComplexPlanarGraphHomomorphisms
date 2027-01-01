module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthRectangular
public import SymPlGH.Diagram.OrderedGadgetAnyWidthVerticalMachine
public import SymPlGH.Diagram.OrderedGadgetMiddleRawBridge
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# One machine for rectangular composition at every input-selected width

The input word contains both complete gadget codes and unary `a`, `b`,
`c`. The machine juxtaposes the gadgets, then uses the bounded
raw middle fold with offset `a` and arity `b`. Exact raw shape and label
word bridges identify its result with typed rectangular composition.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

abbrev rectangularWordsEncoding :=
  listBitEncoding bitstringEncoding

abbrev rectangularRawWordEncoding :=
  prodBitEncoding RawShapeCode.bitEncoding rectangularWordsEncoding

noncomputable abbrev rectangularGadgetEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  anyWidthGadgetBitEncoding signatureEncoding

noncomputable abbrev rectangularRequestEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  prodBitEncoding (rectangularGadgetEncoding signatureEncoding)
    unaryNatBitEncoding

noncomputable abbrev rectangularRawInputEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  prodBitEncoding
    (prodBitEncoding
      (rectangularRequestEncoding signatureEncoding)
      (rectangularRequestEncoding signatureEncoding))
    unaryNatBitEncoding

/-- Uniform raw program for the two complete gadget words and their
three unary widths. It is total even on incompatible width claims. -/
noncomputable def rawRectangularComposeProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (RectangularRawInput R d)
      (RawShapeCode × List (List Bool))
      (rectangularRawInputEncoding signatureEncoding)
      rectangularRawWordEncoding := by
  let gadgetEnc := rectangularGadgetEncoding signatureEncoding
  let requestEnc := rectangularRequestEncoding signatureEncoding
  let pairEnc := prodBitEncoding requestEnc requestEnc
  let requests := projectFirst pairEnc unaryNatBitEncoding
  let firstRequest :=
    (projectFirst requestEnc requestEnc).comp requests
  let secondRequest :=
    (projectSecond requestEnc requestEnc).comp requests
  let firstGadget :=
    (projectFirst gadgetEnc unaryNatBitEncoding).comp firstRequest
  let secondGadget :=
    (projectFirst gadgetEnc unaryNatBitEncoding).comp secondRequest
  let left_width :=
    (projectSecond gadgetEnc unaryNatBitEncoding).comp firstRequest
  let interfaceWidth :=
    (projectSecond gadgetEnc unaryNatBitEncoding).comp secondRequest
  let joined :=
    (anyWidthJuxtaposeProgramRawBacked signatureEncoding).comp
      (firstGadget.fanout secondGadget)
  let word :=
    (anyWidthGadgetRawWordsProgram signatureEncoding).comp joined
  let code :=
    (projectFirst RawShapeCode.bitEncoding
      rectangularWordsEncoding).comp word
  let words :=
    (projectSecond RawShapeCode.bitEncoding
      rectangularWordsEncoding).comp word
  let counts :=
    (unaryToBinary.comp left_width).fanout
      (unaryToBinary.comp interfaceWidth)
  let foldInput := (code.fanout counts).fanout words
  exact (RawShapeCode.verticalFoldBoundedProgram.mapFirst
    rectangularWordsEncoding).comp foldInput

/-- The raw program applies the bounded fold with the two encoded widths
to the juxtaposed gadget's raw shape and unchanged label words. -/
private theorem rawRectangularComposeProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : RectangularRawInput R d) :
    let word :=
      (input.1.1.1.juxtapose input.1.2.1).rawWords
        signatureEncoding
    (rawRectangularComposeProgram signatureEncoding).run input =
      (RawShapeCode.verticalFoldBoundedProgram.run
        (word.1, (input.1.1.2, input.1.2.2)), word.2) := by
  rcases input with ⟨⟨⟨first, a⟩, ⟨second, b⟩⟩, c⟩
  change
    (RawShapeCode.verticalFoldBoundedProgram.mapFirst
      rectangularWordsEncoding).run
        ((((first.juxtapose second).rawWords signatureEncoding).1,
          (unaryToBinary.run a, unaryToBinary.run b)),
          ((first.juxtapose second).rawWords signatureEncoding).2) = _
  rw [unaryToBinary_run, unaryToBinary_run]
  rfl

/-- On well-sized typed gadgets, the raw machine's complete shape and
label-word output is exactly the rectangular product's raw word. -/
private theorem rawRectangularComposeProgram_run_typed
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (a b c : ℕ)
    (first : OrderedGadget R d (a + b))
    (second : OrderedGadget R d (b + c)) :
    (rawRectangularComposeProgram signatureEncoding).run
        (((⟨a + b, first⟩, a), (⟨b + c, second⟩, b)), c) =
      AnyWidthGadget.rawWords signatureEncoding
        (⟨a + c, first.rectangularVerticalCompose second⟩ :
          AnyWidthGadget R d) := by
  have henough : b ≤
      (RawShapeCode.ofShapeCode
        (first.juxtapose second).shape).boundaryFlag.length := by
    simp [RawShapeCode.ofShapeCode,
      (first.juxtapose second).boundaryCount_eq]
    omega
  rw [rawRectangularComposeProgram_run]
  change
    (RawShapeCode.verticalFoldBoundedProgram.run
        (RawShapeCode.ofShapeCode
          (first.juxtapose second).shape, (a, b)),
      LabelledCode.encodedWords signatureEncoding
        (first.juxtapose second).toLabelledCode) = _
  rw [RawShapeCode.verticalFoldBoundedProgram_run _ _ _ henough]
  rw [← ofShapeCode_rectangularVerticalCompose a b c first second,
    ← encodedWords_rectangularVerticalCompose
      signatureEncoding a b c first second]
  rfl

/-- The checked input's erased width proofs introduce no difference in
the raw machine word or the typed product word. -/
private theorem rawRectangularComposeProgram_run_valid
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthRectangularInput R d) :
    (rawRectangularComposeProgram signatureEncoding).run input.val =
      AnyWidthGadget.rawWords signatureEncoding
        input.verticalCompose := by
  rcases input with
    ⟨⟨⟨⟨⟨firstWidth, first⟩, a⟩,
      ⟨⟨secondWidth, second⟩, b⟩⟩, c⟩, ⟨hfirst, hsecond⟩⟩
  change firstWidth = a + b at hfirst
  change secondWidth = b + c at hsecond
  subst firstWidth
  subst secondWidth
  simpa [AnyWidthRectangularInput.verticalCompose,
    AnyWidthRectangularInput.first,
    AnyWidthRectangularInput.second,
    AnyWidthRectangularInput.inputWidth,
    AnyWidthRectangularInput.interfaceWidth,
    AnyWidthRectangularInput.outputWidth,
    castPortCount] using
    rawRectangularComposeProgram_run_typed
      signatureEncoding a b c first second

/-- The raw machine's complete output word is the public any-width
encoding of the typed rectangular product. -/
theorem rawRectangularComposeProgram_output_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthRectangularInput R d) :
    rectangularRawWordEncoding.encode
        ((rawRectangularComposeProgram signatureEncoding).run input.val) =
      (anyWidthGadgetBitEncoding signatureEncoding).encode
        input.verticalCompose := by
  rw [rawRectangularComposeProgram_run_valid]
  rfl

/-- A single standard TM2 composes rectangular gadgets at all three
input-selected widths. The certificate covers both full gadget words,
the width fields and every bounded-fold intermediate state. -/
noncomputable def anyWidthRectangularVerticalComposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthRectangularInput R d)
      (AnyWidthGadget R d)
      (anyWidthRectangularInputBitEncoding signatureEncoding)
      (anyWidthGadgetBitEncoding signatureEncoding) where
  run := AnyWidthRectangularInput.verticalCompose
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := AnyWidthRectangularInput.verticalCompose)
      (raw := (rawRectangularComposeProgram
        signatureEncoding).outputSize)
    · intro input
      rfl
    · exact rawRectangularComposeProgram_output_encode
        signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := AnyWidthRectangularInput.verticalCompose)
      (raw := (rawRectangularComposeProgram
        signatureEncoding).polytime)
    · intro input
      rfl
    · exact rawRectangularComposeProgram_output_encode
        signatureEncoding

/-- The rectangular vertical program composes the input gadgets vertically. -/
@[simp]
theorem anyWidthRectangularVerticalComposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthRectangularInput R d) :
    (anyWidthRectangularVerticalComposeProgramRawBacked
      signatureEncoding).run input = input.verticalCompose := rfl

/-- The same uniform machine returns a certified planar rectangular
product; both planarity proofs are erased from the input and output words. -/
noncomputable def planarAnyWidthRectangularVerticalComposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarAnyWidthRectangularInput R d)
      (PlanarAnyWidthGadget R d)
      (planarAnyWidthRectangularInputBitEncoding signatureEncoding)
      (planarAnyWidthGadgetBitEncoding signatureEncoding) where
  run := PlanarAnyWidthRectangularInput.verticalCompose
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarAnyWidthRectangularInput.verticalCompose)
      (raw := (anyWidthRectangularVerticalComposeProgramRawBacked
        signatureEncoding).outputSize)
    · intro input
      rfl
    · intro input
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarAnyWidthRectangularInput.verticalCompose)
      (raw := (anyWidthRectangularVerticalComposeProgramRawBacked
        signatureEncoding).polytime)
    · intro input
      rfl
    · intro input
      rfl

/-- The planar rectangular vertical program composes the input gadgets vertically. -/
@[simp]
theorem planarAnyWidthRectangularVerticalComposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : PlanarAnyWidthRectangularInput R d) :
    (planarAnyWidthRectangularVerticalComposeProgramRawBacked
      signatureEncoding).run input = input.verticalCompose := rfl

end SymPlGH.Diagram.OrderedGadget
