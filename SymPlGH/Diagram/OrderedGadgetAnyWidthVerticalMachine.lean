module

public import SymPlGH.Diagram.OrderedGadgetAnyWidthCupMachine
public import SymPlGH.Diagram.OrderedGadgetAnyWidthVertical
public import SymPlGH.Diagram.OrderedGadgetVerticalRawBridge
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# One machine for vertical composition at every encoded width

The uniform raw machine folds adjacent middle-pair closures, retaining
opaque vertex-label words. Its output is transported through exact raw
record and label-word identities to the typed vertical product. The input
contains both checked operator words, so the width and every bit of each
vertex signature are covered by the machine certificate.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {R : Type} {d : ℕ}

abbrev OrderedGadgetAnyWidthVerticalMachine.wordsEncoding :=
  listBitEncoding bitstringEncoding
open OrderedGadgetAnyWidthVerticalMachine

abbrev OrderedGadgetAnyWidthVerticalMachine.rawWordEncoding :=
  prodBitEncoding RawShapeCode.bitEncoding wordsEncoding

noncomputable abbrev OrderedGadgetAnyWidthVerticalMachine.gadgetEncoding
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :=
  anyWidthGadgetBitEncoding signatureEncoding

/-- The raw record and opaque signature words inside a complete gadget
encoding. -/
def AnyWidthGadget.rawWords
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) :
    RawShapeCode × List (List Bool) :=
  (RawShapeCode.ofShapeCode gadget.2.shape,
    LabelledCode.encodedWords signatureEncoding
      gadget.2.toLabelledCode)

theorem rawWords_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (gadget : AnyWidthGadget R d) :
    rawWordEncoding.encode (gadget.rawWords signatureEncoding) =
      (gadgetEncoding signatureEncoding).encode gadget := by
  rfl

/-- Re-expose a complete gadget word as its literally identical raw record
and framed list of opaque vertex-label words. -/
noncomputable def anyWidthGadgetRawWordsProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d)
      (RawShapeCode × List (List Bool))
      (gadgetEncoding signatureEncoding)
      rawWordEncoding where
  run := AnyWidthGadget.rawWords signatureEncoding
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := AnyWidthGadget.rawWords signatureEncoding)
      (raw := (Program.identity
        (gadgetEncoding signatureEncoding)).outputSize)
    · intro _; rfl
    · intro gadget; exact (rawWords_encode signatureEncoding gadget).symm
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := AnyWidthGadget.rawWords signatureEncoding)
      (raw := (Program.identity
        (gadgetEncoding signatureEncoding)).polytime)
    · intro _; rfl
    · intro gadget; exact (rawWords_encode signatureEncoding gadget).symm

/-- Carry the unary width alongside a raw record while the nested raw fold
is driven by its original boundary table. -/
noncomputable def rawVerticalFoldWithWidthProgram :
    Program ((RawShapeCode × List (List Bool)) × ℕ)
      ((RawShapeCode × List (List Bool)) × ℕ)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding) := by
  let getWord :=
    projectFirst rawWordEncoding unaryNatBitEncoding
  let getWidth :=
    projectSecond rawWordEncoding unaryNatBitEncoding
  let getCode :=
    (projectFirst RawShapeCode.bitEncoding wordsEncoding).comp
      getWord
  let getWords :=
    (projectSecond RawShapeCode.bitEncoding wordsEncoding).comp
      getWord
  let binaryWidth := unaryToBinary.comp getWidth
  let counts := binaryWidth.fanout binaryWidth
  let foldInput := (getCode.fanout counts).fanout getWords
  let fold :=
    RawShapeCode.verticalFoldBoundedProgram.mapFirst
      wordsEncoding
  exact (fold.comp foldInput).fanout getWidth

/-- The raw vertical fold program folds the word with the given width. -/
theorem rawVerticalFoldWithWidthProgram_run
    (word : RawShapeCode × List (List Bool)) (width : ℕ) :
    rawVerticalFoldWithWidthProgram.run (word, width) =
      ((RawShapeCode.verticalFoldBoundedProgram.run
          (word.1, (width, width)), word.2), width) := by
  rcases word with ⟨code, words⟩
  change
    ((RawShapeCode.verticalFoldBoundedProgram.mapFirst
        wordsEncoding).run
      ((code, (unaryToBinary.run width,
        unaryToBinary.run width)), words), width) = _
  rw [unaryToBinary_run]
  rfl

/-- Retain the unary input width while folding the raw record carried by a
complete typed gadget word. -/
noncomputable def anyWidthRawVerticalFoldProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthGadget R d × ℕ)
      ((RawShapeCode × List (List Bool)) × ℕ)
      (prodBitEncoding (gadgetEncoding signatureEncoding)
        unaryNatBitEncoding)
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding) :=
  rawVerticalFoldWithWidthProgram.comp
    ((anyWidthGadgetRawWordsProgram
      signatureEncoding).mapFirst unaryNatBitEncoding)

/-- Read the checked unary width of an operator from its second input
frame. -/
noncomputable def anyWidthOperatorWidthProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d) ℕ
      (anyWidthOperatorBitEncoding signatureEncoding)
      unaryNatBitEncoding where
  run := Sigma.fst
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawOperator)
      (function := Sigma.fst)
      (raw := (projectSecond
        (gadgetEncoding signatureEncoding)
        unaryNatBitEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawOperator)
      (function := Sigma.fst)
      (raw := (projectSecond
        (gadgetEncoding signatureEncoding)
        unaryNatBitEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- Route both checked operator words through uniform juxtaposition and
the raw vertical fold, retaining the unary operator width. -/
noncomputable def rawVerticalComposeProgram
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthOperator R d × AnyWidthOperator R d)
      ((RawShapeCode × List (List Bool)) × ℕ)
      (prodBitEncoding
        (anyWidthOperatorBitEncoding signatureEncoding)
        (anyWidthOperatorBitEncoding signatureEncoding))
      (prodBitEncoding rawWordEncoding unaryNatBitEncoding) := by
  let operatorEnc := anyWidthOperatorBitEncoding signatureEncoding
  let first := projectFirst operatorEnc operatorEnc
  let second := projectSecond operatorEnc operatorEnc
  let firstGadget :=
    (anyWidthOperatorAsGadgetProgramRawBacked
      signatureEncoding).comp first
  let secondGadget :=
    (anyWidthOperatorAsGadgetProgramRawBacked
      signatureEncoding).comp second
  let joined :=
    (anyWidthJuxtaposeProgramRawBacked
      signatureEncoding).comp
        (firstGadget.fanout secondGadget)
  let width :=
    (anyWidthOperatorWidthProgram
      signatureEncoding).comp first
  exact (anyWidthRawVerticalFoldProgram
    signatureEncoding).comp (joined.fanout width)

private theorem rawVerticalComposeProgram_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (first second : AnyWidthOperator R d) :
    let word :=
      (first.asGadget.juxtapose second.asGadget).rawWords
        signatureEncoding
    (rawVerticalComposeProgram
      signatureEncoding).run (first, second) =
      ((RawShapeCode.verticalFoldBoundedProgram.run
          (word.1, (first.1, first.1)), word.2), first.1) := by
  dsimp only
  change rawVerticalFoldWithWidthProgram.run
      ((first.asGadget.juxtapose second.asGadget).rawWords
        signatureEncoding, first.1) = _
  exact rawVerticalFoldWithWidthProgram_run _ _

/-- On the shared-width input, every requested closure is backed by an
actual boundary-row entry, and the raw result is literally the typed
vertical product's shape and vertex-label list. -/
private theorem rawVerticalComposeProgram_run_valid
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthVerticalInput R d) :
    (rawVerticalComposeProgram signatureEncoding).run
        input.toOperatorPair =
      ((RawShapeCode.ofShapeCode
          input.verticalCompose.2.shape,
        LabelledCode.encodedWords signatureEncoding
          input.verticalCompose.2.toLabelledCode),
        input.1) := by
  rcases input with ⟨width, ⟨first, second⟩⟩
  have henough : width ≤
      (RawShapeCode.ofShapeCode
        (first.juxtapose second).shape).boundaryFlag.length := by
    simp [RawShapeCode.ofShapeCode,
      (first.juxtapose second).boundaryCount_eq]
    omega
  rw [rawVerticalComposeProgram_run]
  change
    ((RawShapeCode.verticalFoldBoundedProgram.run
        (RawShapeCode.ofShapeCode
          (first.juxtapose second).shape,
          (width, width)),
      LabelledCode.encodedWords signatureEncoding
        (first.juxtapose second).toLabelledCode), width) =
      ((RawShapeCode.ofShapeCode
          (first.verticalCompose second).shape,
        LabelledCode.encodedWords signatureEncoding
          (first.verticalCompose second).toLabelledCode), width)
  rw [RawShapeCode.verticalFoldBoundedProgram_run
    _ _ _ henough]
  rw [← ofShapeCode_verticalCompose width first second,
    ← encodedWords_verticalCompose
      signatureEncoding width first second]

/-- The raw machine's complete result word is exactly the public operator
encoding of the typed vertical product. -/
theorem rawVerticalComposeProgram_output_encode
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthVerticalInput R d) :
    (prodBitEncoding rawWordEncoding unaryNatBitEncoding).encode
        ((rawVerticalComposeProgram signatureEncoding).run
          input.toOperatorPair) =
      (anyWidthOperatorBitEncoding signatureEncoding).encode
        input.verticalCompose := by
  rw [rawVerticalComposeProgram_run_valid,
    anyWidthOperatorBitEncoding_encode]
  change
    (prodBitEncoding rawWordEncoding unaryNatBitEncoding).encode
        (AnyWidthGadget.rawWords signatureEncoding
          (⟨input.1 + input.1,
            input.verticalCompose.2⟩ : AnyWidthGadget R d),
          input.1) =
      (prodBitEncoding (gadgetEncoding signatureEncoding)
        unaryNatBitEncoding).encode
          ((⟨input.1 + input.1,
            input.verticalCompose.2⟩ : AnyWidthGadget R d), input.1)
  let gadget : AnyWidthGadget R d :=
    ⟨input.1 + input.1, input.verticalCompose.2⟩
  change productFirstFrame
      (rawWordEncoding.encode
        (gadget.rawWords signatureEncoding)) ++
        unaryNatBitEncoding.encode input.1 =
    productFirstFrame
      ((gadgetEncoding signatureEncoding).encode gadget) ++
        unaryNatBitEncoding.encode input.1
  exact congrArg
    (fun bits => productFirstFrame bits ++
      unaryNatBitEncoding.encode input.1)
    (rawWords_encode signatureEncoding gadget)

/-- One standard two-tape machine composes checked-width operators for
every input-selected width. The certificate covers all shape tables,
signature payloads, the retained unary width, and every fold prefix. -/
noncomputable def anyWidthVerticalComposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (AnyWidthVerticalInput R d)
      (AnyWidthOperator R d)
      (anyWidthVerticalInputBitEncoding signatureEncoding)
      (anyWidthOperatorBitEncoding signatureEncoding) where
  run := AnyWidthVerticalInput.verticalCompose
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := AnyWidthVerticalInput.toOperatorPair)
      (function := AnyWidthVerticalInput.verticalCompose)
      (raw := (rawVerticalComposeProgram
        signatureEncoding).outputSize)
    · intro input
      exact (anyWidthVerticalInputBitEncoding_encode
        signatureEncoding input).symm
    · exact rawVerticalComposeProgram_output_encode
        signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := AnyWidthVerticalInput.toOperatorPair)
      (function := AnyWidthVerticalInput.verticalCompose)
      (raw := (rawVerticalComposeProgram
        signatureEncoding).polytime)
    · intro input
      exact (anyWidthVerticalInputBitEncoding_encode
        signatureEncoding input).symm
    · exact rawVerticalComposeProgram_output_encode
        signatureEncoding

/-- The vertical program composes the input gadgets vertically. -/
@[simp] theorem anyWidthVerticalComposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : AnyWidthVerticalInput R d) :
    (anyWidthVerticalComposeProgramRawBacked
      signatureEncoding).run input =
        input.verticalCompose := rfl

/-- The same uniform machine returns the certified planar vertical
product, with the planarity proofs absent from both bitstrings. -/
noncomputable def planarAnyWidthVerticalComposeProgramRawBacked
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity)) :
    Program (PlanarAnyWidthVerticalInput R d)
      (PlanarAnyWidthOperator R d)
      (planarAnyWidthVerticalInputBitEncoding signatureEncoding)
      (planarAnyWidthOperatorBitEncoding signatureEncoding) where
  run := PlanarAnyWidthVerticalInput.verticalCompose
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarAnyWidthVerticalInput.verticalCompose)
      (raw := (anyWidthVerticalComposeProgramRawBacked
        signatureEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := PlanarAnyWidthVerticalInput.verticalCompose)
      (raw := (anyWidthVerticalComposeProgramRawBacked
        signatureEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The planar vertical program composes the input gadgets vertically. -/
@[simp] theorem planarAnyWidthVerticalComposeProgramRawBacked_run
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature R d arity))
    (input : PlanarAnyWidthVerticalInput R d) :
    (planarAnyWidthVerticalComposeProgramRawBacked
      signatureEncoding).run input =
        input.verticalCompose := rfl

end SymPlGH.Diagram.OrderedGadget
