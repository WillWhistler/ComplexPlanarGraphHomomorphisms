module

public import SymPlGH.Bridge.ActualLabelledJuxtaposeMachine
public import SymPlGH.Bridge.ActualLabelledPairClosureMachine
public import SymPlGH.Diagram.OrderedGadgetMiddleRawBridge
public import SymPlGH.Diagram.RawVerticalFoldMachine

/-!
# Source-paid palette metadata through rectangular middle gluing

The public input contains a complete raw shape, its opaque vertex
shore/index words, and the left offset and interface width in binary.
The physically driven raw vertical-fold TM2 changes only the
shape. It leaves the supplied words in their original vertex order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The total raw vertical-fold machine carrying each supplied palette
label word unchanged. Its operation count is paid for by the physical
boundary row of the raw shape. -/
noncomputable def paletteLabelVerticalFoldProgram :
    Program
      ((RawShapeCode × List (List Bool)) × (ℕ × ℕ))
      (RawShapeCode × List (List Bool))
      (prodBitEncoding
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding))
        (prodBitEncoding natBitEncoding natBitEncoding))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) := by
  let rawEncoding := RawShapeCode.bitEncoding
  let wordsEncoding := listBitEncoding bitstringEncoding
  let pairEncoding := prodBitEncoding natBitEncoding natBitEncoding
  let right :=
    associateRightProduct rawEncoding wordsEncoding pairEncoding
  let swapped :=
    (swapProduct wordsEncoding pairEncoding).mapSecond rawEncoding
  let left :=
    associateLeftProduct rawEncoding pairEncoding wordsEncoding
  let routed := (left.comp swapped).comp right
  exact
    (RawShapeCode.verticalFoldBoundedProgram.mapFirst wordsEncoding).comp
      routed

/-- When the physical boundary table has at least as many entries as
requested closures, the exact fold is performed and the labels are
unchanged. -/
theorem paletteLabelVerticalFoldProgram_run
    (raw : RawShapeCode) (words : List (List Bool))
    (outer arity : ℕ)
    (henough : arity ≤ raw.boundaryFlag.length) :
    paletteLabelVerticalFoldProgram.run
        ((raw, words), (outer, arity)) =
      (RawShapeCode.verticalFold outer arity raw, words) := by
  change
    (RawShapeCode.verticalFoldBoundedProgram.run
      (raw, (outer, arity)), words) = _
  rw [RawShapeCode.verticalFoldBoundedProgram_run raw outer arity henough]

private theorem PaletteFlagGadget.castPortCount_labelWords
    {F : Type} [Field F] {d m n : ℕ}
    {palette : Palette F d} {gadget : OrderedGadget F d m}
    (cert : PaletteFlagGadget palette gadget) (hcount : m = n) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.castPortCount hcount).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  cases hcount
  rfl

private theorem PaletteFlagGadget.closePair_labelWords
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d} {gadget : OrderedGadget F d n}
    (cert : PaletteFlagGadget palette gadget)
    (first second : Fin n) (hdistinct : first ≠ second)
    (hopposite : cert.boundaryColour (gadget.codePort first) ≠
      cert.boundaryColour (gadget.codePort second)) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.closePair first second hdistinct hopposite).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  rw [PaletteFlagGadget.closePair_labelledCode]
  rfl

private theorem PaletteFlagGadget.middleStep_labelWords
    {F : Type} [Field F] {d left right remaining : ℕ}
    {palette : Palette F d}
    {gadget : OrderedGadget F d
      (left + (remaining + 1) + (remaining + 1) + right)}
    (cert : PaletteFlagGadget palette gadget)
    (hpattern : cert.IsMiddleStandard) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.middleStep left right remaining hpattern).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode := by
  unfold PaletteFlagGadget.middleStep OrderedGadget.middleStep
  dsimp only
  simp only [PaletteFlagGadget.castPortCount_labelWords,
    PaletteFlagGadget.closePair_labelWords]

private theorem PaletteFlagGadget.middleFold_labelWords
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d}
    (left right : ℕ) :
    (remaining : ℕ) →
    {gadget : OrderedGadget F d
      (left + remaining + remaining + right)} →
    (cert : PaletteFlagGadget palette gadget) →
    (hpattern : cert.IsMiddleStandard) →
    LabelledCode.encodedWords closedVertexLabelEncoding
        (cert.middleFold left right remaining hpattern).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        cert.labelledCode
  | 0, _, _, _ => by rfl
  | remaining + 1, _, cert, hpattern => by
      change
        LabelledCode.encodedWords closedVertexLabelEncoding
          ((cert.middleStep left right remaining hpattern).middleFold
            left right remaining
            (cert.middleStep_isMiddleStandard left right remaining
              hpattern)).labelledCode = _
      rw [PaletteFlagGadget.middleFold_labelWords left right remaining,
        PaletteFlagGadget.middleStep_labelWords]

/-- The fixed-palette rectangular composition retains exactly the
concatenated source label words. The standard-colour hypotheses are
needed to construct the actual bipartite composition certificate. -/
theorem PaletteFlagGadget.rectangularVerticalCompose_labelWords
    {F : Type} [Field F] {d a b c : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d (a + b)}
    {second : OrderedGadget F d (b + c)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    LabelledCode.encodedWords closedVertexLabelEncoding
        (firstCert.rectangularVerticalCompose secondCert
          hfirst hsecond).labelledCode =
      LabelledCode.encodedWords closedVertexLabelEncoding
        (firstCert.juxtapose secondCert).labelledCode := by
  unfold PaletteFlagGadget.rectangularVerticalCompose
    OrderedGadget.rectangularVerticalCompose
  dsimp only
  rw [PaletteFlagGadget.middleFold_labelWords,
    PaletteFlagGadget.castPortCount_labelWords]

/-- Complete public shape and shore/index bytes after the actual
rectangular composition. The supplied standard certificates enforce
opposite bipartite sides at every joined middle pair. -/
theorem paletteLabelVerticalFoldProgram_actual_rectangular_run
    {F : Type} [Field F] {d a b c : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d (a + b)}
    {second : OrderedGadget F d (b + c)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard)
    (henough : b ≤
      (RawShapeCode.ofShapeCode
        (first.juxtapose second).shape).boundaryFlag.length) :
    paletteLabelVerticalFoldProgram.run
        (paletteLabelRawWords
          (firstCert.juxtapose secondCert).labelledCode,
          (a, b)) =
      paletteLabelRawWords
        (firstCert.rectangularVerticalCompose secondCert
          hfirst hsecond).labelledCode := by
  change paletteLabelVerticalFoldProgram.run
      ((RawShapeCode.ofShapeCode (first.juxtapose second).shape,
          LabelledCode.encodedWords closedVertexLabelEncoding
            (firstCert.juxtapose secondCert).labelledCode),
        (a, b)) = _
  rw [paletteLabelVerticalFoldProgram_run _ _ a b henough]
  apply Prod.ext
  · exact (OrderedGadget.ofShapeCode_rectangularVerticalCompose
      a b c first second).symm
  · exact (PaletteFlagGadget.rectangularVerticalCompose_labelWords
      firstCert secondCert hfirst hsecond).symm

/-- A well-formed rectangular input contains enough actual boundary
entries to pay for all `b` fold steps, so the run theorem needs no
external length promise on certified gadgets. -/
theorem paletteLabelVerticalFoldProgram_actual_rectangular_run_total
    {F : Type} [Field F] {d a b c : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d (a + b)}
    {second : OrderedGadget F d (b + c)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    paletteLabelVerticalFoldProgram.run
        (paletteLabelRawWords
          (firstCert.juxtapose secondCert).labelledCode,
          (a, b)) =
      paletteLabelRawWords
        (firstCert.rectangularVerticalCompose secondCert
          hfirst hsecond).labelledCode := by
  have hlen :
      (RawShapeCode.ofShapeCode
        (first.juxtapose second).shape).boundaryFlag.length =
      (first.juxtapose second).shape.boundaryCount := by
    simp [RawShapeCode.ofShapeCode]
  have hcount := (first.juxtapose second).boundaryCount_eq
  apply paletteLabelVerticalFoldProgram_actual_rectangular_run
    firstCert secondCert hfirst hsecond
  omega

/-- Reinterpret a publicly carried labelled code as its identical raw
shape/encoded-label bytes. This changes no bits and has identity cost. -/
noncomputable def paletteLabelRawWordsProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (RawShapeCode × List (List Bool))
      closedLabelledRawBackedBitEncoding
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) where
  run := paletteLabelRawWords
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := paletteLabelRawWords)
      (function := paletteLabelRawWords)
      (raw := (Program.identity
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding))).outputSize)
    · exact paletteLabelRawWords_encode
    · intro _
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := paletteLabelRawWords)
      (function := paletteLabelRawWords)
      (raw := (Program.identity
        (prodBitEncoding RawShapeCode.bitEncoding
          (listBitEncoding bitstringEncoding))).polytime)
    · exact paletteLabelRawWords_encode
    · intro _
      rfl

/-- One uniform metadata compiler across all rectangular widths. The
left offset and interface width are binary input fields, while the
physical boundary row pays for the number of fold iterations. -/
noncomputable def paletteLabelRectangularComposeUniformProgram :
    Program
      ((LabelledCode (fun _ => Bool × ℕ) ×
          LabelledCode (fun _ => Bool × ℕ)) × (ℕ × ℕ))
      (RawShapeCode × List (List Bool))
      (prodBitEncoding
        (prodBitEncoding closedLabelledRawBackedBitEncoding
          closedLabelledRawBackedBitEncoding)
        (prodBitEncoding natBitEncoding natBitEncoding))
      (prodBitEncoding RawShapeCode.bitEncoding
        (listBitEncoding bitstringEncoding)) := by
  let widths := prodBitEncoding natBitEncoding natBitEncoding
  exact paletteLabelVerticalFoldProgram.comp
    ((paletteLabelRawWordsProgram.mapFirst widths).comp
      (paletteLabelJuxtaposeProgram.mapFirst widths))

/-- Exact uniform run on actual standard certificates. No labels are
reconstructed from signature equality, and the widths are supplied as
part of the public program input. -/
theorem paletteLabelRectangularComposeUniformProgram_actual_run
    {F : Type} [Field F] {d a b c : ℕ}
    {palette : Palette F d}
    {first : OrderedGadget F d (a + b)}
    {second : OrderedGadget F d (b + c)}
    (firstCert : PaletteFlagGadget palette first)
    (secondCert : PaletteFlagGadget palette second)
    (hfirst : firstCert.IsStandard)
    (hsecond : secondCert.IsStandard) :
    paletteLabelRectangularComposeUniformProgram.run
        ((firstCert.labelledCode, secondCert.labelledCode),
          (a, b)) =
      paletteLabelRawWords
        (firstCert.rectangularVerticalCompose secondCert
          hfirst hsecond).labelledCode := by
  change paletteLabelVerticalFoldProgram.run
      (paletteLabelRawWords
        (paletteLabelJuxtaposeProgram.run
          (firstCert.labelledCode, secondCert.labelledCode)),
        (a, b)) = _
  rw [paletteLabelJuxtaposeProgram_actual_run]
  exact paletteLabelVerticalFoldProgram_actual_rectangular_run_total
    firstCert secondCert hfirst hsecond

end SymPlGH.Bridge
