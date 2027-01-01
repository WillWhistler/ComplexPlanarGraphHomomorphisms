module

public import SymPlGH.Diagram.RawGlueMachineAssembly

/-!
# Standard finite machine for total raw pair gluing

The public input is a raw shape record and two binary boundary positions.
Every record field is obtained by framed-list selection from its exact
encoded bytes.  The changed tables are computed by certified row programs,
then the eight fixed output rows and port-table suffix are assembled by
finite framing and append machines.  The final transport uses literal
equality of the assembled bytes and the public raw record encoding.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev indexPairEncoding_rawGlueMachine : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

abbrev natRowEncoding_rawGlueMachine : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

abbrev RawGlueMachine.rawRowsEncoding : BitEncoding (List (List ℕ)) :=
  listBitEncoding natRowEncoding_rawGlueMachine
open RawGlueMachine

noncomputable def RawGlueMachine.inputCodeProgram :
    Program GluePairInput RawShapeCode
      gluePairInputBitEncoding bitEncoding :=
  projectFirst bitEncoding indexPairEncoding_rawGlueMachine

noncomputable def inputPairProgram :
    Program GluePairInput (ℕ × ℕ)
      gluePairInputBitEncoding indexPairEncoding_rawGlueMachine :=
  projectSecond bitEncoding indexPairEncoding_rawGlueMachine

noncomputable def firstBoundaryProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp
    inputPairProgram

noncomputable def secondBoundaryProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp
    inputPairProgram

noncomputable def RawGlueMachine.sourceScalarProgram (position : ℕ) :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (scalarNaturalProgram position).comp inputCodeProgram

noncomputable def RawGlueMachine.sourceRowProgram (position : ℕ) :
    Program GluePairInput (List ℕ)
      gluePairInputBitEncoding natRowEncoding_rawGlueMachine :=
  (fixedNaturalRowProgram position).comp inputCodeProgram

noncomputable def sourcePortRowsProgram :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  naturalPortRowsProgram.comp inputCodeProgram

noncomputable def firstFlagProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    (firstBoundaryProgram.fanout (sourceRowProgram 7))

noncomputable def secondFlagProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    (secondBoundaryProgram.fanout (sourceRowProgram 7))

noncomputable def flagPairProgram :
    Program GluePairInput (ℕ × ℕ)
      gluePairInputBitEncoding indexPairEncoding_rawGlueMachine :=
  firstFlagProgram.fanout secondFlagProgram

noncomputable def firstFarProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    (firstFlagProgram.fanout (sourceRowProgram 5))

noncomputable def secondFarProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp
    (secondFlagProgram.fanout (sourceRowProgram 5))

noncomputable def farPairProgram :
    Program GluePairInput (ℕ × ℕ)
      gluePairInputBitEncoding indexPairEncoding_rawGlueMachine :=
  firstFarProgram.fanout secondFarProgram

noncomputable def updatedFlagCountProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  subtract.comp
    ((sourceScalarProgram 0).fanout
      (constant gluePairInputBitEncoding natBitEncoding 2))

noncomputable def RawGlueMachine.updatedBoundaryCountProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding :=
  subtract.comp
    ((sourceScalarProgram 2).fanout
      (constant gluePairInputBitEncoding natBitEncoding 2))

noncomputable def updatedCirclesProgram :
    Program GluePairInput ℕ
      gluePairInputBitEncoding natBitEncoding := by
  let oldCircles := sourceScalarProgram 3
  let closedEdge :=
    equal.comp
      (firstFarProgram.fanout secondFlagProgram)
  exact
    (selectByBool natBitEncoding).comp
      (closedEdge.fanout
        ((successor.comp oldCircles).fanout oldCircles))

noncomputable def RawGlueMachine.updatedAttachmentProgram :
    Program GluePairInput (List ℕ)
      gluePairInputBitEncoding natRowEncoding_rawGlueMachine :=
  glueAttachmentRowProgram.comp
    (((inputPairProgram.fanout flagPairProgram)).fanout
      (sourceRowProgram 4))

noncomputable def updatedPairingProgram :
    Program GluePairInput (List ℕ)
      gluePairInputBitEncoding natRowEncoding_rawGlueMachine :=
  gluePairingRowProgram.comp
    (((flagPairProgram.fanout farPairProgram)).fanout
      (sourceRowProgram 5))

noncomputable def RawGlueMachine.updatedBoundaryRowProgram :
    Program GluePairInput (List ℕ)
      gluePairInputBitEncoding natRowEncoding_rawGlueMachine :=
  glueBoundaryRowProgram.comp
    (((inputPairProgram.fanout flagPairProgram)).fanout
      (sourceRowProgram 7))

noncomputable def updatedPortRowsProgram :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  compressTwoTableProgram.comp
    (flagPairProgram.fanout sourcePortRowsProgram)

noncomputable def outputRows0 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  updatedPortRowsProgram

noncomputable def outputRows1 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    updatedBoundaryRowProgram outputRows0

noncomputable def outputRows2 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    (sourceRowProgram 6) outputRows1

noncomputable def outputRows3 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    updatedPairingProgram outputRows2

noncomputable def outputRows4 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    updatedAttachmentProgram outputRows3

noncomputable def outputRows5 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    (naturalScalarFieldProgram updatedCirclesProgram)
    outputRows4

noncomputable def outputRows6 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    (naturalScalarFieldProgram updatedBoundaryCountProgram)
    outputRows5

noncomputable def outputRows7 :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    (naturalScalarFieldProgram (sourceScalarProgram 1))
    outputRows6

/-- The complete finite program for every serialized output row. -/
noncomputable def gluePairOutputRowsProgram :
    Program GluePairInput (List (List ℕ))
      gluePairInputBitEncoding rawRowsEncoding :=
  prependNaturalFieldProgram
    (naturalScalarFieldProgram updatedFlagCountProgram)
    outputRows7

private theorem secondFlagProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    secondFlagProgram.run
        (code, (firstBoundary, secondBoundary)) =
      code.boundaryFlagIndex secondBoundary := by
  rfl

private theorem firstFarProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    firstFarProgram.run
        (code, (firstBoundary, secondBoundary)) =
      code.partnerIndex
        (code.boundaryFlagIndex firstBoundary) := by
  rfl

private theorem updatedAttachmentProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedAttachmentProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).attach := by
  rfl

private theorem updatedPairingProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedPairingProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).pairing := by
  rfl

private theorem updatedBoundaryRowProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedBoundaryRowProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).boundaryFlag := by
  rfl

private theorem updatedPortRowsProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedPortRowsProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).portFlag := by
  rfl

private theorem updatedFlagCountProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedFlagCountProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).flag_count := by
  rfl

private theorem updatedBoundaryCountProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedBoundaryCountProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).boundaryCount := by
  rfl

private theorem sourceScalarProgram_three_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (sourceScalarProgram 3).run
        (code, (firstBoundary, secondBoundary)) =
      code.circles := by
  rfl

private theorem updatedCirclesProgram_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    updatedCirclesProgram.run
        (code, (firstBoundary, secondBoundary)) =
      (code.gluePair firstBoundary secondBoundary).circles := by
  simp [updatedCirclesProgram, gluePair,
    firstFarProgram_run, secondFlagProgram_run,
    sourceScalarProgram_three_run]

private theorem sourceScalarProgram_one_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (sourceScalarProgram 1).run
        (code, (firstBoundary, secondBoundary)) =
      code.vertexCount := by
  rfl

private theorem sourceRowProgram_six_run
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) :
    (sourceRowProgram 6).run
        (code, (firstBoundary, secondBoundary)) =
      code.arity := by
  rfl

/-- The finite output-row assembly implements the exact total raw
pair-glue constructor, field by field. -/
theorem gluePairOutputRowsProgram_run
    (input : GluePairInput) :
    gluePairOutputRowsProgram.run input =
      (gluePairFromInput input).serialise := by
  rcases input with ⟨code, ⟨firstBoundary, secondBoundary⟩⟩
  simp only [gluePairOutputRowsProgram,
    outputRows7, outputRows6, outputRows5,
    outputRows4, outputRows3, outputRows2,
    outputRows1, outputRows0,
    prependNaturalFieldProgram_run,
    naturalScalarFieldProgram_run,
    updatedFlagCountProgram_run,
    updatedBoundaryCountProgram_run,
    updatedCirclesProgram_run,
    updatedAttachmentProgram_run,
    updatedPairingProgram_run,
    updatedBoundaryRowProgram_run,
    updatedPortRowsProgram_run,
    sourceScalarProgram_one_run,
    sourceRowProgram_six_run,
    gluePairFromInput, serialise]
  rfl

/-- The complete finite output has exactly the public raw-record bytes. -/
theorem gluePairOutputRowsProgram_encode
    (input : GluePairInput) :
    rawRowsEncoding.encode
        (gluePairOutputRowsProgram.run input) =
      bitEncoding.encode (gluePairFromInput input) := by
  rw [gluePairOutputRowsProgram_run]
  rfl

/-- Total raw pair gluing is computed by a standard finite TM2 in
polynomial time under its exact public bit encodings. -/
theorem gluePair_polytime :
    PolytimeComputable
      gluePairInputBitEncoding bitEncoding
      gluePairFromInput := by
  exact PolytimeComputable.transport_encoding
    (rawFunction := gluePairOutputRowsProgram.run)
    (fun input : GluePairInput => input)
    gluePairFromInput
    (fun _ => rfl)
    gluePairOutputRowsProgram_encode
    gluePairOutputRowsProgram.polytime

/-- Proof-carrying total pair-glue constructor for further machine
composition. -/
noncomputable def gluePairProgram :
    Program GluePairInput RawShapeCode
      gluePairInputBitEncoding bitEncoding where
  run := gluePairFromInput
  outputSize := gluePair_polynomialOutputSize
  polytime := gluePair_polytime

end SymPlGH.Diagram.RawShapeCode
