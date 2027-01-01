module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCornerProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleCandidatesProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-!
# Physical edge offsets for a raw flag triangle

The three edge ranges are end-tuple, side-label, and corner-tuple.
Their zero-based offsets are computed from framed physical list lengths.
The candidate is allowed to be out of range; checked inputs and the
dense filter supply the bounds for semantic interpretation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawTriangleIndicesProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawTriangleIndicesProgram := boolBitEncoding
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.LN := listBitEncoding N_finiteNetworkFlagRawTriangleIndicesProgram
open FiniteNetworkFlagRawTriangleIndicesProgram
abbrev Row_finiteNetworkFlagRawTriangleIndicesProgram := prodBitEncoding N_finiteNetworkFlagRawTriangleIndicesProgram LN
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawTriangleIndicesProgram
abbrev Raw_finiteNetworkFlagRawTriangleIndicesProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.Tail := prodBitEncoding (listBitEncoding unitBitEncoding) LRow
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.NB := prodBitEncoding N_finiteNetworkFlagRawTriangleIndicesProgram B_finiteNetworkFlagRawTriangleIndicesProgram
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawTriangleIndicesProgram
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawTriangleIndicesProgram
abbrev Input_finiteNetworkFlagRawTriangleIndicesProgram := prodBitEncoding Raw_finiteNetworkFlagRawTriangleIndicesProgram Candidate
abbrev FiniteNetworkFlagRawTriangleIndicesProgram.ThreeEdges := prodBitEncoding (prodBitEncoding N_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram) N_finiteNetworkFlagRawTriangleIndicesProgram

/-- Binary digit of a physical side bit. -/
noncomputable def finiteNetworkFlagSideDigitProgram : Program Bool ℕ B_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
  ofFiniteDomain B_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram Bool.toNat

/-- The side digit of a side is its natural value. -/
@[simp] theorem finiteNetworkFlagSideDigitProgram_run (side : Bool) :
    finiteNetworkFlagSideDigitProgram.run side = side.toNat := rfl

/-- Row-major edge indices, before any semantic numbering change. -/
noncomputable def finiteNetworkFlagRawTriangleEdgeIndices
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    (ℕ × ℕ) × ℕ :=
  let w := input.1.pairingWireList.length
  let n := input.2.2.length
  let labels := input.2.1.length
  let wire := candidate.1.1.1
  let endSide := candidate.1.1.2
  let faceSide := candidate.1.2
  let tuple := candidate.2
  let edge01 := (2 * wire + endSide.toNat) * n + tuple
  let edge12 := 2 * w * n +
    (2 * wire + faceSide.toNat) * labels +
      finiteNetworkFlagRawEndLabelProgram.run (input, candidate)
  let edge02 := 2 * w * n + 2 * w * labels +
    finiteNetworkFlagRawCornerProgram.run (input, candidate) * n + tuple
  ((edge01, edge12), edge02)

/-- A standard-TM2 client for all three physical edge offsets of one
candidate triangle. -/
noncomputable def finiteNetworkFlagRawTriangleEdgeIndicesProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ((ℕ × ℕ) × ℕ)
        Input_finiteNetworkFlagRawTriangleIndicesProgram ThreeEdges := by
  let source : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram Raw_finiteNetworkFlagRawTriangleIndicesProgram := projectFirst Raw_finiteNetworkFlagRawTriangleIndicesProgram Candidate
  let candidate : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram Candidate := projectSecond Raw_finiteNetworkFlagRawTriangleIndicesProgram Candidate
  let slot : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram NBB :=
    (projectFirst NBB N_finiteNetworkFlagRawTriangleIndicesProgram).comp candidate
  let wireEnd : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram NB :=
    (projectFirst NB B_finiteNetworkFlagRawTriangleIndicesProgram).comp slot
  let wire : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    (projectFirst N_finiteNetworkFlagRawTriangleIndicesProgram B_finiteNetworkFlagRawTriangleIndicesProgram).comp wireEnd
  let endSide : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram B_finiteNetworkFlagRawTriangleIndicesProgram :=
    (projectSecond N_finiteNetworkFlagRawTriangleIndicesProgram B_finiteNetworkFlagRawTriangleIndicesProgram).comp wireEnd
  let faceSide : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram B_finiteNetworkFlagRawTriangleIndicesProgram :=
    (projectSecond NB B_finiteNetworkFlagRawTriangleIndicesProgram).comp slot
  let tuple : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    (projectSecond NBB N_finiteNetworkFlagRawTriangleIndicesProgram).comp candidate
  let shape : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram ShapeCode.rawBackedBitEncoding :=
    (projectFirst ShapeCode.rawBackedBitEncoding Tail).comp source
  let tail : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram Tail :=
    (projectSecond ShapeCode.rawBackedBitEncoding Tail).comp source
  let markers : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram (listBitEncoding unitBitEncoding) :=
    (projectFirst (listBitEncoding unitBitEncoding) LRow).comp tail
  let rows : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram LRow :=
    (projectSecond (listBitEncoding unitBitEncoding) LRow).comp tail
  let wireCount : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    (lengthFramedList N_finiteNetworkFlagRawTriangleIndicesProgram).comp
      (finiteNetworkFlagRawWireRepresentativesProgram.comp source)
  let tupleCount : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    (lengthFramedList Row_finiteNetworkFlagRawTriangleIndicesProgram).comp rows
  let labelCount : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    (lengthFramedList unitBitEncoding).comp markers
  let twoWire : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (wire.fanout wire)
  let twoWireCount : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (wireCount.fanout wireCount)
  let endDigit : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    finiteNetworkFlagSideDigitProgram.comp endSide
  let faceDigit : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    finiteNetworkFlagSideDigitProgram.comp faceSide
  let endPosition : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (twoWire.fanout endDigit)
  let facePosition : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (twoWire.fanout faceDigit)
  let edge01 : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp
      ((multiplication.comp (endPosition.fanout tupleCount)).fanout tuple)
  let firstRange : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    multiplication.comp (twoWireCount.fanout tupleCount)
  let sidePosition : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp
      ((multiplication.comp (facePosition.fanout labelCount)).fanout
        finiteNetworkFlagRawEndLabelProgram)
  let edge12 : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (firstRange.fanout sidePosition)
  let secondRange : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    multiplication.comp (twoWireCount.fanout labelCount)
  let cornerRange : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (firstRange.fanout secondRange)
  let cornerPosition : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp
      ((multiplication.comp
        (finiteNetworkFlagRawCornerProgram.fanout tupleCount)).fanout tuple)
  let edge02 : Program _ _ Input_finiteNetworkFlagRawTriangleIndicesProgram N_finiteNetworkFlagRawTriangleIndicesProgram :=
    add.comp (cornerRange.fanout cornerPosition)
  exact (edge01.fanout edge12).fanout edge02

/-- The triangle indices program computes the three physical edge offsets of a raw flag triangle. -/
theorem finiteNetworkFlagRawTriangleEdgeIndicesProgram_run
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    finiteNetworkFlagRawTriangleEdgeIndicesProgram.run
      (input, candidate) =
        finiteNetworkFlagRawTriangleEdgeIndices input candidate := by
  have hshape :
      ((projectFirst ShapeCode.rawBackedBitEncoding Tail).comp
        (projectFirst Raw_finiteNetworkFlagRawTriangleIndicesProgram Candidate)).run (input, candidate) =
          input.1 := rfl
  have htail :
      ((projectSecond ShapeCode.rawBackedBitEncoding Tail).comp
        (projectFirst Raw_finiteNetworkFlagRawTriangleIndicesProgram Candidate)).run (input, candidate) =
          input.2 := rfl
  simp only [finiteNetworkFlagRawTriangleEdgeIndicesProgram,
    finiteNetworkFlagRawTriangleEdgeIndices,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    lengthFramedList_run, multiplication_run, add_run,
    finiteNetworkFlagSideDigitProgram_run,
    finiteNetworkFlagRawWireRepresentativesProgram_run,
    hshape, htail]
  simp only [List.length_map]
  ring

end SymPlGH.Bridge
