module

public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Bridge.Challenge.ChallengeClosedRawBackedSize
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelsUniform
public import SymPlGH.Diagram.CodeLabelledDisjointUnionMachine

/-!
# Polynomial-time side partition of labelled-code vertices

The raw-backed encoding of a fixed-label numeric code is byte-identical to
a raw shape paired with its framed vertex-label list. The machine projects
that list, enumerates physical vertex positions, and filters by the Boolean
side tag without changing order. This is the vertex-partition stage of
closed RawCode recovery; edge numbering and row construction are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The bit encoding of `Bool × ℕ`. -/
abbrev recoveryLabelEncoding : BitEncoding (Bool × ℕ) :=
  ClosedLabelsUniform.labelEncoding

/-- The bit encoding of `ℕ × (Bool × ℕ)`, as pairs of `natBitEncoding` and `recoveryLabelEncoding`. -/
abbrev recoveryIndexedLabelEncoding : BitEncoding (ℕ × (Bool × ℕ)) :=
  prodBitEncoding natBitEncoding recoveryLabelEncoding

/-- Test whether an indexed vertex label belongs to one side. -/
noncomputable def indexedLabelHasSide (side : Bool) :
    Program (ℕ × (Bool × ℕ)) Bool
      recoveryIndexedLabelEncoding boolBitEncoding :=
  (ofFiniteDomain boolBitEncoding boolBitEncoding
    (fun tag => tag == side)).comp
    ((projectFirst boolBitEncoding natBitEncoding).comp
      (projectSecond natBitEncoding recoveryLabelEncoding))

/-- The side test checks the side of an indexed label. -/
@[simp] theorem indexedLabel_hasSide_run (side : Bool)
    (entry : ℕ × (Bool × ℕ)) :
    (indexedLabelHasSide side).run entry =
      (entry.2.1 == side) := rfl

/-- Enumerate and retain the positions on one side of a flat label list. -/
noncomputable def sidePositionsListProgram (side : Bool) :
    Program (List (Bool × ℕ)) (List (ℕ × (Bool × ℕ)))
      (listBitEncoding recoveryLabelEncoding)
      (listBitEncoding recoveryIndexedLabelEncoding) :=
  (filterFramedList (indexedLabelHasSide side)).comp
    (enumerateFramedList recoveryLabelEncoding)

/-- The side positions program lists the positions of the labels on the given side. -/
@[simp] theorem sidePositionsListProgram_run (side : Bool)
    (labels : List (Bool × ℕ)) :
    (sidePositionsListProgram side).run labels =
      (labels.mapIdx fun index label => (index, label)).filter
        (fun entry => entry.2.1 == side) := by
  simp [sidePositionsListProgram]
  congr 1

/-- The vertex positions and labels on one side, in their source order. -/
def orderedSideVertices (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    List (ℕ × (Bool × ℕ)) :=
  ((List.ofFn code.signatureCode).mapIdx
    fun index label => (index, label)).filter
      (fun entry => entry.2.1 == side)

noncomputable def sidePositionsFlatProgram (side : Bool) :
    Program (ShapeCode × List (Bool × ℕ))
      (List (ℕ × (Bool × ℕ)))
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      (listBitEncoding recoveryIndexedLabelEncoding) :=
  (sidePositionsListProgram side).comp
    (projectSecond ShapeCode.rawBackedBitEncoding
      (listBitEncoding recoveryLabelEncoding))

theorem sidePositions_flat_code (side : Bool)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (sidePositionsFlatProgram side).run
      (LabelledCode.flat (Bool × ℕ) code) =
        orderedSideVertices side code := by
  exact sidePositionsListProgram_run side
    (List.ofFn code.signatureCode)

theorem ChallengePaletteRawRecoveryVertexPartition.rawBacked_encode_eq_flatLabels
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (LabelledCode.flatEncoding recoveryLabelEncoding).encode
      (LabelledCode.flat (Bool × ℕ) code) =
        closedLabelledRawBackedBitEncoding.encode code := by
  change (LabelledCode.flatEncoding recoveryLabelEncoding).encode
      (LabelledCode.flat (Bool × ℕ) code) =
    (LabelledCode.rawBackedBitEncoding
      (fun _ => recoveryLabelEncoding)).encode code
  exact LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code
open ChallengePaletteRawRecoveryVertexPartition

/-- A standard polynomial-time TM2 computes the ordered side-specific
vertex list directly from raw-backed labelled-code bytes. -/
noncomputable def sidePositionsCodeProgram (side : Bool) :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (Bool × ℕ)))
      closedLabelledRawBackedBitEncoding
      (listBitEncoding recoveryIndexedLabelEncoding) where
  run := orderedSideVertices side
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := LabelledCode.flat (Bool × ℕ))
      (function := orderedSideVertices side)
      rawBacked_encode_eq_flatLabels
      (fun code => congrArg
        (listBitEncoding recoveryIndexedLabelEncoding).encode
        (sidePositions_flat_code side code))
      (sidePositionsFlatProgram side).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := LabelledCode.flat (Bool × ℕ))
      (function := orderedSideVertices side)
      rawBacked_encode_eq_flatLabels
      (fun code => congrArg
        (listBitEncoding recoveryIndexedLabelEncoding).encode
        (sidePositions_flat_code side code))
      (sidePositionsFlatProgram side).polytime

/-- Run the two side partitions together, retaining the order within each
vertex class. -/
noncomputable def orderedVertexPartitionProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List (ℕ × (Bool × ℕ)) × List (ℕ × (Bool × ℕ)))
      closedLabelledRawBackedBitEncoding
      (prodBitEncoding
        (listBitEncoding recoveryIndexedLabelEncoding)
        (listBitEncoding recoveryIndexedLabelEncoding)) :=
  (sidePositionsCodeProgram false).fanout
    (sidePositionsCodeProgram true)

/-- The vertex partition program lists the left vertices and the right vertices. -/
@[simp] theorem orderedVertexPartitionProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    orderedVertexPartitionProgram.run code =
      (orderedSideVertices false code,
        orderedSideVertices true code) := rfl

end SymPlGH.Bridge
