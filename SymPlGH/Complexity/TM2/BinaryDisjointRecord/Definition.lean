module

public import SymPlGH.Complexity.TM2.BinaryAddition
public import SymPlGH.Complexity.TM2.BinaryAdditionRow
public import SymPlGH.Complexity.TM2.BinaryAdditionTable
public import SymPlGH.Complexity.TM2.BinaryAttachmentShiftRow
public import SymPlGH.Complexity.TM2.BinaryShapeRecord.Definition

/-!
# Raw-word specification for diagram disjoint union

This module freezes the exact Boolean-word transformation to be implemented
by the two-record router.  It contains no router syntax or complexity claim.
Every arithmetic field delegates to an independently audited raw-word
kernel, while concatenation is stated literally.

The specification is total on arbitrary words and arbitrary row shapes.
Canonical-natural correspondence is proved separately in the diagram layer.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

/-- Compatibility name for the operation-neutral raw-word shape record. -/
abbrev RecordWords :=
  TM2BinaryShapeRecord.RecordWords

/-- Public raw input encoding for two complete word records. -/
abbrev inputEncoding :
    BitEncoding (RecordWords × RecordWords) :=
  prodBitEncoding
    TM2BinaryShapeRecord.RecordWords.bitEncoding
    TM2BinaryShapeRecord.RecordWords.bitEncoding

namespace RecordWords

/-- Canonical raw-word disjoint union.  The first operand occupies every
initial index segment and the second operand is shifted into the following
segments. -/
def disjointUnion
    (records : RecordWords × RecordWords) :
    RecordWords :=
  let first := records.1
  let second := records.2
  { flag_count :=
      TM2BinaryAddition.sumWords false
        (first.flag_count, second.flag_count)
    vertexCount :=
      TM2BinaryAddition.sumWords false
        (first.vertexCount, second.vertexCount)
    boundaryCount :=
      TM2BinaryAddition.sumWords false
        (first.boundaryCount, second.boundaryCount)
    circles :=
      TM2BinaryAddition.sumWords false
        (first.circles, second.circles)
    attach :=
      first.attach ++
        TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount, first.boundaryCount),
            second.attach)
    pairing :=
      first.pairing ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flag_count, second.pairing)
    arity :=
      first.arity ++ second.arity
    boundaryFlag :=
      first.boundaryFlag ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flag_count, second.boundaryFlag)
    portFlag :=
      first.portFlag ++
        TM2BinaryAdditionTable.addOffsetTableWords
          (first.flag_count, second.portFlag) }

/-- The flag count of a disjoint union is the binary sum of the two flag counts. -/
@[simp]
theorem disjointUnion_flagCount
    (first second : RecordWords) :
    (disjointUnion (first, second)).flag_count =
      TM2BinaryAddition.sumWords false
        (first.flag_count, second.flag_count) :=
  rfl

/-- The vertex count of a disjoint union is the binary sum of the two vertex counts. -/
@[simp]
theorem disjointUnion_vertexCount
    (first second : RecordWords) :
    (disjointUnion (first, second)).vertexCount =
      TM2BinaryAddition.sumWords false
        (first.vertexCount, second.vertexCount) :=
  rfl

/-- The boundary count of a disjoint union is the binary sum of the two boundary counts. -/
@[simp]
theorem disjointUnion_boundaryCount
    (first second : RecordWords) :
    (disjointUnion (first, second)).boundaryCount =
      TM2BinaryAddition.sumWords false
        (first.boundaryCount, second.boundaryCount) :=
  rfl

/-- The circle count of a disjoint union is the binary sum of the two circle counts. -/
@[simp]
theorem disjointUnion_circles
    (first second : RecordWords) :
    (disjointUnion (first, second)).circles =
      TM2BinaryAddition.sumWords false
        (first.circles, second.circles) :=
  rfl

/-- The attachment row of a disjoint union is the first row followed by the shifted second row. -/
@[simp]
theorem disjointUnion_attach
    (first second : RecordWords) :
    (disjointUnion (first, second)).attach =
      first.attach ++
        TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount, first.boundaryCount),
            second.attach) :=
  rfl

/-- The pairing of a disjoint union is the first pairing followed by the second offset by the first
    flag count. -/
@[simp]
theorem disjointUnion_pairing
    (first second : RecordWords) :
    (disjointUnion (first, second)).pairing =
      first.pairing ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flag_count, second.pairing) :=
  rfl

/-- The arity row of a disjoint union is the concatenation of the arity rows. -/
@[simp]
theorem disjointUnion_arity
    (first second : RecordWords) :
    (disjointUnion (first, second)).arity =
      first.arity ++ second.arity :=
  rfl

/-- The boundary flags of a disjoint union are the first followed by the second offset by the first
    flag count. -/
@[simp]
theorem disjointUnion_boundaryFlag
    (first second : RecordWords) :
    (disjointUnion (first, second)).boundaryFlag =
      first.boundaryFlag ++
        TM2BinaryAdditionRow.addOffsetWords
          (first.flag_count, second.boundaryFlag) :=
  rfl

/-- The port table of a disjoint union is the first followed by the second offset by the first flag
    count. -/
@[simp]
theorem disjointUnion_portFlag
    (first second : RecordWords) :
    (disjointUnion (first, second)).portFlag =
      first.portFlag ++
        TM2BinaryAdditionTable.addOffsetTableWords
          (first.flag_count, second.portFlag) :=
  rfl

end RecordWords

end SymPlGH.Complexity.TM2BinaryDisjointRecord
