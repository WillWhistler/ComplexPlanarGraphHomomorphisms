module

public import SymPlGH.Complexity.TM2.BinaryShapeRecord.Representation
public import SymPlGH.Complexity.TM2.BinaryVertexExcisionRecord.Definition

/-!
# Representation equations for raw-word vertex excision

This module exposes the byte-level contract consumed by the vertex-excision
record router. The public product frame, complete input record, requested
vertex word, changed fixed fields, and erased port-table tail remain
literal. It contains no machine syntax or complexity claim.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryVertexExcisionRecord

namespace RecordWords

/-- Shared encoding of one raw-word row. -/
abbrev rowEncoding :
    BitEncoding (List (List Bool)) :=
  TM2BinaryShapeRecord.RecordWords.rowEncoding

/-- Shared physical frame occupied by one record field. -/
abbrev fieldFrame :
    List (List Bool) → List Bool :=
  TM2BinaryShapeRecord.RecordWords.fieldFrame

/-- Shared eight-field record prefix. -/
abbrev fixedPrefix :
    RecordWords → List Bool :=
  TM2BinaryShapeRecord.RecordWords.fixedPrefix

/-- Complete encoded port-row suffix, including its final outer list token. -/
def tailEncoding
    (record : RecordWords) : List Bool :=
  (listBitEncoding rowEncoding).encode
    record.portFlag

/-- Complete encoded record component inside the public product. -/
def componentWord
    (record : RecordWords) : List Bool :=
  TM2BinaryShapeRecord.RecordWords.bitEncoding.encode
    record

/-- Every component word is its fixed prefix followed by its complete port
suffix. -/
theorem componentWord_eq
    (record : RecordWords) :
    componentWord record =
      fixedPrefix record ++
        tailEncoding record := by
  exact
    TM2BinaryShapeRecord.RecordWords.bitEncoding_encode_eq_fixedPrefix_append_tail
      record

/-- Exact public input word before any router parsing. -/
theorem inputEncoding_encode
    (record : RecordWords) (removedVertex : List Bool) :
    inputEncoding.encode (record, removedVertex) =
      productFirstFrame (componentWord record) ++
        removedVertex :=
  rfl

/-- The complete record component fits inside the public product input. -/
theorem componentWord_length_le_inputSize
    (record : RecordWords) (removedVertex : List Bool) :
    (componentWord record).length ≤
      inputEncoding.size (record, removedVertex) := by
  change
    TM2BinaryShapeRecord.RecordWords.bitEncoding.size
        record ≤
      inputEncoding.size (record, removedVertex)
  simp only [inputEncoding, prodBitEncoding_size]
  omega

end RecordWords

end SymPlGH.Complexity.TM2BinaryVertexExcisionRecord
