module

public import SymPlGH.Encoding.List

/-!
# Neutral raw-word shape-record representation

This module owns the encoding-identical Boolean-word form of an unchecked
raw shape record.  Every natural payload is represented by an opaque Boolean
word, while the outer representation is the same nested self-delimiting list
used by `RawShapeCode`:

* four singleton scalar rows;
* attachment, pairing, arity, and boundary rows; and
* an arbitrary tail of port rows.

The representation is independent of every diagram operation.  Boundary
reversal, disjoint union, excision, gluing, and substitution define their
word-level transformations in operation-specific modules.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryShapeRecord

/-- Encoding-level fixed-field shape record whose scalar and table entries
are raw Boolean words. -/
structure RecordWords where
  /-- Encoded prospective flag count. -/
  flag_count : List Bool
  /-- Encoded prospective vertex count. -/
  vertexCount : List Bool
  /-- Encoded prospective boundary count. -/
  boundaryCount : List Bool
  /-- Encoded free-circle count. -/
  circles : List Bool
  /-- Encoded attachment entries. -/
  attach : List (List Bool)
  /-- Encoded pairing entries. -/
  pairing : List (List Bool)
  /-- Encoded arity entries. -/
  arity : List (List Bool)
  /-- Encoded boundary-flag entries. -/
  boundaryFlag : List (List Bool)
  /-- Encoded port rows following the eight fixed outer fields. -/
  portFlag : List (List (List Bool))
  deriving DecidableEq

namespace RecordWords

/-- Two neutral raw-word records are equal when all nine exposed fields are
equal. This named extensionality principle keeps operation bridges
field-auditable. -/
@[ext]
theorem ext
    {left right : RecordWords}
    (flag_count : left.flag_count = right.flag_count)
    (vertexCount : left.vertexCount = right.vertexCount)
    (boundaryCount : left.boundaryCount = right.boundaryCount)
    (circles : left.circles = right.circles)
    (attach : left.attach = right.attach)
    (pairing : left.pairing = right.pairing)
    (arity : left.arity = right.arity)
    (boundaryFlag : left.boundaryFlag = right.boundaryFlag)
    (portFlag : left.portFlag = right.portFlag) :
    left = right := by
  cases left
  cases right
  simp_all

/-- One row is a canonically framed list of opaque Boolean words. -/
abbrev rowEncoding : BitEncoding (List (List Bool)) :=
  listBitEncoding bitstringEncoding

/-- Fixed-field outer serialisation, identical in shape to the raw diagram
record after replacing every natural by its encoded word. -/
def serialise (record : RecordWords) :
    List (List (List Bool)) :=
  [[record.flag_count], [record.vertexCount],
    [record.boundaryCount], [record.circles],
    record.attach, record.pairing, record.arity,
    record.boundaryFlag] ++ record.portFlag

/-- Parse the fixed-field raw-word representation. -/
def deserialise :
    List (List (List Bool)) → Option RecordWords
  | [flag_count] :: [vertexCount] :: [boundaryCount] :: [circles] ::
      attach :: pairing :: arity :: boundaryFlag :: portFlag =>
    some
      { flag_count := flag_count
        vertexCount := vertexCount
        boundaryCount := boundaryCount
        circles := circles
        attach := attach
        pairing := pairing
        arity := arity
        boundaryFlag := boundaryFlag
        portFlag := portFlag }
  | _ => none

/-- Canonical raw-word records round-trip through their fixed-field parser. -/
@[simp]
theorem deserialise_serialise (record : RecordWords) :
    deserialise record.serialise = some record := by
  simp [serialise, deserialise]

/-- Complete nested-list encoding of the raw-word shape record. -/
def bitEncoding : BitEncoding RecordWords where
  encode record :=
    (listBitEncoding rowEncoding).encode
      record.serialise
  decode bits := do
    let fields ←
      (listBitEncoding rowEncoding).decode bits
    deserialise fields
  decode_encode record := by
    simp

/-- A raw shape record is encoded as the framed list of its serialised rows. -/
@[simp]
theorem bitEncoding_encode (record : RecordWords) :
    bitEncoding.encode record =
      (listBitEncoding rowEncoding).encode
        record.serialise :=
  rfl

end RecordWords

end SymPlGH.Complexity.TM2BinaryShapeRecord
