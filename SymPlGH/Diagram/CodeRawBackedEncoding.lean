module

public import SymPlGH.Diagram.RawOperations
public import SymPlGH.Diagram.RawDisjointComplexity
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.Definition

/-!
# Raw-backed encoding and machine for typed disjoint union

The proof-free raw table encoding is also a decodable representation of
every dependent `ShapeCode`: serialising a typed code always passes the
first-stage table checks, and parsing those tables recovers the code.
Under this representation, the complete raw disjoint-union machine computes
typed `ShapeCode.disjointUnion` with literally the same input and output bits.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

def decodeRawShape (raw : RawShapeCode) : Option ShapeCode :=
  if h : raw.TablesWellSized then some (raw.toShapeCode h) else none

theorem decodeRawShape_ofShapeCode (code : ShapeCode) :
    decodeRawShape (RawShapeCode.ofShapeCode code) = some code := by
  unfold decodeRawShape
  split
  · rename_i h
    rw [RawShapeCode.toShapeCode_ofShapeCode code h]
  · rename_i h
    exact (h (RawShapeCode.ofShapeCode_tablesWellSized code)).elim

/-- An alternative complete encoding of dependent numeric shapes whose
bitstring is exactly the proof-free nested-table representation. -/
def rawBackedBitEncoding : BitEncoding ShapeCode where
  encode code :=
    RawShapeCode.bitEncoding.encode (RawShapeCode.ofShapeCode code)
  decode bits :=
    RawShapeCode.bitEncoding.decode bits >>= decodeRawShape
  decode_encode code := by
    rw [RawShapeCode.bitEncoding.decode_encode]
    simpa using decodeRawShape_ofShapeCode code

/-- The raw-backed encoding of a shape code is the bit encoding of its raw table form. -/
@[simp]
theorem rawBackedBitEncoding_encode (code : ShapeCode) :
    rawBackedBitEncoding.encode code =
      RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code) :=
  rfl

/-- Typed and raw disjoint-union inputs have identical serialized words. -/
theorem rawBacked_disjointUnion_input_encode
    (input : ShapeCode × ShapeCode) :
    RawShapeCode.disjointUnionInputBitEncoding.encode
        (RawShapeCode.ofShapeCode input.1,
          RawShapeCode.ofShapeCode input.2) =
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding).encode
        input := by
  rcases input with ⟨first, second⟩
  rfl

/-- The raw disjoint-union output is exactly the typed result's raw-backed
encoding, with no representation change. -/
theorem rawBacked_disjointUnion_output_encode
    (input : ShapeCode × ShapeCode) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.disjointUnionFromInput
          (RawShapeCode.ofShapeCode input.1,
            RawShapeCode.ofShapeCode input.2)) =
      rawBackedBitEncoding.encode
        (input.1.disjointUnion input.2) := by
  rcases input with ⟨first, second⟩
  simp only [RawShapeCode.disjointUnionFromInput,
    rawBackedBitEncoding_encode,
    RawShapeCode.ofShapeCode_disjointUnion]

/-- Concrete polynomial-time TM2 endpoint for dependent shape-code
disjoint union under its raw-backed decodable encoding. -/
theorem disjointUnion_polytime_rawBacked :
    SymPlGH.Complexity.PolytimeComputable
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding)
      rawBackedBitEncoding
      (fun input : ShapeCode × ShapeCode =>
        input.1.disjointUnion input.2) := by
  exact SymPlGH.Complexity.PolytimeComputable.transport_encoding
    (inputMap := fun input : ShapeCode × ShapeCode =>
      (RawShapeCode.ofShapeCode input.1,
        RawShapeCode.ofShapeCode input.2))
    (function := fun input : ShapeCode × ShapeCode =>
      input.1.disjointUnion input.2)
    rawBacked_disjointUnion_input_encode
    rawBacked_disjointUnion_output_encode
    RawShapeCode.disjointUnion_polytime

/-- The disjoint union has polynomial output size. -/
theorem disjointUnion_polynomialOutputSize_rawBacked :
    SymPlGH.Complexity.PolynomialOutputSize
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding)
      rawBackedBitEncoding
      (fun input : ShapeCode × ShapeCode =>
        input.1.disjointUnion input.2) := by
  exact SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
    (inputMap := fun input : ShapeCode × ShapeCode =>
      (RawShapeCode.ofShapeCode input.1,
        RawShapeCode.ofShapeCode input.2))
    (function := fun input : ShapeCode × ShapeCode =>
      input.1.disjointUnion input.2)
    rawBacked_disjointUnion_input_encode
    rawBacked_disjointUnion_output_encode
    RawShapeCode.disjointUnion_polynomialOutputSize

/-- The polynomial-time program for the disjoint union of two shape codes, under the raw-backed
    encoding. -/
noncomputable def disjointUnionProgramRawBacked :
    SymPlGH.Complexity.Structured.Program
      (ShapeCode × ShapeCode) ShapeCode
      (prodBitEncoding rawBackedBitEncoding rawBackedBitEncoding)
      rawBackedBitEncoding where
  run input := input.1.disjointUnion input.2
  outputSize := disjointUnion_polynomialOutputSize_rawBacked
  polytime := disjointUnion_polytime_rawBacked

end SymPlGH.Diagram.ShapeCode
