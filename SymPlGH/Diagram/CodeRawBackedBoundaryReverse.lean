module

public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Diagram.RawBoundaryReverseComplexity
public import SymPlGH.Diagram.RawBoundaryReverseCorrectness
public import SymPlGH.Diagram.RawBoundaryReverseSize
public import SymPlGH.Diagram.CodeRawBackedBoundaryRotateSize

/-!
# Typed boundary reversal under the raw-backed encoding

The complete raw boundary-reversal TM2 also computes the dependent
`ShapeCode.reverseBoundary`: raw serialization commutes literally with that
operation, and the raw-backed encoding uses exactly those serialized bits.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- The typed input has exactly the raw machine's input word. -/
alias rawBacked_reverseBoundary_input_encode := SymPlGH.Diagram.ShapeCode.rawBacked_rotateBoundary_input_encode

/-- The raw machine's output word is exactly the raw-backed encoding of
dependent boundary reversal. -/
theorem rawBacked_reverseBoundary_output_encode (code : ShapeCode) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code).reverseBoundary =
      rawBackedBitEncoding.encode code.reverseBoundary := by
  rw [← RawShapeCode.ofShapeCode_reverseBoundary]
  rfl

/-- Concrete polynomial-time TM2 for reversing the boundary of a typed
shape, including arbitrary malformed shapes. -/
theorem reverseBoundary_polytime_rawBacked :
    SymPlGH.Complexity.PolytimeComputable
      rawBackedBitEncoding rawBackedBitEncoding
      reverseBoundary := by
  exact SymPlGH.Complexity.PolytimeComputable.transport_encoding
    (inputMap := RawShapeCode.ofShapeCode)
    (function := reverseBoundary)
    rawBacked_reverseBoundary_input_encode
    rawBacked_reverseBoundary_output_encode
    RawShapeCode.reverseBoundary_polytime

/-- Reversing the boundary has polynomial output size. -/
theorem reverseBoundary_polynomialOutputSize_rawBacked :
    SymPlGH.Complexity.PolynomialOutputSize
      rawBackedBitEncoding rawBackedBitEncoding
      reverseBoundary := by
  exact SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
    (inputMap := RawShapeCode.ofShapeCode)
    (function := reverseBoundary)
    rawBacked_reverseBoundary_input_encode
    rawBacked_reverseBoundary_output_encode
    RawShapeCode.reverseBoundary_polynomialOutputSize

/-- The polynomial-time program reversing the boundary order of a shape code, under the raw-backed
    encoding. -/
noncomputable def reverseBoundaryProgramRawBacked :
    SymPlGH.Complexity.Structured.Program
      ShapeCode ShapeCode
      rawBackedBitEncoding rawBackedBitEncoding where
  run := reverseBoundary
  outputSize := reverseBoundary_polynomialOutputSize_rawBacked
  polytime := reverseBoundary_polytime_rawBacked

end SymPlGH.Diagram.ShapeCode
