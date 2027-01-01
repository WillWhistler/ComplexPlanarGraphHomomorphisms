module

public import SymPlGH.Diagram.CodeRawBackedBoundaryRotateSize
public import SymPlGH.Diagram.RawBoundaryRotateMachine

/-!
# Typed boundary rotation under the raw-backed shape encoding

Raw serialization commutes exactly with dependent `ShapeCode.rotateBoundary`.
The complete raw-record TM2 therefore computes the typed operation on the
same input and output bytes.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Standard polynomial-time TM2 for dependent shape rotation under its
raw-backed encoding. -/
theorem rotateBoundary_polytime_rawBacked :
    SymPlGH.Complexity.PolytimeComputable
      rawBackedBitEncoding rawBackedBitEncoding
      rotateBoundary := by
  exact SymPlGH.Complexity.PolytimeComputable.transport_encoding
    (inputMap := RawShapeCode.ofShapeCode)
    (function := rotateBoundary)
    rawBacked_rotateBoundary_input_encode
    rawBacked_rotateBoundary_output_encode
    RawShapeCode.rotateBoundary_polytime

/-- Proof-carrying typed shape rotation program. -/
noncomputable def rotateBoundaryProgramRawBacked :
    SymPlGH.Complexity.Structured.Program
      ShapeCode ShapeCode
      rawBackedBitEncoding rawBackedBitEncoding where
  run := rotateBoundary
  outputSize := rotateBoundary_polynomialOutputSize_rawBacked
  polytime := rotateBoundary_polytime_rawBacked

end SymPlGH.Diagram.ShapeCode
