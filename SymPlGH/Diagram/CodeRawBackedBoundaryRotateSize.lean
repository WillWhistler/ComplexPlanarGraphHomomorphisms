module

public import SymPlGH.Diagram.CodeRawBackedEncoding
public import SymPlGH.Diagram.RawBoundaryRotate
public import SymPlGH.Diagram.RawBoundaryRotateSize
public import Mathlib.Tactic.Linarith

/-!
# Raw-backed output size of typed cyclic boundary rotation

The total raw rotation agrees exactly with dependent shape serialization.
Transporting its malformed-input-safe cubic bound gives a size certificate
under the typed shape's native raw-backed encoding. The standard-machine
certificate is in `CodeRawBackedBoundaryRotateMachine`.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- The raw shape code of `code` has the same bit encoding as `code` under the raw-backed encoding. -/
theorem rawBacked_rotateBoundary_input_encode (code : ShapeCode) :
    RawShapeCode.bitEncoding.encode (RawShapeCode.ofShapeCode code) =
      rawBackedBitEncoding.encode code :=
  rfl

/-- Rotating the boundary of the raw shape code of `code` gives the same bit encoding as rotating
    `code` and encoding it raw-backed. -/
theorem rawBacked_rotateBoundary_output_encode (code : ShapeCode) :
    RawShapeCode.bitEncoding.encode
        (RawShapeCode.ofShapeCode code).rotateBoundary =
      rawBackedBitEncoding.encode code.rotateBoundary := by
  rw [← RawShapeCode.ofShapeCode_rotateBoundary]
  rfl

/-- Explicit cubic bound used when unchanged label payloads are paired with
the rotated shape. -/
theorem rotateBoundary_size_le_rawBacked (code : ShapeCode) :
    rawBackedBitEncoding.size code.rotateBoundary ≤
      16 * (rawBackedBitEncoding.size code + 1) ^ 3 := by
  let raw := RawShapeCode.ofShapeCode code
  have hraw := RawShapeCode.rotateBoundary_bitSize_le raw
  have hcubic :
      2 *
          (RawShapeCode.bitEncoding.size raw *
            (2 *
                (RawShapeCode.bitEncoding.size raw *
                    (2 * RawShapeCode.bitEncoding.size raw + 4) +
                  1) +
              1) +
          1) ≤
        16 * (RawShapeCode.bitEncoding.size raw + 1) ^ 3 := by
    nlinarith
  change RawShapeCode.bitEncoding.size
      (RawShapeCode.ofShapeCode code.rotateBoundary) ≤
    16 *
      (RawShapeCode.bitEncoding.size (RawShapeCode.ofShapeCode code) + 1) ^ 3
  rw [RawShapeCode.ofShapeCode_rotateBoundary]
  exact hraw.trans hcubic

/-- Cyclic boundary rotation has cubic output size in the complete
raw-backed typed-shape encoding. -/
theorem rotateBoundary_polynomialOutputSize_rawBacked :
    SymPlGH.Complexity.PolynomialOutputSize
      rawBackedBitEncoding rawBackedBitEncoding
      rotateBoundary := by
  exact SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
    (inputMap := RawShapeCode.ofShapeCode)
    (function := rotateBoundary)
    rawBacked_rotateBoundary_input_encode
    rawBacked_rotateBoundary_output_encode
    RawShapeCode.rotateBoundary_polynomialOutputSize

end SymPlGH.Diagram.ShapeCode
