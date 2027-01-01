module

public import SymPlGH.Diagram.CodeLabelledRawBackedEncoding
public import SymPlGH.Diagram.CodeRawBackedBoundaryRotateSize
public import Mathlib.Tactic.Linarith

/-!
# Raw-backed size of dependent labelled boundary rotation

Rotation changes only the shape's boundary order. The dependent vertex-label
family and every label payload remain literally unchanged. This module gives
the resulting labelled code a uniform cubic encoded-output bound, with no
finite-palette or bounded-label assumption.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- Rotate the boundary while retaining every dependent vertex label. -/
def rotateBoundaryDependent
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) :
    LabelledCode SignatureCode where
  shape := code.shape.rotateBoundary
  signatureCode := code.signatureCode

/-- The complete raw-backed labelled encoding grows at most cubically under
cyclic boundary rotation, even for unbounded label encodings. -/
theorem rotateBoundaryDependent_polynomialOutputSize_rawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    SymPlGH.Complexity.PolynomialOutputSize
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding)
      rotateBoundaryDependent := by
  refine ⟨34, 3, ?_⟩
  intro code
  let inputSize :=
    (rawBackedBitEncoding signatureEncoding).size code
  let shapeSize :=
    ShapeCode.rawBackedBitEncoding.size code.shape
  let labelSize :=
    (finitePiBitEncoding
      (fun vertex : Fin code.shape.vertexCount =>
        signatureEncoding (code.shape.arity vertex))).size
          code.signatureCode
  have hshape :=
    ShapeCode.rotateBoundary_size_le_rawBacked code.shape
  have hinput := rawBackedBitEncoding_size signatureEncoding code
  have houtput := rawBackedBitEncoding_size signatureEncoding
    (rotateBoundaryDependent code)
  have hlabels :
      (finitePiBitEncoding
        (fun vertex : Fin (rotateBoundaryDependent code).shape.vertexCount =>
          signatureEncoding
            ((rotateBoundaryDependent code).shape.arity vertex))).size
          (rotateBoundaryDependent code).signatureCode =
        labelSize := by
    rfl
  have hshapeInput : shapeSize ≤ inputSize := by
    dsimp [inputSize, shapeSize] at *
    omega
  have hlabelInput : labelSize ≤ inputSize := by
    dsimp [inputSize, labelSize] at *
    omega
  have hcube :
      (shapeSize + 1) ^ 3 ≤
        (inputSize + 1) ^ 3 := by gcongr
  have hbase :
      inputSize + 1 ≤ (inputSize + 1) ^ 3 := by
    have hone : 1 ≤ inputSize + 1 := by omega
    simpa only [pow_one] using
      Nat.pow_le_pow_right hone (show 1 ≤ 3 by omega)
  rw [hlabels] at houtput
  change (rawBackedBitEncoding signatureEncoding).size
      (rotateBoundaryDependent code) =
    2 * ShapeCode.rawBackedBitEncoding.size code.shape.rotateBoundary +
      1 + labelSize at houtput
  dsimp [inputSize, shapeSize, labelSize] at *
  nlinarith

end SymPlGH.Diagram.LabelledCode
