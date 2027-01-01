module

public import SymPlGH.Diagram.CodeLabelledDisjointUnionMachine
public import SymPlGH.Diagram.CodeRawBackedBoundaryReverse

/-!
# Polynomial-time boundary reversal with fixed-type vertex labels

Boundary reversal changes only the ordered boundary flags. Its finite shape
machine can therefore carry the complete framed vertex-label list unchanged,
with exact input and output bits under the raw-backed labelled encoding.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Reverse the external boundary without changing vertices or their labels. -/
def reverseBoundaryConstant {α : Type}
    (code : LabelledCode (fun _ => α)) :
    LabelledCode (fun _ => α) where
  shape := code.shape.reverseBoundary
  signatureCode := code.signatureCode

noncomputable def flatReverseBoundaryProgram {α : Type}
    (encoding : BitEncoding α) :
    Program (ShapeCode × List α) (ShapeCode × List α)
      (flatEncoding encoding) (flatEncoding encoding) :=
  ShapeCode.reverseBoundaryProgramRawBacked.mapFirst
    (listBitEncoding encoding)

/-- A finite standard two-tape polynomial-time machine for complete
labelled boundary reversal under the raw-backed encoding. -/
noncomputable def reverseBoundaryConstantProgramRawBacked {α : Type}
    (encoding : BitEncoding α) :
    Program
      (LabelledCode (fun _ => α))
      (LabelledCode (fun _ => α))
      (rawBackedBitEncoding (fun _ => encoding))
      (rawBackedBitEncoding (fun _ => encoding)) where
  run := reverseBoundaryConstant
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := flat α)
      (function := reverseBoundaryConstant)
      (raw := (flatReverseBoundaryProgram encoding).outputSize)
    · intro code
      exact rawBacked_encode_eq_flat encoding code
    · intro code
      change (flatEncoding encoding).encode
          (code.shape.reverseBoundary,
            List.ofFn code.signatureCode) = _
      exact rawBacked_encode_eq_flat encoding
        (reverseBoundaryConstant code)
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := flat α)
      (function := reverseBoundaryConstant)
      (raw := (flatReverseBoundaryProgram encoding).polytime)
    · intro code
      exact rawBacked_encode_eq_flat encoding code
    · intro code
      change (flatEncoding encoding).encode
          (code.shape.reverseBoundary,
            List.ofFn code.signatureCode) = _
      exact rawBacked_encode_eq_flat encoding
        (reverseBoundaryConstant code)

end SymPlGH.Diagram.LabelledCode
