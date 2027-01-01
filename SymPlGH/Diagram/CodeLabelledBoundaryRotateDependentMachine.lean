module

public import SymPlGH.Diagram.CodeLabelledBoundaryRotateDependentSize
public import SymPlGH.Diagram.CodeLabelledWordEncoding
public import SymPlGH.Diagram.CodeRawBackedBoundaryRotateMachine
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard-machine boundary rotation with dependent vertex labels

The shape machine rotates the external boundary while an opaque framed list
retains all encoded vertex labels. Since rotation leaves every vertex arity
unchanged, the word-level output is exactly the native dependent labelled
code output under its raw-backed encoding.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The flat word of a rotated code is the rotated shape with the same labels. -/
theorem wordFlat_rotateBoundaryDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    wordFlat signatureEncoding (rotateBoundaryDependent code) =
      (code.shape.rotateBoundary,
        encodedWords signatureEncoding code) := by
  rfl

noncomputable def wordRotateProgram :
    Program
      (ShapeCode × List (List Bool))
      (ShapeCode × List (List Bool))
      wordFlatEncoding wordFlatEncoding :=
  ShapeCode.rotateBoundaryProgramRawBacked.mapFirst
    (listBitEncoding bitstringEncoding)

/-- Standard polynomial-time TM2 for dependent labelled-code rotation,
uniform in the arity-indexed label family and encoders. -/
noncomputable def rotateBoundaryDependentProgramRawBacked
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity)) :
    Program
      (LabelledCode SignatureCode)
      (LabelledCode SignatureCode)
      (rawBackedBitEncoding signatureEncoding)
      (rawBackedBitEncoding signatureEncoding) where
  run := rotateBoundaryDependent
  outputSize :=
    rotateBoundaryDependent_polynomialOutputSize_rawBacked
      signatureEncoding
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := wordFlat signatureEncoding)
      (function := rotateBoundaryDependent)
      (raw := wordRotateProgram.polytime)
    · intro code
      exact rawBacked_encode_eq_wordFlat signatureEncoding code
    · intro code
      change wordFlatEncoding.encode
        (code.shape.rotateBoundary,
          encodedWords signatureEncoding code) = _
      rw [← wordFlat_rotateBoundaryDependent]
      exact rawBacked_encode_eq_wordFlat signatureEncoding _

end SymPlGH.Diagram.LabelledCode
