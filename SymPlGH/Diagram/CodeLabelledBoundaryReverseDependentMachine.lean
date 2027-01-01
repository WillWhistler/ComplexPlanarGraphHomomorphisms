module

public import SymPlGH.Diagram.CodeLabelledWordEncoding
public import SymPlGH.Diagram.CodeLabelledBoundaryReverseMachine
public import SymPlGH.Diagram.CodeRawBackedBoundaryReverse
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Boundary reversal with arity-dependent vertex labels

Boundary reversal changes no internal arity. The shape TM2 can
therefore retain every label's encoded payload as an opaque framed word.
Exact serialization equality transports the resulting finite machine to
the native dependent labelled-code encoding.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Reverse the ordered external boundary, retaining every dependent
vertex label. -/
def reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) :
    LabelledCode SignatureCode where
  shape := code.shape.reverseBoundary
  signatureCode := code.signatureCode

private theorem ext_of_shape_signature
    {SignatureCode : ℕ → Type}
    {first second : LabelledCode SignatureCode}
    (hshape : first.shape = second.shape)
    (hsignature : HEq first.signatureCode second.signatureCode) :
    first = second := by
  cases first with
  | mk firstShape firstSignature =>
    cases second with
    | mk secondShape secondSignature =>
      cases hshape
      cases hsignature
      rfl

/-- Two complete boundary reversals recover the original dependent-labelled
code, including all vertex signatures. -/
@[simp] theorem reverseBoundaryDependent_reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode) :
    reverseBoundaryDependent (reverseBoundaryDependent code) = code := by
  apply ext_of_shape_signature
  · exact ShapeCode.reverseBoundary_reverseBoundary code.shape
  · rfl

/-- Reversing the boundary keeps a labelled code well formed. -/
theorem reverseBoundaryDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed) :
    (reverseBoundaryDependent code).shape.WellFormed :=
  code.shape.reverseBoundary_wellFormed hwell

/-- Opaque-word conversion commutes with reversing the boundary order. -/
theorem codeWords_reverseBoundaryDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (code : LabelledCode SignatureCode) :
    codeWords signatureEncoding (reverseBoundaryDependent code) =
      reverseBoundaryConstant (codeWords signatureEncoding code) := by
  rfl

end SymPlGH.Diagram.LabelledCode
