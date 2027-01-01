module

public import SymPlGH.Diagram.CodeLabelledWordEncoding
public import SymPlGH.Diagram.CodeLabelledGlueFoldMachine

/-!
# Interface gluing with arity-dependent vertex labels

The complete fold removes paired boundary flags but preserves all vertex
indices and arities. Its finite two-tape shape machine can therefore carry
the existing framed label words without inspecting or decoding them.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

-- The input encoder decodes a nested dependent table and a certified shape.

/-- A certified interface shape with one arity-dependent label per vertex. -/
structure ValidInterfaceGlueInputDependent
    (SignatureCode : ℕ → Type) where
  shapeInput : ShapeCode.ValidInterfaceGlueInput
  signatureCode :
    (vertex : Fin shapeInput.input.code.vertexCount) →
      SignatureCode (shapeInput.input.code.arity vertex)

/-- Treat the dependent labels as already-encoded opaque words. -/
def ValidInterfaceGlueInputDependent.codeWords
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    ValidInterfaceGlueInput (List Bool) where
  shapeInput := input.shapeInput
  signatureCode vertex :=
    (signatureEncoding
      (input.shapeInput.input.code.arity vertex)).encode
        (input.signatureCode vertex)

/-- Close the complete interface and retain each dependent vertex label. -/
def glueInterfaceDependent
    {SignatureCode : ℕ → Type}
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    LabelledCode SignatureCode where
  shape := input.shapeInput.input.glueInterface
  signatureCode := fun vertex =>
    cast (congrArg SignatureCode
      (input.shapeInput.input.glueInterface_arity vertex).symm)
      (input.signatureCode
        (Fin.cast
          input.shapeInput.input.glueInterface_vertexCount vertex))

/-- Gluing along an interface gives a well-formed labelled code. -/
theorem glueInterfaceDependent_wellFormed
    {SignatureCode : ℕ → Type}
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    (glueInterfaceDependent input).shape.WellFormed :=
  input.shapeInput.input.glueInterface_wellFormed

private theorem encode_cast
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (label : SignatureCode sourceArity) :
    (signatureEncoding targetArity).encode
      (cast (congrArg SignatureCode harity.symm) label) =
        (signatureEncoding sourceArity).encode label := by
  cases harity
  rfl

/-- Encoding labels as opaque words commutes with the complete fold. -/
theorem codeWords_glueInterfaceDependent
    {SignatureCode : ℕ → Type}
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (SignatureCode arity))
    (input : ValidInterfaceGlueInputDependent SignatureCode) :
    LabelledCode.codeWords signatureEncoding
        (glueInterfaceDependent input) =
      glueInterfaceConstant (input.codeWords signatureEncoding) := by
  simp only [LabelledCode.codeWords, glueInterfaceDependent,
    glueInterfaceConstant, LabelledCode.mk.injEq]
  constructor
  · trivial
  · apply heq_of_eq
    funext vertex
    exact encode_cast signatureEncoding
      (input.shapeInput.input.glueInterface_arity vertex)
      (input.signatureCode
        (Fin.cast
          input.shapeInput.input.glueInterface_vertexCount vertex))

end SymPlGH.Diagram.LabelledCode
