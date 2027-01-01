module

public import SymPlGH.Diagram.CodeLabelledOrientedInsertionDependentContraction
public import SymPlGH.Diagram.OrderedGadgetInsertionSum

/-!
# Decoding a dependent-labelled code as an ordered gadget

The typed gadget algebra carries actual vertex tensors, while the machine
layer carries arity-dependent encoded labels. This bridge decodes the latter
with one arity-indexed interpretation and compares the two insertion laws.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- A well-formed dependent-labelled code as a typed ordered gadget on
its exact numeric boundary. -/
def decodedOrderedGadgetDependent
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n) :
    OrderedGadget R domainCardinality code.shape.boundaryCount where
  shape := code.shape
  boundaryCount_eq := rfl
  wellFormed := hwell
  signature := fun vertex =>
    decodeSignature (code.shape.arity vertex)
      (code.signatureCode vertex)

/-- Decoding the vertex labels does not change the open tensor value. -/
theorem evaluate_decodedOrderedGadgetDependent
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    [CommSemiring R]
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n)
    (assignment : Fin code.shape.boundaryCount → Domain domainCardinality) :
    (decodedOrderedGadgetDependent code hwell decodeSignature).evaluate assignment =
      (code.denote hwell decodeSignature).evaluate assignment := by
  rfl

/-- The selected gadget interpreted at the host vertex's ordered arity. -/
def decodedInsertionGadgetDependent
    {R : Type} {SignatureCode : ℕ → Type} {domainCardinality : ℕ}
    (input : ValidOrientedInsertionInputDependent SignatureCode)
    (decodeSignature :
      (n : ℕ) → SignatureCode n → Signature R domainCardinality n) :
    OrderedGadget R domainCardinality
      (input.host.shape.arity input.removed) where
  shape := input.gadget.shape
  boundaryCount_eq := input.interfaceEq
  wellFormed := input.gadgetWellFormed
  signature := fun vertex =>
    decodeSignature (input.gadget.shape.arity vertex)
      (input.gadget.signatureCode vertex)

end SymPlGH.Diagram.LabelledCode
