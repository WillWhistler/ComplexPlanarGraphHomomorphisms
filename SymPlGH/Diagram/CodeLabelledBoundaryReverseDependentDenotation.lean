module

public import SymPlGH.Diagram.CodeLabelledBoundaryReverseDependentMachine
public import SymPlGH.Diagram.CodeBoundaryRelabelDenotation

/-!
# Tensor value of dependent-labelled boundary reversal

Boundary reversal changes only the order of external tensor positions;
every arity-dependent internal label stays at the same vertex.
-/

@[expose] public section

namespace SymPlGH.Diagram.LabelledCode

/-- Reversing the boundary of a dependent-labelled code reverses the
external tensor inputs and retains the internal signature assignment. -/
theorem evaluate_denote_reverseBoundaryDependent
    {R : Type} {domainCardinality : ℕ}
    {SignatureCode : ℕ → Type}
    [CommSemiring R]
    (code : LabelledCode SignatureCode)
    (hwell : code.shape.WellFormed)
    (decodeSignature :
      (n : ℕ) → SignatureCode n →
        Signature R domainCardinality n)
    (assignment :
      Fin code.shape.boundaryCount → Domain domainCardinality) :
    ((reverseBoundaryDependent code).denote
      (reverseBoundaryDependent_wellFormed code hwell)
      decodeSignature).evaluate assignment =
      (code.denote hwell decodeSignature).evaluate
        (assignment ∘ Fin.revPerm) := by
  exact ShapeCode.evaluate_denote_reverseBoundary
    code.shape hwell
    (fun vertex =>
      decodeSignature
        (code.shape.arity vertex) (code.signatureCode vertex))
    assignment

end SymPlGH.Diagram.LabelledCode
