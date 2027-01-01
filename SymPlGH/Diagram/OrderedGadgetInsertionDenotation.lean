module

public import SymPlGH.Diagram.OrderedGadgetInsertion
public import SymPlGH.Diagram.CodeGlueFoldDenotation
public import SymPlGH.Diagram.CodeOrientedSubstitutionSignature
public import SymPlGH.Diagram.CodeBoundaryRelabelDenotation
public import SymPlGH.Diagram.CodeVertexExcisionEvaluation

/-!
# Value of oriented typed-gadget insertion

The typed insertion uses the same transported signatures as code-level
reversed-boundary substitution. Its value is the ordered contraction of the
prepared tensor, including the free-circle cases in the interface fold.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The typed host tensor is the contraction of its numeric vertex cut with
the removed vertex's ordered signature. -/
theorem evaluate_eq_sum_exciseVertex [CommSemiring R] {n : ℕ}
    (host : OrderedGadget R domainCardinality n)
    (removed : Fin host.shape.vertexCount)
    (assignment : Fin n → Domain domainCardinality) :
    host.evaluate assignment =
      ∑ ports : Assignment domainCardinality (host.shape.arity removed),
        host.signature removed ports *
          ((host.shape.exciseVertex host.wellFormed removed).denote
            (host.shape.exciseVertex_wellFormed host.wellFormed removed)
            (ShapeCode.exciseVertexSignature
              host.shape host.wellFormed host.signature removed)).evaluate
              (Fin.append (assignment ∘ host.boundaryEquiv) ports) := by
  exact ShapeCode.evaluate_eq_sum_denote_exciseVertex
    host.shape host.wellFormed host.signature removed
    (assignment ∘ host.boundaryEquiv)

end SymPlGH.Diagram.OrderedGadget
