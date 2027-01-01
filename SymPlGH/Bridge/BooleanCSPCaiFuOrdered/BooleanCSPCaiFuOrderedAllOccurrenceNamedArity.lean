module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrencePaidProgram

/-!
# Named-signature port certificate for the all-occurrence query

Every selected right row has the fixed named signature's arity.
Consequently one finite list of in-range adjacent sectors is valid
at every occurrence, including repeated occurrences of the same
palette label. This removes a per-input, per-row port premise from
the paid source query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The fixed target signature's arity certifies every selected
original right occurrence. -/
theorem caiFuOrderedAllOccurrence_namedArityBound
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (targetLabel : Fin right.length) (selectedEdges : List ℕ)
    (hedges : ∀ edge ∈ selectedEdges,
      edge + 1 < (right.get targetLabel).arity) :
    ∀ row : Fin (input.arityNormalized right).val.right.length,
      (((input.arityNormalized right).val.right.get row).label =
        targetLabel.val) →
      ∀ edge ∈ selectedEdges,
        edge + 1 <
          ((input.arityNormalized right).val.right.get row).ports.length := by
  intro row hlabel edge hedge
  obtain ⟨hrange, hports⟩ :=
    (input.arityNormalized right).property.rightValid
      ((input.arityNormalized right).val.right.get row)
      (List.get_mem _ row)
  have hindex :
      (⟨((input.arityNormalized right).val.right.get row).label,
        hrange⟩ : Fin right.length) = targetLabel :=
    Fin.ext hlabel
  rw [hindex] at hports
  rw [hports]
  exact hedges edge hedge

end SymPlGH.Bridge
