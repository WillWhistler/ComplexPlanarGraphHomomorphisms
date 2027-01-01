module

public import SymPlGH.Problem.CSPEncoding

/-!
# Canonical distinct-variable scope of one public CSP constraint

The public constraint stores an ordered list of variable IDs and may
repeat an ID. Deduplicating that list gives one wire per used variable.
Every original occurrence has a computable position in the distinct
list. The exact table identity below separates this numeric operation
from the physical diagonal-identification construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

/-- The original occurrence's variable ID, typed by the same public
range certificate. -/
def RawConstraint.occurrenceVariable
    (item : RawConstraint) (variableCount : ℕ)
    (hbound : ∀ value ∈ item.scope, value < variableCount)
    (port : Fin item.scope.length) : Fin variableCount :=
  ⟨item.scope.get port, hbound _ (List.get_mem item.scope port)⟩

end SymPlGH.Problem.CSP
