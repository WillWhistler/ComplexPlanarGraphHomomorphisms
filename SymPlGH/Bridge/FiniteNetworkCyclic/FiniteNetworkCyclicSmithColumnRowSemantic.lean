module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnVectorEquiv
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows

/-!
# Sparse row semantics for cyclic column addition

The row operation retains every original sparse term and appends one
target-column term per original term. Only terms at the source column
get a nonzero appended coefficient. This fixed-size-per-term form
supports a framed source-paid printer and preserves repeated terms.
The transformed row at a new vector equals the old row at the forward
column shear.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- Numeric sparse terms after adding `scalar` times the source
column to the target column. Each input frame accounts for exactly
one appended frame. -/
def addColumnTerms (modulus scalar source target : ℕ)
    (terms : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  terms ++ terms.map (fun term =>
    (target, if term.1 = source then
      scalar * term.2 % modulus else 0))

/-- Adding a column doubles the number of terms. -/
@[simp] theorem addColumnTerms_length
    (modulus scalar source target : ℕ)
    (terms : List (ℕ × ℕ)) :
    (addColumnTerms modulus scalar source target terms).length =
      2 * terms.length := by
  simp [addColumnTerms]
  omega

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
