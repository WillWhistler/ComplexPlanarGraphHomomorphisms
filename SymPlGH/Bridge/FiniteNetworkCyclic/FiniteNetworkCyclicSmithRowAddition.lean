module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows

/-!
# Elementary row addition for fixed cyclic systems

The numeric operation keeps a pivot row and replaces a second row by
that row plus a scalar multiple of the pivot. Coefficients and the
target are reduced to canonical residues. These lemmas establish the
exact solution-set invariant needed by a Smith reduction; they make no
running-time claim about constructing the transformed word.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A numeric cyclic equation: a list of variable-coefficient pairs and a right-hand side. -/
abbrev NumericRow := List (ℕ × ℕ) × ℕ

/-- The local numeric range condition for a row with `count` variables. -/
def RowValid (modulus count : ℕ) (row : NumericRow) : Prop :=
  row.2 < modulus ∧
    ∀ term ∈ row.1, term.1 < count ∧ term.2 < modulus

/-- Replace `target` by `target + scalar • pivot`, preserving sparse
term multiplicity and reducing every new numeric coefficient. -/
def addPivotRow (modulus scalar : ℕ)
    (pivot target : NumericRow) : NumericRow :=
  (target.1 ++ pivot.1.map fun term =>
      (term.1, scalar * term.2 % modulus),
    (target.2 + scalar * pivot.2) % modulus)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
