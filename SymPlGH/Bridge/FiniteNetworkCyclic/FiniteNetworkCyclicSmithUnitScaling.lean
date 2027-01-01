module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAddition

/-!
# Unit scaling of a fixed cyclic row

Multiplication of one equation by a unit of `ZMod modulus` is a
reversible Smith operation. The numeric representation reduces every
field modulo the fixed modulus. The input row is required to be
canonical because reducing a malformed coefficient could otherwise
change the contract's invalid-system semantics.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- Multiply a sparse numeric equation by a fixed scalar and reduce
each coefficient and its target to a canonical residue. -/
def scaleRow (modulus scalar : ℕ) (row : NumericRow) : NumericRow :=
  (row.1.map fun term =>
      (term.1, scalar * term.2 % modulus),
    scalar * row.2 % modulus)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
