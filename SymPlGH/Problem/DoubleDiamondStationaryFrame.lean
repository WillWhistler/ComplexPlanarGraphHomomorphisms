module

public import SymPlGH.Problem.DoubleDiamondInvariants
public import SymPlGH.Problem.DoubleDiamondStochastic

@[expose] public section

attribute [local simp] Function.swap

/-!
# Column ratio eigenlines of a stationary double diamond

The normalized real iteration is the sum of the physical rank-one
pinchings. At a fixed table, the vanishing sum of the squared
off-diagonal blocks forces each visible column ratio to be an
eigenvector. Its eigenvalue is the exact opposite diamond entry
divided by the Hadamard order.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix Filter
open scoped BigOperators Classical Matrix Topology ComplexOrder

variable {q : ℕ}

end SymPlGH.TwoSorted
