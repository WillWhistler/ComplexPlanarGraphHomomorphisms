module

public import SymPlGH.Problem.DoubleDiamondRangeLimit

@[expose] public section

attribute [local simp] Function.swap

/-!
# Trace and row sums under double diamonds

The first diamond reads the trace in each row sum and the total
entry sum on the diagonal. The normalized double diamond therefore
retains the trace and a common row sum, including at the limit.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix Filter
open scoped Classical Matrix Topology BigOperators

variable {q : ℕ}

end SymPlGH.TwoSorted
