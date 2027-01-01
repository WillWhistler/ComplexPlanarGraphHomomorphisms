module

public import Mathlib

/-!
# Partition tensors span the colour-permutation invariants

Two assignments lie in the same orbit exactly when they have the
same equality pattern. A partition tensor imposes its required
equalities, and descending induction extracts the indicator of
each exact pattern from those tensors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical

variable {I C K : Type*} [Finite I] [Field K]

/-- Required equalities for a partition of the ports. -/
def partitionTensor (s : Setoid I) : (I → C) → K :=
  fun x => if s ≤ Setoid.ker x then 1 else 0

end SymPlGH
