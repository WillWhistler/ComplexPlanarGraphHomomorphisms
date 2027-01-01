module

public import SymPlGH.Core.Checkerboard.CheckerboardHostCorners
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# A white-bigon trace with several ordered straddling passages

The common order starts at the retained left corner. It is
read towards that corner in the left trace and away from the
corner in the right trace. The merged host retains one whole
passage per cut, in that order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

local notation "M" => Matrix I I K

variable [StarRing K]

end SymPlGH.TwoSorted
