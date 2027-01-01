module

public import SymPlGH.Problem.Paid.PaidCommonPositiveGridChart
public import SymPlGH.Problem.Tied.TiedBinaryKernel
public import PlanarHom.BooleanMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
# A periodic square cap and a varying sandwich diagonal

The squared diagonal normalization of the strict sandwich keeps
the all-bit period. A positive Ising form with that period is
constant. Removing the invertible sandwich gives a rank-one cap,
whose nonnegative entries are determined by its constant diagonal.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix PlanarHom.Boolean
open scoped BigOperators Classical Matrix

variable {d : ℕ}

end SymPlGH.TwoSorted
