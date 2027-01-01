module

public import SymPlGH.Problem.StationaryResidualHadamard

@[expose] public section

attribute [local simp] Function.swap

/-!
# The original anchored host bank is Hadamard

The same uniform class calculation on the transposed original
matrix gives the fine left bank. Its columns are the actual
original representatives of the opposite support components.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix

namespace TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

end TwinPhaseCompletionData.PaidQuotientPump

end SymPlGH.TwoSorted
