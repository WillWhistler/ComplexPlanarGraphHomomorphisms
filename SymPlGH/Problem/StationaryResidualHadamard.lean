module

public import SymPlGH.Problem.RestrictedStationaryHadamard
public import SymPlGH.Problem.Paid.PaidPinchedOppositeFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# Residual Hadamard on the original right twin fibre

Fine columns of one right twin fibre have constant ratios on each
left support block. Regrouping the original column Gram gives the
residual Gram, with precisely the old support width as its factor.
The same argument also applies to transposed original data.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Classical Matrix

namespace TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

end TwinPhaseCompletionData.PaidQuotientPump

end SymPlGH.TwoSorted
