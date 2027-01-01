module

public import SymPlGH.Problem.Paid.PaidReturnFineEquality

/-!
# The maximum-level matching of a positive product grid

Each coordinate has a unique maximizing bit difference. A fixed
normalization makes these maxima the unit level. The placed binary
interpolation preserves all companion labels in the same payment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Classical BigOperators Matrix

private abbrev Cube := PlanarHom.Boolean.Cube

namespace TwinPhaseCompletionData

open PlanarHom.Complexity.MixedCode

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

local notation "Dom" => crossDomains l r

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
