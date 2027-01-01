module

public import SymPlGH.Problem.Paid.PaidQuotientPumpSelection
public import SymPlGH.Problem.Paid.PaidQuotientCodeMasks

/-!
# The ratio-first two-code bank from the original native pump

Complete the entering pump to a positive full diagonal, maximize
both scores in the original public oracle, and use the selected
unpowered chord to pay both code masks. The class basis is the
intrinsic numbering of the original block on each shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant Matrix SymPlGH.Core
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
