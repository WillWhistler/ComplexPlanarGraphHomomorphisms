module

public import SymPlGH.Problem.Paid.PaidSquareCrossCap
public import SymPlGH.Problem.Paid.PaidQuotientLiteralDiamond

/-!
# Read the square cap on the original stationary return

The centre is the selected label of the paid opposite return. The
common period comes from the original physical phases and the
normalized core. Dividing by its fixed field unit yields the
nonnegative cap without changing the centre support or colour names.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.HomogeneousSourceOrientation
open Matrix SymPlGH.TypedPendant
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
