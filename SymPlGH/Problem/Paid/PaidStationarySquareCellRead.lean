module

public import SymPlGH.Problem.Paid.PaidPinchedOppositeFrame
public import SymPlGH.Problem.Paid.PaidStationarySquareCap
public import SymPlGH.Problem.RestrictedStationaryHadamard
public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Core.Matrix.MatrixClassProjection
/-!
# The paid square cap on the original home component

The exact stationary fibre counts convert the paid opposite cap to
a sum on the same original twin quotients. The two dual partitions
and their representatives come from the selected stationary atlas.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.HomogeneousSourceOrientation
open Matrix
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
