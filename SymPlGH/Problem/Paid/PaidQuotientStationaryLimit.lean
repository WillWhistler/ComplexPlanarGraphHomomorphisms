module

public import SymPlGH.Problem.Paid.PaidDiamondStationaryQuery
public import SymPlGH.Problem.Paid.PaidQuotientPumpSelection
public import SymPlGH.Problem.DoubleDiamondInvariants
public import SymPlGH.Problem.Flat.FlatReturnBlockSize
public import SymPlGH.Problem.DoubleDiamondPinching
public import SymPlGH.Problem.OppositeDiamondClassProjector
public import SymPlGH.Core.Matrix.MatrixClassProjection

/-!
# Invariants of the stationary chord in the paid quotient

The limit and its coefficient table use the entry classes returned
by the query construction. The original twin projector bounds that
same limit above and below.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant Matrix Filter SymPlGH.Core
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix BigOperators Topology

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
