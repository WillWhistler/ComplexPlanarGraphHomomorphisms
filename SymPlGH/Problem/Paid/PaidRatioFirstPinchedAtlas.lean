module

public import SymPlGH.Problem.Paid.PaidQuotientStationaryLimit
public import SymPlGH.Problem.Paid.PaidRatioFirstCodeBank

/-!
# The first component charts of the paid pinched atlas

The stationary chord uses the selected bank and its original colour
numbers. Rank and ratio maximality retain exactly the original support
and twin codes when the stationary table is given strict Ising
coordinates on its support components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant Matrix Filter SymPlGH.Core
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix Topology

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

namespace PaidQuotientPump

variable {D} {tag : Fin 2}

end PaidQuotientPump

end SymPlGH.TwoSorted.TwinPhaseCompletionData
