module

public import SymPlGH.Problem.Paid.PaidStationarySquareCellRead
public import SymPlGH.Problem.Paid.PaidHomeSupportMask

/-!
# The home chord and its square cap in one paid component palette

The return's append map locates the original home chord on the
same ledger as the selected cap. A literal support factor removes
off-component couplings. The counted component query uses both
labels, preserving the chord's original twin coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant SymPlGH.MixedRootedClass
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases SymPlGH.Reduction.Exact
open Matrix
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
