module

public import SymPlGH.Problem.Dressed.DressedComponentTensor
public import SymPlGH.Problem.Positive.PositiveGridMatching
public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel

/-!
# A paid matching from the rational Laurent grid

Distinct rational primes separate every active exponent.
The exact saturated-relation query pays that positive table.
Its maximum level then pays a matching of the two grid sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable (G : D.DressedCoreGridFrame)
local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
