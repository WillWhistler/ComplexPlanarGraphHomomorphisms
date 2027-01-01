module

public import SymPlGH.Problem.Paid.PaidRationalGridMatching
public import SymPlGH.Problem.Paid.PaidOrderedCrossProduct

/-!
# The masked block paid at the public oracle

The two placed labels of each edge are the original cross
interaction and its rational grid matching. The ordered-word
query uses both labels and returns the exact public value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.HomogeneousSourceOrientation
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact SymPlGH.Bridge
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F l r q q}
variable (G : D.DressedCoreGridFrame)
local notation "Dom" => crossDomains l r
private abbrev ValueBits (F : ExactFieldPresentation) := valueBitEncoding F.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
