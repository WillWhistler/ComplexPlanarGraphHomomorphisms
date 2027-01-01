module

public import SymPlGH.Problem.Native.NativeQuotientReturnCompletion
public import SymPlGH.Problem.Native.NativeBilateralCodeMasks
public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel

/-!
# Both opposite quotient masks on one paid language

The selected chord stays at its retained address in the literal
diamond language. The unit level on this shore and the nonzero
support on the other shore are appended to that same oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant Matrix
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colours" => Fin (l+r)

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
