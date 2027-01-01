module

public import SymPlGH.Problem.Tied.TiedGridCoordinatePullback
public import SymPlGH.Problem.Paid.PaidGridTieWeights
public import SymPlGH.Problem.GridMomentTiedSpectrum

/-!
# Uniform phase moments from a paid tied grid frame

The modulus probe identifies the frame's tied coordinates.
The rational tests then compare tie weights in the original
physical chart. The active spectrum has just one character,
which gives the uniform moment law on every component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character tensor)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases PlanarHom.HomogeneousSourceOrientation
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r c d b u : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
