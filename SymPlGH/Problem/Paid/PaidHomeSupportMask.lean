module

public import SymPlGH.Problem.Paid.PaidActualGridGadget
public import SymPlGH.Problem.Paid.PaidBinarySupport
public import SymPlGH.Problem.Actual.ActualBinaryProjectivePowers

/-!
# Mask a paid cap by the home component support

An existing same-shore label can be used in parallel with the
support of the retained home chord. This is an actual planar
two-terminal composition in one shared typed language.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases
open PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open SymPlGH.TypedPendant Matrix
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} {tag : Fin 2}
variable {D : TwinPhaseCompletionData F l r c d}
variable {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K}

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidNativeSchurBinary
