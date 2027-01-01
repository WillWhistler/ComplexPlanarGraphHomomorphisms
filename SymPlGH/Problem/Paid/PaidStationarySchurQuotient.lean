module

public import SymPlGH.Problem.ChargedPhysicalSandwichValue
public import SymPlGH.Problem.Paid.PaidQuotientDiamond
public import SymPlGH.Problem.Odd.OddStarHadamard
public import SymPlGH.Problem.Paid.PaidSameShorePublicQuery
public import SymPlGH.Problem.ClassIncidenceGrid

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exact quotient of the paid charged Schur reader

The quotient uses the original row and column numberings. The
conjugate mark is recovered up to a scalar in the original field.
The two fibre counts and all powers of the old edge scale are
removed by a fixed interpolation in that field.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedIncidence SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open Matrix
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q b u : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
