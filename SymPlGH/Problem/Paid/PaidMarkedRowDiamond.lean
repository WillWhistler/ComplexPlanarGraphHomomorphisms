module

public import SymPlGH.Problem.Paid.PaidQuotientDiamond
public import SymPlGH.Problem.Paid.PaidPlacedUnitLevel
public import SymPlGH.Problem.Paid.PaidStationarySchurQuotient

@[expose] public section

attribute [local simp] Function.swap

/-!
# An exact row diamond in a paid marked palette

The original cross interaction is used at current one. The column
return is kept as a paid chord and all earlier marks remain available.
The four arm bundles use one common phase period and their exact-field
multiplicity is removed by the fixed binary scaling query.
-/

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open Matrix
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r q b u : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
