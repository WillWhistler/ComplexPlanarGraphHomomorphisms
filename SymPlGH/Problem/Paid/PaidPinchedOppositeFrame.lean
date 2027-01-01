module

public import SymPlGH.Problem.Paid.PaidRatioFirstPinchedAtlas
public import SymPlGH.Problem.DoubleDiamondStationaryFrame
public import SymPlGH.Problem.OppositeDiamondSupportBound
public import SymPlGH.Problem.ConstantDomainSupportClass

/-!
# The strict opposite frame of the paid stationary atlas

A literal diamond uses the issued stationary label. Its support is
the emitted dual code, and its equal-row code is the dual of the
old support. The two component queries select these exact classes
using support interpolation and retain the original oracle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant Matrix SymPlGH.Core
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation PlanarHom.PrescribedDomains
open SymPlGH.MixedRootedClass SymPlGH.Reduction.Exact
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)
private abbrev fieldBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
