module

public import SymPlGH.Problem.Paid.PaidSameShorePublicQuery
public import SymPlGH.Problem.Paid.PaidNeutralReturnReadouts
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicFiniteQueryHardnessTransfer
public import Mathlib.Algebra.BigOperators.Ring.Nat
/-!
# A paid full-diagonal pump on an odd shore is hard

The typed row and diagonal caps force the uniform data required by
the public nonnegative classification. Its parity consequence
excludes the odd-order full-diagonal pump under nonhardness.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r c d b u n : ℕ}
variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.TwinPhaseCompletionData
