module

public import SymPlGH.Problem.ProductPendantReduction
public import SymPlGH.Problem.ProductPendantTemplate
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedNormalization
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicCompletion
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Paying the finite product palette at the public block

The rooted word reduction and the normalized coupon completion use
the original algebraic field. The composition restores the exact
public value word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "VBits" => valueBitEncoding F.toValueCodecPresentation
local notation "ProductPalette" H =>
  productOneTableResiduePalette D.normalizedCompletedPresentation D.normalizedCompletedPalette H

end SymPlGH.TwoSorted.TwinPhaseCompletionData
