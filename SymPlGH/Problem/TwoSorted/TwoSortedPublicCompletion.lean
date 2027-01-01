module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedCouponReduction
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
public import SymPlGH.Reduction.StructuredFiniteQueryFP

/-!
# The public block and its completed degree moments

The forward map reads the degree residue on each shore. The reverse
map balances the charges and pays the necessary bundles when one
common edge exponent makes the core entrywise constant
and nonzero. Both maps use a fixed answer basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact

variable {F : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d)

local notation "PublicBlock" => D.originalPresentation.symmetricBlockPresentation
local notation "CompletedPalette" => D.normalizedCompletedPalette
local notation "InputBits" => SymPlGH.GHStatement.publicInputBits.toFinEncoding
/-- The bit encoding of completion answers. -/
abbrev completionAnswerBits (F : ExactFieldPresentation) :=
  (numberFieldEncoding F.planarHomBasis).toFinEncoding

local notation "AnswerBits" => completionAnswerBits F

/-- Arbitrary public plane inputs reduce to normalized moment queries
in the literal fixed-field encoding. -/
def publicToNormalizedCompletionFiniteQuery :
    StructuredFiniteQuery InputBits (singleResidueBits CompletedPalette)
      AnswerBits AnswerBits (value PublicBlock) (singleResidueValue CompletedPalette) := by
  let reduction := D.degreeNormalizedCompletionFiniteQuery.comp
    (publicBlockReverseFiniteQuery D.originalPresentation)
  exact reduction.recodeValues (ghPublicAnswerReader F) (ghFieldAnswerToPublic F)
    (ghPublicAnswerReader_run F) (ghFieldAnswerToPublic_run F)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
