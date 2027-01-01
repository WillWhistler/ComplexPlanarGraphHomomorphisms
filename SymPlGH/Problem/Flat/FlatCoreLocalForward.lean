module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductForwardFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedSingleCoefficientFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicCompletion
public import SymPlGH.Problem.Local.LocalPeriodCorrection

/-!
# Public queries to the local framed palette

The public block first reads its normalized degree moments. Their
coefficient inclusion and the forward gauge translate each legal
mark. The resulting framed word is also locally legal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.Bridge SymPlGH.Reduction.Exact

variable {F L : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d)

private abbrev ValueBits (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
