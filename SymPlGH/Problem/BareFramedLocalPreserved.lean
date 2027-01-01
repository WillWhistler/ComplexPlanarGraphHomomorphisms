module

public import SymPlGH.Problem.Flat.FlatCoreLocalForward

/-!
# The original bipartite graph in the framed local query

The degree-residue labels, coefficient inclusion and finite gauge
translate the tables but retain the input graph exactly. The
recovery returns the original value with its original basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.Bridge SymPlGH.Reduction.Exact

variable {F L : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData F l r c d)

private abbrev V (E : ExactFieldPresentation) := valueBitEncoding E.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
