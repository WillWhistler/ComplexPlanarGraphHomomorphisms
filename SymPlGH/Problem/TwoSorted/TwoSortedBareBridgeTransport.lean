module

public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardAll
public import SymPlGH.Problem.Bipartite.BipartitePublicReverseAll
public import SymPlGH.Problem.AmplitudeRegularizedQuery
public import SymPlGH.Problem.AdaptivePublicInputParser
public import SymPlGH.Problem.AdaptivePublicAnswerWriter
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues

/-!
# Transport a sorted-block reduction to public planar GH

The two costed public/sorted compilers compose with any supplied
costed bare-block reduction. This exposes the exact resource needed
from a gadget or effective-adjoinability construction on a rectangular
block, while retaining disconnected inputs and isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open scoped Classical

/-- A rectangular block with no marked unary fields. -/
def unmarkedPresentation
    {leftColours rightColours : ℕ}
    (field : ExactFieldPresentation)
    (block : Fin leftColours → Fin rightColours → field.K) :
    Presentation leftColours rightColours where
  field := field
  block := block
  leftFields := []
  rightFields := []

end SymPlGH.TwoSorted
