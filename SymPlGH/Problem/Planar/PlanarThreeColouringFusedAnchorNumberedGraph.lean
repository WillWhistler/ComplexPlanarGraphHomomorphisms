module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringGraph
public import SymPlGH.Problem.Planar.PlanarThreeColouringFusedAnchorGraph

/-!
# The fused-anchor reduction as a public numbered graph

The local 34-dart clause relation and its full formula count are
packaged as one unrestricted finite edge-list graph. This is the
actual source graph for the later planarization; the theorem here
does not grant a planar embedding to it.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open scoped Classical

/-- The fused-anchor graph of a formula as a numbered graph. -/
def fusedAnchorNumberedGraph
    (formula : PositiveOneInThreeCNF) :
    NumberedThreeColouringGraph where
  vertexCount := fusedAnchorNumericVertexCount formula
  edges := fusedAnchorNumericEdges formula

/-- The fused-anchor graph has three anchor vertices, one vertex per variable and five vertices per
    clause. -/
@[simp] theorem fusedAnchorNumberedGraph_vertexCount
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).vertexCount =
      3 + (formula.varCount + formula.clauses.length * 5) := rfl

/-- The fused-anchor graph has three plus one per variable plus seventeen per clause edges. -/
@[simp] theorem fusedAnchorNumberedGraph_edgeCount
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).edges.length =
      3 + formula.varCount + 17 * formula.clauses.length :=
  fusedAnchorNumericEdges_length formula

/-- The fused-anchor graph is loopless. -/
theorem fusedAnchorNumberedGraph_loopless
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).Loopless :=
  fusedAnchorNumericEdges_loopless formula

/-- Every proper colouring of the complete graph word corresponds to
one global colour frame and one satisfying numbered assignment.
Repeated clause variables and unused variables are included. -/
theorem fusedAnchorNumberedGraph_count
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).count =
      6 * formula.count := by
  classical
  calc
    (fusedAnchorNumberedGraph formula).count =
        fusedAnchorNumericColouringCount formula := by
      unfold NumberedThreeColouringGraph.count
        fusedAnchorNumericColouringCount
      rw [Fintype.card_subtype, Finset.card_filter]
      rfl
    _ = 6 * formula.count :=
      fusedAnchorNumericColouringCount_eq_six_mul formula

end SymPlGH.Problem
