module

public import SymPlGH.Problem.IsolateWeightTransfer
public import SymPlGH.Statement.ConnectedBipartiteSides

/-!
# Connected support-block sums with vertex-local weights

On a connected multigraph, a nonzero edge product forces every colour
in an assignment into the same zero-crossing block. Vertex weights may
depend on the vertex itself, so the result applies to incidence-degree
moments. A designated root makes the nonempty-graph resource explicit.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators

/-- A nonzero product of edge interactions cannot cross a block with
zero cross entries. The direction of an edge is immaterial. -/
theorem vertexWeighted_edgeProduct_forces_block
    {V E C B K : Type}
    [Fintype E] [Field K]
    (graph : MultiGraph V E)
    (interaction : C → C → K)
    (block : C → B)
    (hzero : ∀ i j, block i ≠ block j → interaction i j = 0)
    (assignment : V → C)
    (hedges : (∏ edge : E,
      interaction (assignment (graph.src edge))
        (assignment (graph.dst edge))) ≠ 0)
    (root vertex : V)
    (hreach : Relation.ReflTransGen graph.EdgeStep root vertex) :
    block (assignment root) = block (assignment vertex) := by
  have hedge (edge : E) :
      block (assignment (graph.src edge)) =
        block (assignment (graph.dst edge)) := by
    by_contra hne
    have hz := hzero _ _ hne
    exact hedges (Finset.prod_eq_zero (Finset.mem_univ edge) hz)
  induction hreach with
  | refl => rfl
  | @tail u v _ hadj ih =>
    rcases hadj with ⟨edge, hforward | hbackward⟩
    · exact ih.trans (by simpa only [hforward.1, hforward.2] using hedge edge)
    · exact ih.trans (by simpa only [hbackward.1, hbackward.2]
        using (hedge edge).symm)

end SymPlGH.GHStatement
