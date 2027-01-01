module

public import SymPlGH.Statement.FiniteGraphCode

/-!
# Explicit numberings of finite multigraphs

The caller supplies bijections naming vertices and edge occurrences.
The resulting public graph code uses those exact names and transports
any plane drawing along them.
-/

@[expose] public section

namespace PlanarCounting.Statement

variable {V E : Type} {n m : ℕ}

/-- The graph code of a finite multigraph under given numberings of its vertices and edges. -/
def MultiGraph.explicitCode (G : MultiGraph V E)
    (vertex : V ≃ Fin n) (edge : E ≃ Fin m) : GraphCode where
  vertices := n
  edges := List.ofFn fun i : Fin m =>
    ((vertex (G.src (edge.symm i))).val,
      (vertex (G.dst (edge.symm i))).val)

/-- The explicit code has `n` vertices. -/
@[simp] theorem MultiGraph.explicitCode_vertices
    (G : MultiGraph V E) (vertex : V ≃ Fin n)
    (edge : E ≃ Fin m) :
    (G.explicitCode vertex edge).vertices = n := rfl

/-- The explicit code has `m` edges. -/
@[simp] theorem MultiGraph.explicitCode_edges_length
    (G : MultiGraph V E) (vertex : V ≃ Fin n)
    (edge : E ≃ Fin m) :
    (G.explicitCode vertex edge).edges.length = m := by
  simp [MultiGraph.explicitCode]

/-- The edges of the multigraph are the edge positions of its explicit code. -/
def MultiGraph.explicitCodeEdgeEquiv
    (G : MultiGraph V E) (vertex : V ≃ Fin n)
    (edge : E ≃ Fin m) :
    E ≃ Fin (G.explicitCode vertex edge).edges.length :=
  edge.trans (finCongr (G.explicitCode_edges_length vertex edge).symm)

/-- The explicit edge equivalence is the edge numbering. -/
@[simp] theorem MultiGraph.explicitCodeEdgeEquiv_val
    (G : MultiGraph V E) (vertex : V ≃ Fin n)
    (edge : E ≃ Fin m) (e : E) :
    (G.explicitCodeEdgeEquiv vertex edge e).val = (edge e).val := rfl

end PlanarCounting.Statement
