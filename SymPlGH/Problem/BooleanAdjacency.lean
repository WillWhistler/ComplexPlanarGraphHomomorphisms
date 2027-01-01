module

public import SymPlGH.Problem.BooleanBilinearSum
public import SymPlGH.Statement.PlanarCountingCore

/-!
# Mod-two adjacency of a labelled multigraph

Each edge occurrence contributes its two directed endpoints. A loop
contributes twice at the same coordinate and hence vanishes. The
resulting linear operator is the adjacency matrix used in the
four-colour padding factor.
-/

@[expose] public section

namespace SymPlGH.BooleanBilinear

open PlanarCounting.Statement
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]

noncomputable def edgeOperator
    (G : MultiGraph V E) (edge : E) :
    (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun vector vertex :=
    (if vertex = G.src edge then vector (G.dst edge) else 0) +
      (if vertex = G.dst edge then vector (G.src edge) else 0)
  map_add' := by
    classical
    intro first second
    funext vertex
    dsimp
    split_ifs <;> ring
  map_smul' := by
    classical
    intro scalar vector
    funext vertex
    dsimp
    split_ifs <;> simp [mul_add]

/-- The adjacency operator counts each nonloop edge in both
directions, modulo two. -/
noncomputable def adjacencyOperator (G : MultiGraph V E) :
    (V → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  ∑ edge : E, edgeOperator G edge

omit [Fintype V] in
/-- The adjacency operator at a vertex sums, over all edges, the vector at the other endpoint for
    each endpoint equal to the vertex. -/
@[simp] theorem adjacencyOperator_apply
    (G : MultiGraph V E) (vector : V → ZMod 2) (vertex : V) :
    adjacencyOperator G vector vertex =
      ∑ edge : E,
        ((if vertex = G.src edge then
          vector (G.dst edge) else 0) +
          (if vertex = G.dst edge then
            vector (G.src edge) else 0)) := by
  simp [adjacencyOperator, edgeOperator]

end SymPlGH.BooleanBilinear
