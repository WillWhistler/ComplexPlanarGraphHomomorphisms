module

public import SymPlGH.Problem.Ising.IsingTwinMomentProgram
public import SymPlGH.Problem.Ising.IsingLayerFactorization
/-!
# Replacing unary weights at isolated vertices

The graph sum depends on an isolated vertex's unary table only through
the sum of that table. This permits a canonical constant table at
isolates while keeping the same graph and edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- A vertex is active exactly when it occurs as an endpoint of an
edge occurrence. A loop witnesses activity at its vertex. -/
def GraphIncident {V E : Type} (graph : MultiGraph V E)
    (vertex : V) : Prop :=
  ∃ edge : E,
    graph.src edge = vertex ∨ graph.dst edge = vertex

theorem graphIncident_src {V E : Type}
    (graph : MultiGraph V E) (edge : E) :
    GraphIncident graph (graph.src edge) :=
  ⟨edge, Or.inl rfl⟩

theorem graphIncident_dst {V E : Type}
    (graph : MultiGraph V E) (edge : E) :
    GraphIncident graph (graph.dst edge) :=
  ⟨edge, Or.inr rfl⟩

/-- A graph sum with arbitrary edge interactions and a separate unary
table at every declared vertex. -/
def vertexWeightedGraphSum
    {V E C K : Type} [Fintype V] [Fintype E] [Fintype C]
    [CommSemiring K]
    (graph : MultiGraph V E)
    (interaction : E → C → C → K)
    (unary : V → C → K) : K :=
  ∑ assignment : V → C,
    (∏ vertex : V, unary vertex (assignment vertex)) *
      (∏ edge : E,
        interaction edge
          (assignment (graph.src edge))
          (assignment (graph.dst edge)))

/-- The graph sum separates an arbitrary unary sum at each isolated
vertex from the active-vertex assignment sum. -/
theorem vertexWeightedGraphSum_isolate_factor
    {V E C K : Type} [Fintype V] [Fintype E] [Fintype C]
    [CommSemiring K]
    (graph : MultiGraph V E)
    (interaction : E → C → C → K)
    (unary : V → C → K) :
    vertexWeightedGraphSum graph interaction unary =
      (∏ vertex : {v : V // ¬GraphIncident graph v},
        ∑ colour : C, unary vertex.1 colour) *
      (∑ active : {v : V // GraphIncident graph v} → C,
        (∏ vertex : {v : V // GraphIncident graph v},
          unary vertex.1 (active vertex)) *
          (∏ edge : E,
            interaction edge
              (active ⟨graph.src edge,
                graphIncident_src graph edge⟩)
              (active ⟨graph.dst edge,
                graphIncident_dst graph edge⟩))) := by
  classical
  let p : V → Prop := GraphIncident graph
  let split := Equiv.piEquivPiSubtypeProd p (fun _ => C)
  have hterm (assignment : V → C) :
      (∏ vertex : V, unary vertex (assignment vertex)) *
        (∏ edge : E,
          interaction edge
            (assignment (graph.src edge))
            (assignment (graph.dst edge))) =
      ((∏ vertex : {v : V // p v},
          unary vertex.1 ((split assignment).1 vertex)) *
        (∏ vertex : {v : V // ¬p v},
          unary vertex.1 ((split assignment).2 vertex))) *
        (∏ edge : E,
          interaction edge
            ((split assignment).1
              ⟨graph.src edge, graphIncident_src graph edge⟩)
            ((split assignment).1
              ⟨graph.dst edge, graphIncident_dst graph edge⟩)) := by
    have hvertex := Fintype.prod_subtype_mul_prod_subtype p
      (fun vertex => unary vertex (assignment vertex))
    rw [← hvertex]
    simp [split, Equiv.piEquivPiSubtypeProd]
  unfold vertexWeightedGraphSum
  simp_rw [hterm]
  calc
    _ = ∑ pair : ({v : V // p v} → C) ×
          ({v : V // ¬p v} → C),
        ((∏ vertex : {v : V // p v},
            unary vertex.1 (pair.1 vertex)) *
          (∏ vertex : {v : V // ¬p v},
            unary vertex.1 (pair.2 vertex))) *
          (∏ edge : E,
            interaction edge
              (pair.1 ⟨graph.src edge,
                graphIncident_src graph edge⟩)
              (pair.1 ⟨graph.dst edge,
                graphIncident_dst graph edge⟩)) := by
          apply Fintype.sum_equiv split
          intro assignment
          rfl
    _ = ∑ active : {v : V // p v} → C,
          ∑ isolated : {v : V // ¬p v} → C,
            ((∏ vertex : {v : V // p v},
                unary vertex.1 (active vertex)) *
              (∏ vertex : {v : V // ¬p v},
                unary vertex.1 (isolated vertex))) *
              (∏ edge : E,
                interaction edge
                  (active ⟨graph.src edge,
                    graphIncident_src graph edge⟩)
                  (active ⟨graph.dst edge,
                    graphIncident_dst graph edge⟩)) := by
          rw [Fintype.sum_prod_type]
    _ = _ := by
      rw [Fintype.prod_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr
      · ext active; simp
      · intro active _
        apply Finset.sum_congr
        · ext isolated; simp
        · intro isolated _
          ring

end SymPlGH.GHStatement
