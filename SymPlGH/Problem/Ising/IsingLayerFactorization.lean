module

public import SymPlGH.Problem.Ising.IsingSpinSiteCorrectness

/-!
# Independent Ising layers with character vertex weights

This is the finite product identity used when a colour is a tuple of
Ising spins and each vertex weight is a scalar times a product of spin
characters. It applies to loops, parallel edges and isolated vertices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators Classical

/-- A graph sum on a product of two-state layers. Each vertex has one
scalar and a Boolean character bit in each layer. -/
def layeredIsingSum
    (field : ExactFieldPresentation)
    {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
    (graph : MultiGraph V E)
    (weights : L → field.K)
    (scalar : V → field.K)
    (sites : L → V → Bool) : field.K :=
  ∑ assignment : V → L → Fin 2,
    (∏ vertex : V,
      scalar vertex *
        ∏ layer : L,
          isingSpin field (assignment vertex layer) ^
            (if sites layer vertex then 1 else 0)) *
      (∏ edge : E,
        ∏ layer : L,
          if assignment (graph.src edge) layer =
              assignment (graph.dst edge) layer
          then 1 else weights layer)

/-- The layer sum splits into one spin-inserted Ising sum per layer,
with the vertex scalars outside the independent sums. -/
theorem layeredIsingSum_factor
    (field : ExactFieldPresentation)
    {V E L : Type} [Fintype V] [Fintype E] [Fintype L]
    (graph : MultiGraph V E)
    (weights : L → field.K)
    (scalar : V → field.K)
    (sites : L → V → Bool) :
    layeredIsingSum field graph weights scalar sites =
      (∏ vertex : V, scalar vertex) *
        ∏ layer : L,
          siteInsertedIsingSum graph (fun _ => weights layer)
            (sites layer) := by
  classical
  let spinTerm (assignment : V → L → Fin 2)
      (layer : L) : field.K :=
    (∏ vertex : V,
      isingSpin field (assignment vertex layer) ^
        (if sites layer vertex then 1 else 0)) *
      (∏ edge : E,
        if assignment (graph.src edge) layer =
            assignment (graph.dst edge) layer
        then 1 else weights layer)
  have hterm (assignment : V → L → Fin 2) :
      (∏ vertex : V,
        scalar vertex *
          ∏ layer : L,
            isingSpin field (assignment vertex layer) ^
              (if sites layer vertex then 1 else 0)) *
        (∏ edge : E,
          ∏ layer : L,
            if assignment (graph.src edge) layer =
                assignment (graph.dst edge) layer
            then 1 else weights layer) =
        (∏ vertex : V, scalar vertex) *
          ∏ layer : L, spinTerm assignment layer := by
    dsimp only [spinTerm]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (vertex : V) (layer : L) =>
        isingSpin field (assignment vertex layer) ^
          (if sites layer vertex then 1 else 0))]
    rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (edge : E) (layer : L) =>
        if assignment (graph.src edge) layer =
            assignment (graph.dst edge) layer
        then (1 : field.K) else weights layer)]
    ring
  unfold layeredIsingSum
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  calc
    (∑ assignment : V → L → Fin 2,
      ∏ layer : L, spinTerm assignment layer) =
        ∑ layerAssignments : L → V → Fin 2,
          ∏ layer : L,
            (∏ vertex : V,
              isingSpin field
                (layerAssignments layer vertex) ^
                  (if sites layer vertex then 1 else 0)) *
              (∏ edge : E,
                if layerAssignments layer (graph.src edge) =
                    layerAssignments layer (graph.dst edge)
                then 1 else weights layer) := by
          apply Fintype.sum_equiv
            (Equiv.piComm (fun (_ : V) (_ : L) => Fin 2))
          intro assignment
          rfl
    _ = ∏ layer : L,
          ∑ layerAssignment : V → Fin 2,
            (∏ vertex : V,
              isingSpin field (layerAssignment vertex) ^
                (if sites layer vertex then 1 else 0)) *
              (∏ edge : E,
                if layerAssignment (graph.src edge) =
                    layerAssignment (graph.dst edge)
                then 1 else weights layer) := by
          rw [Fintype.prod_sum]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro layer _
      rfl

/-- The same factorization on the public plane-multigraph carrier. -/
theorem layeredIsingSum_public_factor
    (field : ExactFieldPresentation)
    {L : Type} [Fintype L]
    (input : PlaneGraphInput)
    (weights : L → field.K)
    (scalar : Fin input.val.vertices → field.K)
    (sites : L → Fin input.val.vertices → Bool) :
    layeredIsingSum field
        (input.val.toGraph (Classical.choose input.property))
        weights scalar sites =
      (∏ vertex : Fin input.val.vertices, scalar vertex) *
        ∏ layer : L,
          requestedSpinIsingValue field (weights layer)
            input (sites layer) := by
  rw [layeredIsingSum_factor]
  simp only [requestedSpinIsingValue]
  congr 1
  apply Finset.prod_congr rfl
  intro layer _
  unfold siteInsertedIsingSum
  apply Finset.sum_congr
  · ext assignment
    simp
  · intro assignment _
    rfl

end SymPlGH.GHStatement
