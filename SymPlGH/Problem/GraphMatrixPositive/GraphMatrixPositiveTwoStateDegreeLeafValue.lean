module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeaves
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Value of the degree-weighted private-leaf query

The old-edge and leaf blocks factor after splitting an assignment
across the old and new vertices. Summing the new spins gives one row
sum for each physical leaf. This module is independent of the chosen
two-state matrix entries.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Separate old and leaf assignments on the public numeric vertex
type. -/
def twoStateDegreeLeafAssignmentEquiv (n leafCount : ℕ) :
    (Fin (n + leafCount) → Fin 2) ≃
      (Fin n → Fin 2) × (Fin leafCount → Fin 2) :=
  (Equiv.arrowCongr (finSumFinEquiv (m := n) (n := leafCount)).symm
      (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin leafCount) (Fin 2))

/-- The degree leaf assignment equivalence reads old vertices from the assignment. -/
@[simp] theorem twoStateDegreeLeafAssignmentEquiv_old
    {n leafCount : ℕ}
    (assignment : Fin (n + leafCount) → Fin 2)
    (vertex : Fin n) :
    (twoStateDegreeLeafAssignmentEquiv n leafCount assignment).1 vertex =
      assignment (Fin.castAdd leafCount vertex) := rfl

/-- The degree leaf assignment equivalence reads leaf tips from the assignment. -/
@[simp] theorem twoStateDegreeLeafAssignmentEquiv_tip
    {n leafCount : ℕ}
    (assignment : Fin (n + leafCount) → Fin 2)
    (index : Fin leafCount) :
    (twoStateDegreeLeafAssignmentEquiv n leafCount assignment).2 index =
      assignment (Fin.natAdd n index) := rfl

/-- Every edge occurrence is repeated exactly `k` times, including
loops and duplicate occurrences. -/
theorem two_state_parallel_edge_weight {R : Type*} [CommMonoid R]
    {n d : ℕ} (M : Fin d → Fin d → R)
    (edges : List (Fin n × Fin n)) (k : ℕ)
    (assignment : Fin n → Fin d) :
    edgeWeight M (parallelEdgeCopies edges k) assignment =
      (edgeWeight M edges assignment) ^ k := by
  induction edges with
  | nil => simp [parallelEdgeCopies, edgeWeight]
  | cons edge rest ih =>
      calc
        edgeWeight M (parallelEdgeCopies (edge :: rest) k) assignment =
          M (assignment edge.1) (assignment edge.2) ^ k *
            edgeWeight M (parallelEdgeCopies rest k) assignment := by
          simp [parallelEdgeCopies, edgeWeight, List.prod_append]
        _ = M (assignment edge.1) (assignment edge.2) ^ k *
            (edgeWeight M rest assignment) ^ k := by rw [ih]
        _ = (edgeWeight M (edge :: rest) assignment) ^ k := by
          simp [edgeWeight, mul_pow]

/-- The printed old and leaf edge blocks factor for one assignment. -/
theorem two_state_degree_leaf_edge_weight {R : Type*} [CommMonoid R]
    {n : ℕ} (M : Fin 2 → Fin 2 → R)
    (edges : List (Fin n × Fin n)) (k t : ℕ)
    (assignment :
      Fin (n + (twoStateDegreeLeafParents edges t).length) → Fin 2) :
    edgeWeight M (twoStateDegreeLeafEdges edges k t) assignment =
      edgeWeight M (parallelEdgeCopies edges k)
        (twoStateDegreeLeafAssignmentEquiv n
          (twoStateDegreeLeafParents edges t).length assignment).1 *
      ∏ index : Fin (twoStateDegreeLeafParents edges t).length,
        M ((twoStateDegreeLeafAssignmentEquiv n
          (twoStateDegreeLeafParents edges t).length assignment).1
            (twoStateDegreeLeafParents edges t)[index])
          ((twoStateDegreeLeafAssignmentEquiv n
            (twoStateDegreeLeafParents edges t).length assignment).2
              index) := by
  classical
  simp only [edgeWeight, twoStateDegreeLeafEdges,
    List.map_append, List.prod_append, List.map_map,
    List.map_ofFn, List.prod_ofFn]
  congr 1

/-- Summing every fresh leaf spin yields the product of the two-state
row sums indexed by the literal leaf-parent row. -/
theorem twoStateDegreeLeafCode_value {R : Type*} [CommSemiring R]
    (M : Fin 2 → Fin 2 → R)
    {n : ℕ} (edges : List (Fin n × Fin n)) (k t : ℕ) :
    value M (ofEdges (n + (twoStateDegreeLeafParents edges t).length)
      (twoStateDegreeLeafEdges edges k t)) =
      ∑ old : Fin n → Fin 2,
        (edgeWeight M edges old) ^ k *
          ∏ index : Fin (twoStateDegreeLeafParents edges t).length,
            ∑ leaf : Fin 2,
              M (old (twoStateDegreeLeafParents edges t)[index]) leaf := by
  classical
  rw [value_ofEdges_eq_list]
  calc
    (∑ assignment :
        Fin (n + (twoStateDegreeLeafParents edges t).length) → Fin 2,
        edgeWeight M (twoStateDegreeLeafEdges edges k t)
          assignment) =
      ∑ pair : (Fin n → Fin 2) ×
          (Fin (twoStateDegreeLeafParents edges t).length → Fin 2),
        (edgeWeight M edges pair.1) ^ k *
          (∏ index : Fin (twoStateDegreeLeafParents edges t).length,
            M (pair.1 (twoStateDegreeLeafParents edges t)[index])
              (pair.2 index)) := by
        apply Fintype.sum_equiv
          (twoStateDegreeLeafAssignmentEquiv n
            (twoStateDegreeLeafParents edges t).length)
        intro assignment
        rw [two_state_degree_leaf_edge_weight,
          two_state_parallel_edge_weight]
    _ = ∑ old : Fin n → Fin 2,
          ∑ leaves : Fin (twoStateDegreeLeafParents edges t).length → Fin 2,
            (edgeWeight M edges old) ^ k *
              (∏ index : Fin (twoStateDegreeLeafParents edges t).length,
                M (old (twoStateDegreeLeafParents edges t)[index])
                  (leaves index)) := by
        rw [Fintype.sum_prod_type]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro old _
        rw [← Finset.mul_sum]
        rw [← Fintype.prod_sum]

end SymPlGH.Problem.GraphMatrix
