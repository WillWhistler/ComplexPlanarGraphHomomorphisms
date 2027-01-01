module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafValue
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import Mathlib.Tactic

/-!
# Leaf-product factor for positive two-state matrices

Each endpoint occurrence receives `t` leaves. The total selected
parent count is therefore `t·D`, with a selected loop counted twice.
The leaf fiber product is the inactive row-sum power times the ratio
power indexed by this count.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

private theorem selectedDegreeLeafParents_sum {n : ℕ}
    (edges : List (Fin n × Fin n)) (t : ℕ)
    (assignment : Fin n → Fin 2) :
    ((twoStateDegreeLeafParents edges t).map fun vertex =>
      (assignment vertex).val).sum =
      t * twoStateSelectedDegree edges assignment := by
  rw [twoStateSelectedDegree_eq_flatEndpointSum]
  unfold twoStateDegreeLeafParents twoStateHalfEdgeParents
  induction (edges.flatMap fun edge => [edge.1, edge.2]) with
  | nil => simp
  | cons vertex rest ih =>
      simp [ih, List.map_replicate,
        List.sum_replicate, Nat.mul_add]

private theorem positiveTwoStateRowSum_rat
    (a b c : ℕ) (parent : Fin 2) :
    (∑ child : Fin 2,
      (positiveTwoStateMatrix a b c parent child : ℚ)) =
      if parent = 1 then (b + c : ℕ) else (a + b : ℕ) := by
  norm_cast
  exact positiveTwoStateMatrix_rowSum a b c parent

private theorem finTwo_value_eq_selectedIndicator (spin : Fin 2) :
    spin.val = if spin = 1 then 1 else 0 := by
  fin_cases spin <;> decide

private theorem positiveTwoStateRowSumProduct_factor
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (parents : List (Fin n))
    (assignment : Fin n → Fin 2) :
    (parents.map fun vertex =>
      ∑ child : Fin 2,
        (positiveTwoStateMatrix a b c
          (assignment vertex) child : ℚ)).prod =
      ((a + b : ℕ) : ℚ) ^ parents.length *
        (((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) ^
          ((parents.map fun vertex => (assignment vertex).val).sum) := by
  have hbase : (((a + b : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < a + b))
  have hratio :
      ((a + b : ℕ) : ℚ) *
          (((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) =
        ((b + c : ℕ) : ℚ) := by
    field_simp [hbase]
  induction parents with
  | nil => simp
  | cons vertex rest ih =>
      have hrow := positiveTwoStateRowSum_rat a b c
        (assignment vertex)
      have hval := finTwo_value_eq_selectedIndicator
        (assignment vertex)
      by_cases hspin : assignment vertex = 1
      · simp only [List.map_cons, List.prod_cons,
          List.length_cons, List.sum_cons]
        rw [hrow, ite_eq_left hspin, ih, hval, ite_eq_left hspin]
        simp only [pow_succ]
        nth_rewrite 1 [← hratio]
        ring
      · simp only [List.map_cons, List.prod_cons,
          List.length_cons, List.sum_cons]
        rw [hrow, ite_eq_right hspin, ih, hval, ite_eq_right hspin]
        simp only [zero_add, pow_succ]
        ring

/-- The literal leaf-parent product has the normalized rational factor
used by the unequal-diagonal chart. -/
theorem positiveTwoStateDegreeLeafProduct_factor
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (edges : List (Fin n × Fin n)) (t : ℕ)
    (assignment : Fin n → Fin 2) :
    (∏ index : Fin (twoStateDegreeLeafParents edges t).length,
      ∑ leaf : Fin 2,
        (positiveTwoStateMatrix a b c
          (assignment (twoStateDegreeLeafParents edges t)[index])
          leaf : ℚ)) =
      ((a + b : ℕ) : ℚ) ^ (2 * edges.length * t) *
        (((b + c : ℕ) : ℚ) / ((a + b : ℕ) : ℚ)) ^
          (t * twoStateSelectedDegree edges assignment) := by
  have hprod := positiveTwoStateRowSumProduct_factor
    a b c ha hb (twoStateDegreeLeafParents edges t) assignment
  rw [← List.prod_ofFn]
  let parents := twoStateDegreeLeafParents edges t
  let f : Fin n → ℚ := fun vertex =>
    ∑ leaf : Fin 2,
      (positiveTwoStateMatrix a b c (assignment vertex) leaf : ℚ)
  have hlist :
      (List.ofFn fun index : Fin parents.length =>
        f parents[index]) = parents.map f := by
    simpa only [Fin.getElem_fin] using
      List.ofFn_getElem_eq_map parents f
  change (List.ofFn fun index : Fin parents.length =>
      f parents[index]).prod = _
  rw [hlist]
  simpa [parents, f, Fin.sum_univ_two,
    twoStateDegreeLeafParents_length,
    selectedDegreeLeafParents_sum] using hprod

end SymPlGH.Problem.GraphMatrix
