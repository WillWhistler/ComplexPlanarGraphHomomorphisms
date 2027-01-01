module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveLogLattice

/-!
# Multiplicative relations preserved by integer log weights

An integer coordinate of the log lattice sends a product of positive
matrix entries to the sum of their integer weights. Thus equal
products have equal weight sums, including products with repeated
entry occurrences.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical

private theorem logEntryList_sum_val
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (entries : List (Fin d × Fin d)) :
    ((entries.map (fun p => matrixLogEntry A p.1 p.2)).sum : ℝ) =
      (entries.map (fun p => Real.log (A p.1 p.2))).sum := by
  induction entries with
  | nil => simp
  | cons p rest ih => simp [ih]

private theorem coordinateWeightList_sum
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ)
    (entries : List (Fin d × Fin d)) :
    (entries.map (fun p =>
      matrixCoordinateWeight A coordinate p.1 p.2)).sum =
      coordinate
        ((entries.map (fun p => matrixLogEntry A p.1 p.2)).sum) := by
  induction entries with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, map_add]
      exact congrArg
        (fun z : ℤ => matrixCoordinateWeight A coordinate p.1 p.2 + z) ih

private theorem log_matrix_entry_list_prod
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hpositive : ∀ i j, 0 < A i j)
    (entries : List (Fin d × Fin d)) :
    Real.log ((entries.map (fun p => A p.1 p.2)).prod) =
      (entries.map (fun p => Real.log (A p.1 p.2))).sum := by
  have hnonzero :
      ∀ x ∈ entries.map (fun p => A p.1 p.2), x ≠ 0 := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact (hpositive p.1 p.2).ne'
  simpa only [List.map_map, Function.comp_def] using
    Real.log_list_prod hnonzero

/-- A fixed integer log coordinate respects every multiplicative
relation among products of positive table entries. -/
theorem matrixCoordinateWeight_sum_eq_of_product_eq
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hpositive : ∀ i j, 0 < A i j)
    (coordinate : matrixLogLattice A →ₗ[ℤ] ℤ)
    (left right : List (Fin d × Fin d))
    (hproduct :
      (left.map (fun p => A p.1 p.2)).prod =
        (right.map (fun p => A p.1 p.2)).prod) :
    (left.map (fun p =>
      matrixCoordinateWeight A coordinate p.1 p.2)).sum =
      (right.map (fun p =>
        matrixCoordinateWeight A coordinate p.1 p.2)).sum := by
  have hlog :
      (left.map (fun p => Real.log (A p.1 p.2))).sum =
        (right.map (fun p => Real.log (A p.1 p.2))).sum := by
    rw [← log_matrix_entry_list_prod A hpositive left,
      ← log_matrix_entry_list_prod A hpositive right,
      hproduct]
  have hentry :
      (left.map (fun p => matrixLogEntry A p.1 p.2)).sum =
        (right.map (fun p => matrixLogEntry A p.1 p.2)).sum := by
    apply Subtype.ext
    rw [logEntryList_sum_val, logEntryList_sum_val]
    exact hlog
  calc
    (left.map (fun p =>
      matrixCoordinateWeight A coordinate p.1 p.2)).sum =
        coordinate ((left.map (fun p => matrixLogEntry A p.1 p.2)).sum) :=
          coordinateWeightList_sum A coordinate left
    _ = coordinate
          ((right.map (fun p => matrixLogEntry A p.1 p.2)).sum) := by
            rw [hentry]
    _ = (right.map (fun p =>
          matrixCoordinateWeight A coordinate p.1 p.2)).sum :=
            (coordinateWeightList_sum A coordinate right).symm

end SymPlGH.Problem.GraphMatrix
