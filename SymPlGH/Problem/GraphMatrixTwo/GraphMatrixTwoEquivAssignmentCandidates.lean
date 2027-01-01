module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivCandidateProductsProgram

/-!
# Count-vector witnesses for two-equivalence assignment weights

For a fixed rectangular matrix, a source assignment selects one
entry at each variable. The occurrence count of each matrix position
is at most the number of variables. This supplies a witness in the
costed candidate-product grid, independently of collisions among
field values and independently of equality compatibility.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators
open SymPlGH.Statement

private theorem list_zip_ofFn_map_pow
    {n : ℕ} {K : Type*} [CommMonoid K]
    (f : Fin n → K) (counts : Fin n → ℕ) :
    (((List.ofFn f).zip (List.ofFn counts)).map
      (fun pair => pair.1 ^ pair.2)).prod =
      ∏ i : Fin n, f i ^ counts i := by
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- Group an indexed product by the number of times each fixed
position is selected. The codomain size may be zero. -/
theorem selectedProduct_eq_countVectorProduct
    {n r : ℕ} {K : Type*} [CommMonoid K]
    (f : Fin r → K) (selection : Fin n → Fin r) :
    (∏ v : Fin n, f (selection v)) =
      (((List.ofFn f).zip
        (List.ofFn fun i : Fin r =>
          (List.ofFn selection).count i)).map
        (fun pair => pair.1 ^ pair.2)).prod := by
  classical
  rw [list_zip_ofFn_map_pow]
  change (∏ v : Fin n, (f ∘ selection) v) = _
  rw [← Fin.prod_ofFn (f ∘ selection)]
  rw [← List.map_ofFn]
  rw [Finset.prod_list_map_count]
  refine (Finset.prod_subset
    (s₁ := (List.ofFn selection).toFinset)
    (s₂ := Finset.univ)
    (f := fun i : Fin r => f i ^ (List.ofFn selection).count i)
    (Finset.subset_univ _) ?_)
  intro i _ hi
  have hnot : i ∉ List.ofFn selection := by
    simpa using hi
  simp [List.count_eq_zero_of_not_mem hnot]

/-- Fixed physical order of a rectangular matrix's entries. -/
def matrixEntryRow
    {k l : ℕ} {K : Type*}
    (M : Fin k → Fin l → K) : List K :=
  List.ofFn fun index : Fin (k * l) =>
    M (finProdFinEquiv.symm index).1
      (finProdFinEquiv.symm index).2

/-- The count of each matrix position selected by a numbered
variable assignment. These are position counts, so equal matrix
values are still represented separately. -/
def matrixAssignmentCountRow
    {n k l : ℕ}
    (assignment : Fin n → Fin k × Fin l) : List ℕ :=
  List.ofFn fun index : Fin (k * l) =>
    (List.ofFn fun vertex : Fin n =>
      finProdFinEquiv (assignment vertex)).count index

/-- The entry row has one entry per matrix entry. -/
@[simp] theorem matrixEntryRow_length
    {k l : ℕ} {K : Type*}
    (M : Fin k → Fin l → K) :
    (matrixEntryRow M).length = k * l := by
  simp [matrixEntryRow]

/-- The count row has one entry per matrix entry. -/
@[simp] theorem matrixAssignmentCountRow_length
    {n k l : ℕ}
    (assignment : Fin n → Fin k × Fin l) :
    (matrixAssignmentCountRow assignment).length = k * l := by
  simp [matrixAssignmentCountRow]

/-- The counts are bounded by the number of vertices. -/
theorem matrixAssignmentCountRow_bounded
    {n k l : ℕ}
    (assignment : Fin n → Fin k × Fin l) :
    ∀ count ∈ matrixAssignmentCountRow assignment,
      count ≤ n := by
  intro count hcount
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hcount
  exact (List.count_le_length
    (a := index)
    (l := List.ofFn fun vertex : Fin n =>
      finProdFinEquiv (assignment vertex))).trans
    (by simp)

/-- Every assignment weight is a bounded positional product of the
fixed matrix-entry row. -/
theorem matrixAssignmentWeight_eq_countProduct
    {n k l : ℕ} {K : Type*} [CommMonoid K]
    (M : Fin k → Fin l → K)
    (assignment : Fin n → Fin k × Fin l) :
    (∏ vertex : Fin n,
      M (assignment vertex).1 (assignment vertex).2) =
      (((matrixEntryRow M).zip
        (matrixAssignmentCountRow assignment)).map
        (fun pair => pair.1 ^ pair.2)).prod := by
  let f : Fin (k * l) → K := fun index =>
    M (finProdFinEquiv.symm index).1
      (finProdFinEquiv.symm index).2
  let selection : Fin n → Fin (k * l) := fun vertex =>
    finProdFinEquiv (assignment vertex)
  simpa only [matrixEntryRow, matrixAssignmentCountRow,
    f, selection, Equiv.symm_apply_apply] using
    selectedProduct_eq_countVectorProduct f selection

/-- An exact nonzero assignment weight occurs in the polynomial
candidate list computed from the full fixed matrix. -/
theorem matrixAssignmentWeight_mem_candidates
    {d n k l : ℕ} (P : Presentation d)
    (M : Fin k → Fin l → P.K)
    (assignment : Fin n → Fin k × Fin l)
    (hnonzero :
      (∏ vertex : Fin n,
        M (assignment vertex).1 (assignment vertex).2) ≠ 0) :
    (∏ vertex : Fin n,
      M (assignment vertex).1 (assignment vertex).2) ∈
      (P.distinctNonzeroCandidateProductsProgram
        (matrixEntryRow M)).run n := by
  apply (P.mem_distinctNonzeroCandidateProducts_iff_bounded
    (matrixEntryRow M) n _).mpr
  refine ⟨hnonzero, matrixAssignmentCountRow assignment,
    ?_, matrixAssignmentCountRow_bounded assignment, ?_⟩
  · simp
  · exact (matrixAssignmentWeight_eq_countProduct
      M assignment).symm

end SymPlGH.Problem.GraphMatrix
