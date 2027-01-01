module

public import SymPlGH.Problem.PresentationPfaffianValidFoldMachine
public import SymPlGH.Complexity.PolynomialBound

/-!
# Physical size of Pfaffian elimination states

The pivot step never increases the number of physical rows. A full
even-square matrix word has a simple polynomial size bound once every
field entry has a common encoded-size bound. These are the structural
pieces needed to turn an original-minor invariant into the threaded
TM2 host's global prefix-state bound.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Complexity

/-- Swapping keeps the number of rows. -/
theorem presentationNumericSwapMatrix_length
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) (pivot : ℕ) :
    (presentationNumericSwapMatrix P matrix pivot).length =
      matrix.length := by
  simp [presentationNumericSwapMatrix,
    numericSwapList]

/-- The Schur complement has two fewer rows. -/
theorem presentationNumericPfaffianSchurMatrix_length
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) :
    (presentationNumericPfaffianSchurMatrix P matrix).length =
      matrix.length - 2 := by
  simp [presentationNumericPfaffianSchurMatrix]

/-- Even malformed nested lists cannot gain rows in one physical pivot
step. The valid-state fold therefore has at most the initial dimension. -/
theorem presentationNumericPfaffianStep_rows_length_le
    {d : ℕ} (P : Presentation d)
    (state : List (List P.K) × P.K) :
    (presentationNumericPfaffianStep P state).1.length ≤
      state.1.length := by
  by_cases hempty : state.1.length = 0
  · simp [presentationNumericPfaffianStep, hempty]
  · let pivot := presentationNumericFirstPivotColumn P
      (state.1[0]?.getD [])
    by_cases hpivot : pivot = 0
    · simp [presentationNumericPfaffianStep,
        hempty, pivot, hpivot]
    · simp [presentationNumericPfaffianStep,
        hempty, pivot, hpivot,
        presentationNumericPfaffianSchurMatrix_length,
        presentationNumericSwapMatrix_length]

/-- Pfaffian steps never increase the number of rows. -/
theorem foldl_presentationNumericPfaffianStep_rows_length_le
    {d : ℕ} (P : Presentation d)
    (markers : List (List P.K))
    (state : List (List P.K) × P.K) :
    (markers.foldl
      (fun state _ => presentationNumericPfaffianStep P state)
      state).1.length ≤ state.1.length := by
  induction markers generalizing state with
  | nil => simp
  | cons marker markers ih =>
      simp only [List.foldl_cons]
      exact (ih _).trans
        (presentationNumericPfaffianStep_rows_length_le
          P state)

/-- A square nested matrix is quadratic in its dimension and linear in
the largest encoded field entry. -/
theorem presentationMatrixRows_size_le
    {d : ℕ} (P : Presentation d) {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) P.K)
    (entryBound : ℕ)
    (hentry : ∀ i j,
      P.bitEncoding.size (matrix i j) ≤ entryBound) :
    (presentationNumericMatrixEncoding P).size
        (presentationMatrixRows matrix) ≤
      2 * (n * (2 * (n * (entryBound + 1) + 1) + 1) + 1) := by
  have hrow (i : Fin n) :
      (listBitEncoding P.bitEncoding).size
          (List.ofFn fun j : Fin n => matrix i j) ≤
        2 * (n * (entryBound + 1) + 1) := by
    have h := listBitEncoding_size_le
      P.bitEncoding
      (List.ofFn fun j : Fin n => matrix i j)
      entryBound (by
        intro value hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact hentry i j)
    simpa using h
  have h := listBitEncoding_size_le
    (listBitEncoding P.bitEncoding)
    (presentationMatrixRows matrix)
    (2 * (n * (entryBound + 1) + 1)) (by
      intro row hmem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
      exact hrow i)
  simpa [presentationNumericMatrixEncoding,
    presentationMatrixRows] using h

/-- The encoded size of a Pfaffian state is bounded in terms of its row count, an entry size bound
    and the accumulator size. -/
theorem presentedPfaffianState_size_le
    {d : ℕ} (P : Presentation d)
    (state : PresentedPfaffianState P)
    (entryBound accumulatorBound : ℕ)
    (hentry : ∀ m
      (matrix : Matrix (Fin (2 * m))
        (Fin (2 * m)) P.K),
      state.val.1 = presentationMatrixRows matrix →
      ∀ i j, P.bitEncoding.size (matrix i j) ≤
        entryBound)
    (haccumulator : P.bitEncoding.size state.val.2 ≤
      accumulatorBound) :
    (presentedPfaffianStateEncoding P).size state ≤
      2 * (2 * (state.val.1.length *
        (2 * (state.val.1.length *
          (entryBound + 1) + 1) + 1) + 1)) +
        1 + accumulatorBound := by
  obtain ⟨m, matrix, hrows, hskew⟩ :=
    state.property
  have hmatrix := presentationMatrixRows_size_le
    P matrix entryBound
    (hentry m matrix hrows)
  have hlength : state.val.1.length = 2 * m := by
    rw [hrows]
    simp [presentationMatrixRows]
  have hmatrix' :
      (presentationNumericMatrixEncoding P).size state.val.1 ≤
      2 * (state.val.1.length *
        (2 * (state.val.1.length *
          (entryBound + 1) + 1) + 1) + 1) := by
    simpa [hrows, presentationMatrixRows] using hmatrix
  change (prodBitEncoding
      (presentationNumericMatrixEncoding P)
      P.bitEncoding).size state.val ≤ _
  rw [prodBitEncoding_size]
  exact Nat.add_le_add
    (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 hmatrix') 1)
    haccumulator

end SymPlGH.Problem
