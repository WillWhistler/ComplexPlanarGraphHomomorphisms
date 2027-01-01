module

public import SymPlGH.Problem.PresentationPfaffianFoldMachine
public import SymPlGH.Algorithm.Pfaffian.FiniteElimination

/-!
# Algebraic correctness of the physical Pfaffian pivot step

The standard TM2 step uses physical row indices and a zero sentinel.
These lemmas connect the scan to finite matrix entries, then connect the
swapped Schur matrix and signed accumulator to the algebraic Pfaffian
recurrence. No bit-complexity claim is made for a repeated fold here.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian

/-- The physical first row of a nonempty even square matrix. -/
theorem presentationMatrixRows_first
    {K : Type} {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K) :
    (presentationMatrixRows matrix)[0]?.getD [] =
      List.ofFn (fun column : Fin (2 * (m + 1)) =>
        matrix 0 column) := by
  simp [presentationMatrixRows]

/-- Every positive reported physical pivot is an in-range nonzero entry
of the mathematical first row. -/
theorem presentationMatrixRows_pivot_valid
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hp : presentationNumericFirstPivotColumn P
      ((presentationMatrixRows matrix)[0]?.getD []) ≠ 0) :
    ∃ pivot : Fin (2 * (m + 1)),
      pivot ≠ 0 ∧
      pivot.val = presentationNumericFirstPivotColumn P
        ((presentationMatrixRows matrix)[0]?.getD []) ∧
      matrix 0 pivot ≠ 0 := by
  let row := List.ofFn (fun column : Fin (2 * (m + 1)) =>
    matrix 0 column)
  let pivotNumber := presentationNumericFirstPivotColumn P row
  have hfirst :
      (presentationMatrixRows matrix)[0]?.getD [] = row :=
    presentationMatrixRows_first matrix
  have hp' : pivotNumber ≠ 0 := by
    simpa [pivotNumber, hfirst] using hp
  obtain ⟨hbound, hentry⟩ :=
    presentationNumericFirstPivotColumn_valid P row hp'
  have hlt : pivotNumber < 2 * (m + 1) := by
    simpa only [row, List.length_ofFn] using hbound
  refine ⟨⟨pivotNumber, hlt⟩, ?_, ?_, ?_⟩
  · intro hzero
    exact hp' (by simpa using congrArg Fin.val hzero)
  · simp [pivotNumber, hfirst]
  · simpa only [row, List.getElem_ofFn] using hentry

/-- The absent-pivot sentinel says that the mathematical first row has
no nonzero off-diagonal entry. -/
theorem presentationMatrixRows_no_pivot
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hp : presentationNumericFirstPivotColumn P
      ((presentationMatrixRows matrix)[0]?.getD []) = 0) :
    ∀ j : Fin (2 * (m + 1)), j ≠ 0 →
      matrix 0 j = 0 := by
  let row := List.ofFn (fun column : Fin (2 * (m + 1)) =>
    matrix 0 column)
  have hfirst :
      (presentationMatrixRows matrix)[0]?.getD [] = row :=
    presentationMatrixRows_first matrix
  have hzero : ∀ value ∈ row.drop 1, value = 0 :=
    (presentationNumericFirstPivotColumn_eq_zero_iff
      P row).mp (by simpa [hfirst, row] using hp)
  intro j hj
  have hjpos : 0 < j.val := by
    by_contra h
    apply hj
    apply Fin.ext
    simp only [Fin.val_zero]
    omega
  have hrowLength : row.length = 2 * (m + 1) := by
    simp [row]
    omega
  have hk : j.val - 1 < (row.drop 1).length := by
    simp only [List.length_drop]
    omega
  have hentry : (row.drop 1)[j.val - 1] =
      matrix 0 j := by
    simp only [List.getElem_drop, row,
      List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp
    omega
  have hmem : matrix 0 j ∈ row.drop 1 := by
    rw [← hentry]
    exact List.getElem_mem hk
  exact hzero _ hmem

/-- A skew matrix with no physical first-row pivot has zero Pfaffian. -/
theorem pfaffian_eq_zero_of_numeric_no_pivot
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (hp : presentationNumericFirstPivotColumn P
      ((presentationMatrixRows matrix)[0]?.getD []) = 0) :
    pfaffian matrix = 0 := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  have hrow := presentationMatrixRows_no_pivot P matrix hp
  have h01 : matrix 0 1 = 0 :=
    hrow 1 (by simp)
  have hother : ∀ j : Fin (2 * (m + 1)),
      j ≠ 1 → matrix 0 j = 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      exact skew_diagonal_zero matrix hskew 0
    · exact hrow j hj0
  have h := pfaffian_isolated matrix hskew hother
  rw [h01] at h
  simpa using h

/-- When no pivot is found, the numeric Pfaffian step returns zero. -/
theorem presentationNumericPfaffianStep_no_pivot
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (accumulator : P.K)
    (hp : presentationNumericFirstPivotColumn P
      ((presentationMatrixRows matrix)[0]?.getD []) = 0) :
    presentationNumericPfaffianStep P
        (presentationMatrixRows matrix, accumulator) =
      ([], 0) := by
  have hne : (presentationMatrixRows matrix).length ≠ 0 := by
    simp [presentationMatrixRows]
  simp only [presentationNumericPfaffianStep,
    hne, ↓reduceIte, hp]

/-- A positive physical pivot performs exactly the algebraic relabelling
and skew Schur tail, with the transposition sign included in the new
accumulator. -/
theorem presentationNumericPfaffianStep_pivot
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (accumulator : P.K)
    (pivot : Fin (2 * (m + 1)))
    (hpivot0 : pivot ≠ 0)
    (hpivot : pivot.val =
      presentationNumericFirstPivotColumn P
        ((presentationMatrixRows matrix)[0]?.getD [])) :
    let σ := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
    let swapped := relabel matrix σ
    presentationNumericPfaffianStep P
        (presentationMatrixRows matrix, accumulator) =
      (presentationMatrixRows
        (fun i j : Fin (2 * m) =>
          pivotClear swapped
            (tailIndex m i) (tailIndex m j)),
       if pivot = 1 then
         accumulator * swapped 0 1
       else -(accumulator * swapped 0 1)) := by
  let σ := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
  let swapped := relabel matrix σ
  have hnum :
      presentationNumericFirstPivotColumn P
        ((presentationMatrixRows matrix)[0]?.getD []) ≠ 0 := by
    rw [← hpivot]
    intro h
    exact hpivot0 (Fin.ext (by simpa using h))
  have hlen : (presentationMatrixRows matrix).length ≠ 0 := by
    simp [presentationMatrixRows]
  have hskewSwapped : ∀ i j,
      swapped j i = -swapped i j :=
    relabel_skew matrix hskew σ
  have hOneVal : (1 : Fin (2 * (m + 1))).val = 1 := by
    have hn : 1 < 2 * (m + 1) := by omega
    simp [Nat.mod_eq_of_lt hn]
  have hentry : presentationNumericMatrixEntry P
      (presentationMatrixRows swapped) 0 1 =
      swapped 0 1 := by
    simpa only [Fin.val_zero, hOneVal] using
      presentationNumericMatrixEntry_matrixRows
      P swapped (0 : Fin (2 * (m + 1)))
        (1 : Fin (2 * (m + 1)))
  dsimp only
  unfold presentationNumericPfaffianStep
  simp only [hlen, ↓reduceIte]
  rw [← hpivot]
  have hpivotVal : pivot.val ≠ 0 := by
    intro h
    exact hpivot0 (Fin.ext (by simpa using h))
  simp only [hpivotVal, ↓reduceIte]
  rw [presentationNumericSwapMatrix_eq_relabel]
  rw [presentationNumericPfaffianSchurMatrix_eq_pivotClear
    P swapped hskewSwapped]
  rw [hentry]
  simp only [σ, swapped]
  have hone : pivot.val = 1 ↔ pivot = 1 := by
    constructor
    · intro h
      apply Fin.ext
      simpa only [hOneVal] using h
    · intro h
      simp only [h, hOneVal]
  simp only [hone]

/-- The signed pivot factor preserves the Pfaffian value multiplied by
the current accumulator. -/
theorem pfaffian_pivot_accumulator_invariant
    {d : ℕ} (P : Presentation d) {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (accumulator : P.K)
    (pivot : Fin (2 * (m + 1)))
    (hpivot0 : pivot ≠ 0)
    (hpivotNZ : matrix 0 pivot ≠ 0) :
    let σ := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
    let swapped := relabel matrix σ
    accumulator * pfaffian matrix =
      (if pivot = 1 then
         accumulator * swapped 0 1
       else -(accumulator * swapped 0 1)) *
        pfaffian (fun i j : Fin (2 * m) =>
          pivotClear swapped i.succ.succ j.succ.succ) := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  let σ := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
  let swapped := relabel matrix σ
  have hσzero : σ 0 = 0 := by
    change Equiv.swap (1 : Fin (2 * (m + 1))) pivot 0 = 0
    exact Equiv.swap_apply_of_ne_of_ne
      (by simp) hpivot0.symm
  have hσone : σ 1 = pivot := by simp [σ]
  have hskewSwapped : ∀ i j,
      swapped j i = -swapped i j :=
    relabel_skew matrix hskew σ
  have hpivotSwapped : swapped 0 1 ≠ 0 := by
    simpa only [swapped, relabel, hσzero, hσone]
      using hpivotNZ
  have hrec := pfaffian_pivot_recurrence
    swapped hskewSwapped hpivotSwapped
  rw [pfaffian_eq_sign_mul_relabel matrix σ, hrec]
  change accumulator *
      ((Equiv.Perm.sign σ : ℤ) *
        (swapped 0 1 * pfaffian
          (fun i j : Fin (2 * m) =>
            pivotClear swapped i.succ.succ j.succ.succ))) =
    (if pivot = 1 then accumulator * swapped 0 1
      else -(accumulator * swapped 0 1)) *
      pfaffian (fun i j : Fin (2 * m) =>
        pivotClear swapped i.succ.succ j.succ.succ)
  by_cases hp1 : pivot = 1
  · have hsign : (Equiv.Perm.sign σ : ℤ) = 1 := by
      simp [σ, hp1]
    rw [ite_eq_left hp1]
    simp only [hsign, Int.cast_one, one_mul]
    change accumulator *
        (swapped 0 1 * pfaffian
          (fun i j : Fin (2 * m) =>
            pivotClear swapped i.succ.succ j.succ.succ)) =
      (accumulator * swapped 0 1) *
        pfaffian (fun i j : Fin (2 * m) =>
          pivotClear swapped i.succ.succ j.succ.succ)
    ring
  · have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
      simp [σ, Equiv.Perm.sign_swap', hp1, eq_comm]
    simp [hp1, hsign]
    ring

end SymPlGH.Problem
