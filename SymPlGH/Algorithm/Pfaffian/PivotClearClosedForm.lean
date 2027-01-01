module

public import SymPlGH.Algorithm.Pfaffian.PivotClear

/-!
# Coordinate form of a Pfaffian pivot clear

The row and column operations in `pivotClear` are proved correct for
the Pfaffian in `PivotClear`. Their coordinate form records which
original entries a clear can depend on. This is a prerequisite for a
bit-size invariant across elimination levels.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- One simultaneous row and column addition changes only its target
row and column. This uniform expression also handles the diagonal. -/
theorem rowColAdd_entry_formula
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target source : Fin (2 * (m + 1))) (t : K)
    (i j : Fin (2 * (m + 1))) :
    rowColAdd M target source t i j =
      M i j + (if i = target then t * M source j else 0) +
        (if j = target then t * M i source else 0) := by
  by_cases hi : i = target
  · subst i
    by_cases hj : j = target
    · subst j
      rw [rowColAdd_target]
      have hdiag : M target target = 0 := skew_diagonal_zero M hM target
      have hskew := hM source target
      simp only [ite_true]
      rw [hdiag, hskew]
      ring
    · rw [rowColAdd_target]
      simp [hj]
  · by_cases hj : j = target
    · subst j
      rw [rowColAdd_skew M hM target source t target i,
        rowColAdd_target]
      have hfirst := hM i target
      have hsecond := hM i source
      simp only [ite_eq_right hi, ite_true, add_zero]
      rw [hfirst, hsecond]
      ring
    · rw [rowColAdd_off_target M target source i j t hi hj]
      simp [hi, hj]

/-- Exact entry update for one Pfaffian pivot step. -/
theorem pivotStep_entry_formula
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target i j : Fin (2 * (m + 1))) :
    pivotStep M target i j =
      M i j +
        (if i = target then -(M 0 target / M 0 1) * M 1 j else 0) +
        (if j = target then -(M 0 target / M 0 1) * M i 1 else 0) := by
  exact rowColAdd_entry_formula M hM target 1 _ i j

/-- A step targeting a vertex other than `1` keeps the source row
unchanged, even at the target column. -/
theorem pivotStep_sourceRow
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target : Fin (2 * (m + 1))) (htarget : target ≠ 1)
    (j : Fin (2 * (m + 1))) :
    pivotStep M target 1 j = M 1 j := by
  rw [pivotStep_entry_formula M hM]
  by_cases hj : j = target
  · subst j
    have hdiag : M 1 1 = 0 := skew_diagonal_zero M hM 1
    simp [htarget.symm, hdiag]
  · simp [htarget.symm, hj]

/-- The corresponding source column is also fixed. -/
theorem pivotStep_sourceColumn
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target : Fin (2 * (m + 1))) (htarget : target ≠ 1)
    (i : Fin (2 * (m + 1))) :
    pivotStep M target i 1 = M i 1 := by
  rw [pivotStep_skew M hM target 1 i,
    pivotStep_sourceRow M hM target htarget i, hM 1 i]

/-- Other targets have their first-row entry unchanged by a step. -/
theorem pivotStep_firstRow_of_ne_target
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target : Fin (2 * (m + 1))) (htarget : target ≠ 0)
    (j : Fin (2 * (m + 1))) (hj : j ≠ target) :
    pivotStep M target 0 j = M 0 j := by
  rw [pivotStep_entry_formula M hM]
  simp [htarget.symm, hj]

/-- Clearing a list of distinct targets adds exactly one original
source-row/column correction for each target. In particular, the
denominator in this *whole clear* is the original pivot entry; it is
not multiplied once per target. -/
theorem pivotClearList_entry_formula
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (targets : List (Fin (2 * (m + 1)))) :
    ∀ (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K),
      (∀ i j, M j i = -M i j) →
      (∀ target ∈ targets, target ≠ 0 ∧ target ≠ 1) →
      targets.Nodup →
      ∀ i j : Fin (2 * (m + 1)),
        (pivotClearList M targets) i j =
          M i j +
            (if i ∈ targets then -(M 0 i / M 0 1) * M 1 j else 0) +
            (if j ∈ targets then -(M 0 j / M 0 1) * M i 1 else 0) := by
  induction targets with
  | nil =>
      intro M hM hvalid hnodup i j
      simp [pivotClearList]
  | cons head rest ih =>
      intro M hM hvalid hnodup i j
      have hhead0 : head ≠ 0 := (hvalid head (by simp)).1
      have hhead1 : head ≠ 1 := (hvalid head (by simp)).2
      have hrest : ∀ target ∈ rest, target ≠ 0 ∧ target ≠ 1 := by
        intro target htarget
        exact hvalid target (by simp [htarget])
      have hnot : head ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      let N := pivotStep M head
      have hN : ∀ a b, N b a = -N a b :=
        pivotStep_skew M hM head
      have hNfirst (row : Fin (2 * (m + 1))) (hrow : row ∈ rest) :
          N 0 row = M 0 row := by
        apply pivotStep_firstRow_of_ne_target M hM head hhead0 row
        intro heq
        subst row
        exact hnot hrow
      have hNpivot : N 0 1 = M 0 1 :=
        pivotStep_firstRow_of_ne_target M hM head hhead0 1 hhead1.symm
      have hNsource (row : Fin (2 * (m + 1))) :
          N 1 row = M 1 row :=
        pivotStep_sourceRow M hM head hhead1 row
      have hNcolumn (row : Fin (2 * (m + 1))) :
          N row 1 = M row 1 :=
        pivotStep_sourceColumn M hM head hhead1 row
      have hfirst :
          (if i ∈ rest then -(N 0 i / N 0 1) * N 1 j else 0) =
          (if i ∈ rest then -(M 0 i / M 0 1) * M 1 j else 0) := by
        by_cases hi : i ∈ rest
        · simp only [ite_eq_left hi, hNfirst i hi, hNpivot, hNsource j]
        · simp [hi]
      have hsecond :
          (if j ∈ rest then -(N 0 j / N 0 1) * N i 1 else 0) =
          (if j ∈ rest then -(M 0 j / M 0 1) * M i 1 else 0) := by
        by_cases hj : j ∈ rest
        · simp only [ite_eq_left hj, hNfirst j hj, hNpivot, hNcolumn i]
        · simp [hj]
      have hsplitFirst :
          (if i = head then -(M 0 head / M 0 1) * M 1 j else 0) +
          (if i ∈ rest then -(M 0 i / M 0 1) * M 1 j else 0) =
          (if i ∈ head :: rest then -(M 0 i / M 0 1) * M 1 j else 0) := by
        by_cases hi : i = head
        · subst i
          simp [hnot]
        · simp [hi, List.mem_cons]
      have hsplitSecond :
          (if j = head then -(M 0 head / M 0 1) * M i 1 else 0) +
          (if j ∈ rest then -(M 0 j / M 0 1) * M i 1 else 0) =
          (if j ∈ head :: rest then -(M 0 j / M 0 1) * M i 1 else 0) := by
        by_cases hj : j = head
        · subst j
          simp [hnot]
        · simp [hj, List.mem_cons]
      change (pivotClearList N rest) i j = _
      rw [ih N hN hrest hrestNodup i j, hfirst, hsecond]
      change ((pivotStep M head i j + _) + _) = _
      rw [pivotStep_entry_formula M hM head i j]
      rw [← hsplitFirst, ← hsplitSecond]
      ring

/-- The canonical full clear has the skew Schur-complement entry
formula on the remaining vertices. It remains valid when the pivot
is zero, with Lean's total division convention. -/
theorem pivotClear_tail_entry_eq
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (i j : Fin (2 * m)) :
    (pivotClear M) (tailIndex m i) (tailIndex m j) =
      M (tailIndex m i) (tailIndex m j) -
        (M 0 (tailIndex m i) * M 1 (tailIndex m j) -
          M 0 (tailIndex m j) * M 1 (tailIndex m i)) / M 0 1 := by
  let targets := List.ofFn (tailIndex m)
  have hvalid : ∀ target ∈ targets, target ≠ 0 ∧ target ≠ 1 := by
    intro target ht
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨tailIndex_ne_zero m index, tailIndex_ne_one m index⟩
  have hnodup : targets.Nodup :=
    List.nodup_ofFn.mpr (tailIndex_injective m)
  have hi : tailIndex m i ∈ targets :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  have hj : tailIndex m j ∈ targets :=
    List.mem_ofFn.mpr ⟨j, rfl⟩
  have h := pivotClearList_entry_formula targets M hM
    hvalid hnodup (tailIndex m i) (tailIndex m j)
  change (pivotClear M) (tailIndex m i) (tailIndex m j) = _ at h
  simp only [ite_eq_left hi, ite_eq_left hj] at h
  rw [h, hM 1 (tailIndex m i)]
  rw [sub_div]
  ring

end SymPlGH.Algorithm.Pfaffian
