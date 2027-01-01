module

public import SymPlGH.Algorithm.Pfaffian.GeneralRowAddition

/-!
# Clearing one Pfaffian pivot

When entry `(0,1)` is nonzero, simultaneous row/column additions clear
every other entry of row zero.  The resulting matrix has an isolated
first pair, so its Pfaffian reduces to that pivot times the Pfaffian of
the remaining submatrix.  This gives the algebraic recurrence needed by
a polynomial-time skew elimination program.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- The tail vertices, numbered after the distinguished pair `0,1`. -/
def tailIndex (m : ℕ) (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  ⟨i.val + 2, by have := i.isLt; omega⟩

/-- The tail index embedding is injective. -/
theorem tailIndex_injective (m : ℕ) : Function.Injective (tailIndex m) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [tailIndex, Fin.val_mk] at hv
  omega

/-- A tail index is not `0`. -/
@[simp] theorem tailIndex_ne_zero (m : ℕ) (i : Fin (2 * m)) :
    tailIndex m i ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  simp [tailIndex] at hv

/-- A tail index is not `1`. -/
@[simp] theorem tailIndex_ne_one (m : ℕ) (i : Fin (2 * m)) :
    tailIndex m i ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [tailIndex, Fin.val_mk, Fin.val_one] at hv
  omega

/-- One elementary pivot step clears the selected tail entry of row zero. -/
def pivotStep {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (target : Fin (2 * (m + 1))) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
  rowColAdd M target 1 (-(M 0 target / M 0 1))

/-- The pivot step keeps a skew-symmetric matrix skew-symmetric. -/
theorem pivotStep_skew {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target i j : Fin (2 * (m + 1))) :
    pivotStep M target j i = -pivotStep M target i j :=
  rowColAdd_skew M hM target 1 _ i j

/-- A pivot step does not change the Pfaffian. -/
theorem pivotStep_pfaffian {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target : Fin (2 * (m + 1))) (htarget : target ≠ 1) :
    pfaffian (pivotStep M target) = pfaffian M :=
  pfaffian_rowColAdd M hM target 1 htarget _

/-- A pivot step leaves the entries away from the target row and column unchanged. -/
theorem pivotStep_preserves_off_target {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (target i j : Fin (2 * (m + 1)))
    (hi : i ≠ target) (hj : j ≠ target) :
    pivotStep M target i j = M i j :=
  rowColAdd_off_target M target 1 i j _ hi hj

/-- A pivot step clears the `(0, target)` entry. -/
theorem pivotStep_clears {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target : Fin (2 * (m + 1))) (hzero : target ≠ 0)
    (hpivot : M 0 1 ≠ 0) :
    pivotStep M target 0 target = 0 := by
  have hskew := pivotStep_skew M hM target 0 target
  have hrow := rowColAdd_target M target 1 0 (-(M 0 target / M 0 1))
  simp only [ite_eq_right hzero.symm] at hrow
  change pivotStep M target target 0 =
    M target 0 + -(M 0 target / M 0 1) * M 1 0 at hrow
  have hcol : pivotStep M target 0 target =
      -(pivotStep M target target 0) := by
    rw [hskew]
    simp
  rw [hcol, hrow, hM 0 target, hM 0 1]
  field_simp
  ring

/-- Repeatedly clear a finite list of tail vertices. -/
def pivotClearList {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (targets : List (Fin (2 * (m + 1)))) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
  targets.foldl pivotStep M

/-- The canonical complete clear visits every vertex after the first two. -/
def pivotClear {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
  pivotClearList M (List.ofFn (tailIndex m))

/-- Clearing other target vertices preserves a fixed entry in row zero. -/
theorem pivotClearList_preserves_entry
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (targets : List (Fin (2 * (m + 1))))
    (hvalid : ∀ target ∈ targets, target ≠ 0)
    (k : Fin (2 * (m + 1))) (habsent : k ∉ targets) :
    (pivotClearList M targets) 0 k = M 0 k := by
  induction targets generalizing M with
  | nil => rfl
  | cons target rest ih =>
      have htarget : target ≠ 0 := hvalid target (by simp)
      have hrest : ∀ t ∈ rest, t ≠ 0 := by
        intro t ht
        exact hvalid t (by simp [ht])
      have hk : k ≠ target := by
        intro h
        exact habsent (by simp [h])
      have habsentRest : k ∉ rest := by
        intro h
        exact habsent (by simp [h])
      change (pivotClearList (pivotStep M target) rest) 0 k = M 0 k
      calc
        _ = (pivotStep M target) 0 k := ih (pivotStep M target) hrest habsentRest
        _ = M 0 k := pivotStep_preserves_off_target M target 0 k
          htarget.symm hk

/-- The full clear preserves the distinguished pivot entry. -/
theorem pivotClear_preserves_pivot
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K) :
    (pivotClear M) 0 1 = M 0 1 := by
  apply pivotClearList_preserves_entry M (List.ofFn (tailIndex m))
  · intro target ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact tailIndex_ne_zero m i
  · intro h
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    exact tailIndex_ne_one m i hi

/-- Clearing a list of targets keeps a matrix skew. -/
theorem pivotClearList_skew
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (targets : List (Fin (2 * (m + 1))))
    (i j : Fin (2 * (m + 1))) :
    (pivotClearList M targets) j i = -(pivotClearList M targets) i j := by
  induction targets generalizing M with
  | nil => exact hM i j
  | cons target rest ih =>
      change (pivotClearList (pivotStep M target) rest) j i =
        -(pivotClearList (pivotStep M target) rest) i j
      exact ih (pivotStep M target) (pivotStep_skew M hM target)

/-- Clearing the first pivot of a skew-symmetric matrix keeps it skew-symmetric. -/
theorem pivotClear_skew
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (i j : Fin (2 * (m + 1))) :
    (pivotClear M) j i = -(pivotClear M) i j :=
  pivotClearList_skew M hM _ i j

/-- Clearing a list of targets does not change the Pfaffian. -/
theorem pivotClearList_pfaffian
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (targets : List (Fin (2 * (m + 1))))
    (hvalid : ∀ target ∈ targets, target ≠ 1) :
    pfaffian (pivotClearList M targets) = pfaffian M := by
  induction targets generalizing M with
  | nil => rfl
  | cons target rest ih =>
      have htarget : target ≠ 1 := hvalid target (by simp)
      have hrest : ∀ t ∈ rest, t ≠ 1 := by
        intro t ht
        exact hvalid t (by simp [ht])
      change pfaffian (pivotClearList (pivotStep M target) rest) = pfaffian M
      calc
        _ = pfaffian (pivotStep M target) :=
          ih (pivotStep M target) (pivotStep_skew M hM target) hrest
        _ = pfaffian M := pivotStep_pfaffian M hM target htarget

/-- Pivot clearing does not change the Pfaffian. -/
theorem pivotClear_pfaffian
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j) :
    pfaffian (pivotClear M) = pfaffian M := by
  apply pivotClearList_pfaffian M hM (List.ofFn (tailIndex m))
  intro target ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact tailIndex_ne_one m i

/-- Clearing a list of targets clears the first-row entries at those targets. -/
theorem pivotClearList_clears_targets
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hpivot : M 0 1 ≠ 0)
    (targets : List (Fin (2 * (m + 1))))
    (hzero : ∀ target ∈ targets, target ≠ 0)
    (hone : ∀ target ∈ targets, target ≠ 1)
    (hnodup : targets.Nodup)
    (target : Fin (2 * (m + 1))) (hmem : target ∈ targets) :
    (pivotClearList M targets) 0 target = 0 := by
  induction targets generalizing M with
  | nil => cases hmem
  | cons head rest ih =>
      have hhead0 : head ≠ 0 := hzero head (by simp)
      have hhead1 : head ≠ 1 := hone head (by simp)
      have hrest0 : ∀ t ∈ rest, t ≠ 0 := by
        intro t ht
        exact hzero t (by simp [ht])
      have hrest1 : ∀ t ∈ rest, t ≠ 1 := by
        intro t ht
        exact hone t (by simp [ht])
      have hheadAbsent : head ∉ rest := (List.nodup_cons.mp hnodup).1
      have hrestNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
      change (pivotClearList (pivotStep M head) rest) 0 target = 0
      rcases List.mem_cons.mp hmem with heq | hrestMem
      · subst target
        rw [pivotClearList_preserves_entry (pivotStep M head) rest
          hrest0 head hheadAbsent]
        exact pivotStep_clears M hM head hhead0 hpivot
      · have hpivot' : (pivotStep M head) 0 1 ≠ 0 := by
          rw [pivotStep_preserves_off_target M head 0 1
            hhead0.symm hhead1.symm]
          exact hpivot
        exact ih (pivotStep M head)
          (pivotStep_skew M hM head) hpivot'
          hrest0 hrest1 hrestNodup hrestMem

/-- After pivot clearing the first row vanishes on the tail indices. -/
theorem pivotClear_tail_zero
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hpivot : M 0 1 ≠ 0)
    (i : Fin (2 * m)) :
    (pivotClear M) 0 (tailIndex m i) = 0 := by
  apply pivotClearList_clears_targets M hM hpivot
    (List.ofFn (tailIndex m))
  · intro target ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact tailIndex_ne_zero m j
  · intro target ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact tailIndex_ne_one m j
  · exact List.nodup_ofFn.mpr (tailIndex_injective m)
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Every index other than `0` and `1` is a tail index. -/
theorem exists_tailIndex_of_ne_zero_one
    (m : ℕ) (j : Fin (2 * (m + 1)))
    (hzero : j ≠ 0) (hone : j ≠ 1) :
    ∃ i : Fin (2 * m), tailIndex m i = j := by
  have hval0 : j.val ≠ 0 := by
    intro h
    exact hzero (Fin.ext h)
  have hval1 : j.val ≠ 1 := by
    intro h
    apply hone
    apply Fin.ext
    have hsize : 1 < 2 * (m + 1) := by omega
    simpa only [Fin.val_one, Nat.mod_eq_of_lt hsize] using h
  refine ⟨⟨j.val - 2, by have := j.isLt; omega⟩, ?_⟩
  apply Fin.ext
  simp only [tailIndex, Fin.val_mk]
  omega

/-- After clearing, row zero has no entries outside the pivot pair. -/
theorem pivotClear_isolated
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hpivot : M 0 1 ≠ 0)
    (j : Fin (2 * (m + 1))) (hj : j ≠ 1) :
    (pivotClear M) 0 j = 0 := by
  by_cases hzero : j = 0
  · subst j
    exact skew_diagonal_zero (pivotClear M)
      (pivotClear_skew M hM) 0
  · obtain ⟨i, rfl⟩ := exists_tailIndex_of_ne_zero_one m j hzero hj
    exact pivotClear_tail_zero M hM hpivot i

/-- One certified nonzero-pivot recurrence. The submatrix is read from
the explicitly cleared matrix, so the update is an executable algebraic
expression rather than an existential Schur complement. -/
theorem pfaffian_pivot_recurrence
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hpivot : M 0 1 ≠ 0) :
    pfaffian M = M 0 1 *
      pfaffian (fun i j : Fin (2 * m) =>
        pivotClear M i.succ.succ j.succ.succ) := by
  calc
    pfaffian M = pfaffian (pivotClear M) :=
      (pivotClear_pfaffian M hM).symm
    _ = (pivotClear M) 0 1 *
        pfaffian (fun i j : Fin (2 * m) =>
          pivotClear M i.succ.succ j.succ.succ) :=
      pfaffian_isolated (pivotClear M)
        (pivotClear_skew M hM)
        (pivotClear_isolated M hM hpivot)
    _ = M 0 1 *
        pfaffian (fun i j : Fin (2 * m) =>
          pivotClear M i.succ.succ j.succ.succ) := by
      rw [pivotClear_preserves_pivot]

end

end SymPlGH.Algorithm.Pfaffian
