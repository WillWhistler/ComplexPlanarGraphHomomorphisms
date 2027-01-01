module

public import SymPlGH.Algorithm.Pfaffian.PivotClearClosedForm

/-!
# Pfaffians of block-diagonal skew matrices

The two blocks retain their given order. This matters for the Pfaffian's
sign convention even when the determinant is unaffected by a reordering.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- Two ordered blocks, with zero entries between them. -/
def evenBlockSum {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    Matrix (Fin (2 * (n + m))) (Fin (2 * (n + m))) K :=
  fun i j => (Matrix.fromBlocks A 0 0 B)
    (finSumFinEquiv.symm (Fin.cast (by omega) i))
    (finSumFinEquiv.symm (Fin.cast (by omega) j))

/-- The block-diagonal sum of two skew-symmetric matrices is skew-symmetric. -/
theorem evenBlockSum_skew {K : Type*} [AddGroup K] {m n : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (hA : ∀ i j, A j i = -A i j)
    (hB : ∀ i j, B j i = -B i j) :
    ∀ i j, evenBlockSum A B j i = -evenBlockSum A B i j := by
  intro i j
  unfold evenBlockSum
  generalize finSumFinEquiv.symm (Fin.cast (by omega : 2 * (n + m) = 2 * m + 2 * n) i) = a
  generalize finSumFinEquiv.symm (Fin.cast (by omega : 2 * (n + m) = 2 * m + 2 * n) j) = b
  cases a <;> cases b <;> simp [Matrix.fromBlocks]
  · exact hA _ _
  · exact hB _ _

/-- On the first block the block sum of `A` and `B` has the entries of `A`. -/
@[simp] theorem evenBlockSum_left_entry {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i j : Fin (2 * m)) :
    evenBlockSum A B
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.castAdd (2 * n) i))
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.castAdd (2 * n) j)) = A i j := by
  simp [evenBlockSum, Matrix.fromBlocks]

/-- On the second block the block sum of `A` and `B` has the entries of `B`. -/
@[simp] theorem evenBlockSum_right_entry {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i j : Fin (2 * n)) :
    evenBlockSum A B
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.natAdd (2 * m) i))
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.natAdd (2 * m) j)) = B i j := by
  simp [evenBlockSum, Matrix.fromBlocks]

/-- The block sum of `A` and `B` vanishes between the first and the second block. -/
@[simp] theorem evenBlockSum_cross_entry {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i : Fin (2 * m)) (j : Fin (2 * n)) :
    evenBlockSum A B
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.castAdd (2 * n) i))
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.natAdd (2 * m) j)) = 0 := by
  simp [evenBlockSum, Matrix.fromBlocks]

/-- The block sum of `A` and `B` vanishes between the second and the first block. -/
@[simp] theorem evenBlockSum_cross_entry_rev {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i : Fin (2 * m)) (j : Fin (2 * n)) :
    evenBlockSum A B
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.natAdd (2 * m) j))
      (Fin.cast (by omega : 2 * m + 2 * n = 2 * (n + m))
        (Fin.castAdd (2 * n) i)) = 0 := by
  simp [evenBlockSum, Matrix.fromBlocks]

private theorem tailIndex_eq_succ_succ (m : ℕ) (i : Fin (2 * m)) :
    tailIndex m i = i.succ.succ := by
  apply Fin.ext
  simp [tailIndex]

def evenTailSplit (m n : ℕ) :
    Fin (2 * m) ⊕ Fin (2 * n) ≃ Fin (2 * (n + m)) :=
  finSumFinEquiv.trans (finCongr (by omega))

def evenBlockLeftIndex (m n : ℕ) (i : Fin (2 * m)) :
    Fin (2 * (n + m)) := evenTailSplit m n (Sum.inl i)

private def evenBlockRightIndex (m n : ℕ) (i : Fin (2 * n)) :
    Fin (2 * (n + m)) := evenTailSplit m n (Sum.inr i)

private theorem evenBlockLeftIndex_injective (m n : ℕ) :
    Function.Injective (evenBlockLeftIndex m n) := by
  intro i j h
  exact Sum.inl.inj ((evenTailSplit m n).injective h)

private theorem evenBlockLeftIndex_ne_right (m n : ℕ)
    (i : Fin (2 * m)) (j : Fin (2 * n)) :
    evenBlockLeftIndex m n i ≠ evenBlockRightIndex m n j := by
  intro h
  have heq := (evenTailSplit m n).injective h
  cases heq

private theorem evenBlockLeftIndex_one (m n : ℕ) :
    evenBlockLeftIndex (m + 1) n 1 = 1 := by
  apply Fin.ext
  simp [evenBlockLeftIndex, evenTailSplit]
  · have hleft : 1 < 2 * (m + 1) := by omega
    have hright : 1 < 2 * (n + (m + 1)) := by omega
    simp [Nat.mod_eq_of_lt hleft, Nat.mod_eq_of_lt hright]

private theorem evenBlockLeftIndex_swap (m n : ℕ)
    (pivot i : Fin (2 * (m + 1))) :
    Equiv.swap (1 : Fin (2 * (n + (m + 1))))
      (evenBlockLeftIndex (m + 1) n pivot)
      (evenBlockLeftIndex (m + 1) n i) =
        evenBlockLeftIndex (m + 1) n (Equiv.swap 1 pivot i) := by
  rw [← evenBlockLeftIndex_one m n]
  exact ((evenBlockLeftIndex_injective (m + 1) n).map_swap 1 pivot i).symm

private theorem evenBlockRightIndex_swap_fixed (m n : ℕ)
    (pivot : Fin (2 * (m + 1))) (i : Fin (2 * n)) :
    Equiv.swap (1 : Fin (2 * (n + (m + 1))))
      (evenBlockLeftIndex (m + 1) n pivot)
      (evenBlockRightIndex (m + 1) n i) =
        evenBlockRightIndex (m + 1) n i := by
  rw [← evenBlockLeftIndex_one m n]
  exact Equiv.swap_apply_of_ne_of_ne
    (evenBlockLeftIndex_ne_right (m + 1) n 1 i).symm
    (evenBlockLeftIndex_ne_right (m + 1) n pivot i).symm

private theorem evenTailSplit_left_succ_succ (m n : ℕ) (i : Fin (2 * m)) :
    ((evenTailSplit m n) (Sum.inl i)).succ.succ =
      Fin.cast (by omega : 2 * (m + 1) + 2 * n = 2 * (n + (m + 1)))
        (Fin.castAdd (2 * n) i.succ.succ) := by
  apply Fin.ext
  simp [evenTailSplit]

private theorem evenTailSplit_right_succ_succ (m n : ℕ) (i : Fin (2 * n)) :
    ((evenTailSplit m n) (Sum.inr i)).succ.succ =
      Fin.cast (by omega : 2 * (m + 1) + 2 * n = 2 * (n + (m + 1)))
        (Fin.natAdd (2 * (m + 1)) i) := by
  apply Fin.ext
  simp [evenTailSplit, Fin.natAdd]
  omega

private theorem evenBlockSum_prefix_zero {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i : Fin (2 * (m + 1))) :
    evenBlockSum A B 0
      (Fin.cast (by omega : 2 * (m + 1) + 2 * n = 2 * (n + (m + 1)))
        (Fin.castAdd (2 * n) i)) = A 0 i := by
  convert evenBlockSum_left_entry A B 0 i using 1; rfl

private theorem evenBlockSum_prefix_one {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i : Fin (2 * (m + 1))) :
    evenBlockSum A B 1
      (Fin.cast (by omega : 2 * (m + 1) + 2 * n = 2 * (n + (m + 1)))
        (Fin.castAdd (2 * n) i)) = A 1 i := by
  convert evenBlockSum_left_entry A B 1 i using 1; rfl

private theorem evenBlockSum_prefix_zero_one {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    evenBlockSum A B 0 1 = A 0 1 := by
  convert evenBlockSum_left_entry A B 0 1 using 1; rfl

private theorem evenBlockSum_cross_zero {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i : Fin (2 * n)) :
    evenBlockSum A B 0
      (Fin.cast (by omega : 2 * (m + 1) + 2 * n = 2 * (n + (m + 1)))
        (Fin.natAdd (2 * (m + 1)) i)) = 0 := by
  convert evenBlockSum_cross_entry A B 0 i using 1; rfl

private theorem evenBlockSum_cross_one {K : Type*} [Zero K] {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i : Fin (2 * n)) :
    evenBlockSum A B 1
      (Fin.cast (by omega : 2 * (m + 1) + 2 * n = 2 * (n + (m + 1)))
        (Fin.natAdd (2 * (m + 1)) i)) = 0 := by
  convert evenBlockSum_cross_entry A B 1 i using 1; rfl

/-- Clearing a pivot inside the first block leaves the second block and
all cross-block zero entries unchanged. -/
theorem evenBlockSum_pivot_tail {K : Type*} [Field K] [CharZero K]
    {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (hA : ∀ i j, A j i = -A i j)
    (hB : ∀ i j, B j i = -B i j) :
    (fun i j : Fin (2 * (n + m)) =>
      (pivotClear (m := n + m) (evenBlockSum (m := m + 1) A B))
        i.succ.succ j.succ.succ) =
      evenBlockSum (m := m)
        (fun i j : Fin (2 * m) => (pivotClear A) i.succ.succ j.succ.succ)
        B := by
  let M := evenBlockSum (m := m + 1) A B
  have hM : ∀ i j, M j i = -M i j := evenBlockSum_skew A B hA hB
  have hformulaM (i j : Fin (2 * (n + m))) :
      (pivotClear M) i.succ.succ j.succ.succ =
        M i.succ.succ j.succ.succ -
          (M 0 i.succ.succ * M 1 j.succ.succ -
            M 0 j.succ.succ * M 1 i.succ.succ) / M 0 1 := by
    simpa only [tailIndex_eq_succ_succ] using
      pivotClear_tail_entry_eq M hM i j
  have hformulaA (i j : Fin (2 * m)) :
      (pivotClear A) i.succ.succ j.succ.succ =
        A i.succ.succ j.succ.succ -
          (A 0 i.succ.succ * A 1 j.succ.succ -
            A 0 j.succ.succ * A 1 i.succ.succ) / A 0 1 := by
    simpa only [tailIndex_eq_succ_succ] using
      pivotClear_tail_entry_eq A hA i j
  let e := evenTailSplit m n
  funext i j
  obtain ⟨si, rfl⟩ := e.surjective i
  obtain ⟨sj, rfl⟩ := e.surjective j
  cases si with
  | inl ii =>
    cases sj with
    | inl jj =>
      rw [hformulaM]
      simp only [e, evenTailSplit_left_succ_succ]
      simp [M, evenTailSplit, evenBlockSum_prefix_zero,
        evenBlockSum_prefix_one, evenBlockSum_prefix_zero_one, hformulaA]
      exact (evenBlockSum_left_entry (m := m) (n := n)
        (fun i j : Fin (2 * m) =>
          A i.succ.succ j.succ.succ -
            (A 0 i.succ.succ * A 1 j.succ.succ -
              A 0 j.succ.succ * A 1 i.succ.succ) / A 0 1) B ii jj).symm
    | inr jj =>
      rw [hformulaM]
      simp only [e, evenTailSplit_left_succ_succ,
        evenTailSplit_right_succ_succ]
      simp [M, evenTailSplit, evenBlockSum_prefix_zero,
        evenBlockSum_prefix_one, evenBlockSum_cross_zero,
        evenBlockSum_cross_one, evenBlockSum_prefix_zero_one]
      exact (evenBlockSum_cross_entry (m := m) (n := n)
        (fun i j : Fin (2 * m) =>
          (pivotClear A) i.succ.succ j.succ.succ) B ii jj).symm
  | inr ii =>
    cases sj with
    | inl jj =>
      rw [hformulaM]
      simp only [e, evenTailSplit_left_succ_succ,
        evenTailSplit_right_succ_succ]
      simp [M, evenTailSplit, evenBlockSum_prefix_zero,
        evenBlockSum_prefix_one, evenBlockSum_cross_zero,
        evenBlockSum_cross_one, evenBlockSum_prefix_zero_one]
      exact (evenBlockSum_cross_entry_rev (m := m) (n := n)
        (fun i j : Fin (2 * m) =>
          (pivotClear A) i.succ.succ j.succ.succ) B jj ii).symm
    | inr jj =>
      rw [hformulaM]
      simp only [e, evenTailSplit_right_succ_succ]
      simp [M, evenTailSplit, evenBlockSum_cross_zero,
        evenBlockSum_cross_one, evenBlockSum_prefix_zero_one]
      exact (evenBlockSum_right_entry (m := m) (n := n)
        (fun i j : Fin (2 * m) =>
          (pivotClear A) i.succ.succ j.succ.succ) B ii jj).symm

/-- The induction step when the first block already has a nonzero
leading pivot. The arbitrary-pivot case is reduced to this step by an
even-block relabelling. -/
theorem pfaffian_evenBlockSum_firstPivot
    {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (hA : ∀ i j, A j i = -A i j)
    (hB : ∀ i j, B j i = -B i j)
    (hp : A 0 1 ≠ 0)
    (ih : ∀ C : Matrix (Fin (2 * m)) (Fin (2 * m)) K,
      (∀ i j, C j i = -C i j) →
      pfaffian (evenBlockSum C B) = pfaffian C * pfaffian B) :
    pfaffian (evenBlockSum A B) = pfaffian A * pfaffian B := by
  let M := evenBlockSum (m := m + 1) A B
  let C : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
    fun i j => (pivotClear A) i.succ.succ j.succ.succ
  have hM : ∀ i j, M j i = -M i j := evenBlockSum_skew A B hA hB
  have hC : ∀ i j, C j i = -C i j := by
    intro i j
    exact pivotClear_skew A hA i.succ.succ j.succ.succ
  have hpM : M 0 1 ≠ 0 := by
    simpa only [M, evenBlockSum_prefix_zero_one] using hp
  calc
    pfaffian M = M 0 1 *
        pfaffian (fun i j : Fin (2 * (n + m)) =>
          (pivotClear M) i.succ.succ j.succ.succ) :=
      pfaffian_pivot_recurrence M hM hpM
    _ = A 0 1 * pfaffian (evenBlockSum C B) := by
      rw [evenBlockSum_pivot_tail A B hA hB]
      change evenBlockSum (m := m + 1) A B 0 1 *
        pfaffian (evenBlockSum C B) = _
      rw [evenBlockSum_prefix_zero_one]
    _ = A 0 1 * (pfaffian C * pfaffian B) := by rw [ih C hC]
    _ = pfaffian A * pfaffian B := by
      rw [pfaffian_pivot_recurrence A hA hp]
      change A 0 1 * (pfaffian C * pfaffian B) =
        (A 0 1 * pfaffian C) * pfaffian B
      ring

/-- Swapping a pivot wholly inside the first block commutes with forming
the ordered direct sum. -/
theorem evenBlockSum_relabel_first_swap {K : Type*} [Zero K]
    {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (pivot : Fin (2 * (m + 1))) :
    relabel (evenBlockSum (m := m + 1) A B)
      (Equiv.swap 1 (evenBlockLeftIndex (m + 1) n pivot)) =
    evenBlockSum (m := m + 1) (relabel A (Equiv.swap 1 pivot)) B := by
  let e := evenTailSplit (m + 1) n
  let σA := Equiv.swap (1 : Fin (2 * (m + 1))) pivot
  let σM := Equiv.swap (1 : Fin (2 * (n + (m + 1))))
    (evenBlockLeftIndex (m + 1) n pivot)
  funext i j
  obtain ⟨si, rfl⟩ := e.surjective i
  obtain ⟨sj, rfl⟩ := e.surjective j
  cases si with
  | inl ii =>
    cases sj with
    | inl jj =>
      change evenBlockSum (m := m + 1) A B
        (σM (evenBlockLeftIndex (m + 1) n ii))
        (σM (evenBlockLeftIndex (m + 1) n jj)) =
          evenBlockSum (m := m + 1) (relabel A σA) B
            (evenBlockLeftIndex (m + 1) n ii)
            (evenBlockLeftIndex (m + 1) n jj)
      rw [evenBlockLeftIndex_swap, evenBlockLeftIndex_swap]
      simp [evenBlockLeftIndex, evenTailSplit, relabel, σA]
    | inr jj =>
      change evenBlockSum (m := m + 1) A B
        (σM (evenBlockLeftIndex (m + 1) n ii))
        (σM (evenBlockRightIndex (m + 1) n jj)) =
          evenBlockSum (m := m + 1) (relabel A σA) B
            (evenBlockLeftIndex (m + 1) n ii)
            (evenBlockRightIndex (m + 1) n jj)
      rw [evenBlockLeftIndex_swap, evenBlockRightIndex_swap_fixed]
      simp [evenBlockLeftIndex, evenBlockRightIndex, evenTailSplit]
  | inr ii =>
    cases sj with
    | inl jj =>
      change evenBlockSum (m := m + 1) A B
        (σM (evenBlockRightIndex (m + 1) n ii))
        (σM (evenBlockLeftIndex (m + 1) n jj)) =
          evenBlockSum (m := m + 1) (relabel A σA) B
            (evenBlockRightIndex (m + 1) n ii)
            (evenBlockLeftIndex (m + 1) n jj)
      rw [evenBlockRightIndex_swap_fixed, evenBlockLeftIndex_swap]
      simp [evenBlockLeftIndex, evenBlockRightIndex, evenTailSplit]
    | inr jj =>
      change evenBlockSum (m := m + 1) A B
        (σM (evenBlockRightIndex (m + 1) n ii))
        (σM (evenBlockRightIndex (m + 1) n jj)) =
          evenBlockSum (m := m + 1) (relabel A σA) B
            (evenBlockRightIndex (m + 1) n ii)
            (evenBlockRightIndex (m + 1) n jj)
      rw [evenBlockRightIndex_swap_fixed, evenBlockRightIndex_swap_fixed]
      simp [evenBlockRightIndex, evenTailSplit]

private theorem evenBlockSwap_sign (m n : ℕ)
    (pivot : Fin (2 * (m + 1))) :
    Equiv.Perm.sign
      (Equiv.swap (1 : Fin (2 * (n + (m + 1))))
        (evenBlockLeftIndex (m + 1) n pivot)) =
      Equiv.Perm.sign (Equiv.swap (1 : Fin (2 * (m + 1))) pivot) := by
  by_cases hp : pivot = 1
  · subst pivot
    simp [evenBlockLeftIndex_one]
  · have hpM : evenBlockLeftIndex (m + 1) n pivot ≠ 1 := by
      rw [← evenBlockLeftIndex_one m n]
      exact (evenBlockLeftIndex_injective (m + 1) n).ne hp
    rw [Equiv.Perm.sign_swap hpM.symm, Equiv.Perm.sign_swap (Ne.symm hp)]

private theorem pfaffian_zero_first_row {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (hrow : ∀ j, M 0 j = 0) : pfaffian M = 0 := by
  rw [pfaffian_isolated M hM (fun j _ => hrow j), hrow 1, zero_mul]

private theorem evenBlockSum_zero_first_row {K : Type*} [Zero K]
    {m n : ℕ}
    (A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (hrow : ∀ j, A 0 j = 0) :
    ∀ j, evenBlockSum (m := m + 1) A B 0 j = 0 := by
  intro j
  let e := evenTailSplit (m + 1) n
  obtain ⟨s, rfl⟩ := e.surjective j
  cases s with
  | inl i =>
    change evenBlockSum (m := m + 1) A B 0
      (evenBlockLeftIndex (m + 1) n i) = 0
    rw [show evenBlockSum (m := m + 1) A B 0
        (evenBlockLeftIndex (m + 1) n i) = A 0 i from by
      simpa [evenBlockLeftIndex, evenTailSplit] using
        evenBlockSum_prefix_zero A B i]
    exact hrow i
  | inr i =>
    change evenBlockSum (m := m + 1) A B 0
      (evenBlockRightIndex (m + 1) n i) = 0
    simpa [evenBlockRightIndex, evenTailSplit] using
      evenBlockSum_cross_zero A B i

/-- The Pfaffian of the empty matrix is one. -/
@[simp] theorem pfaffian_fin_zero {K : Type*} [Field K]
    (M : Matrix (Fin 0) (Fin 0) K) : pfaffian M = 1 := by
  simp [pfaffian]

/-- Reindexing along a cast `Fin p = Fin q` does not change the Pfaffian. -/
theorem pfaffian_fin_cast {K : Type*} [Field K] {p q : ℕ}
    (h : p = q) (M : Matrix (Fin p) (Fin p) K) :
    pfaffian (fun i j : Fin q => M (Fin.cast h.symm i) (Fin.cast h.symm j)) =
      pfaffian M := by
  cases h
  rfl

/-- The block sum with an empty first block is the second matrix. -/
@[simp] theorem evenBlockSum_zero_left {K : Type*} [Zero K] {n : ℕ}
    (A : Matrix (Fin 0) (Fin 0) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    evenBlockSum (m := 0) A B = B := by
  funext i j
  have hi : finSumFinEquiv.symm
      (Fin.cast (by omega : 2 * (n + 0) = 0 + 2 * n) i) = Sum.inr i := by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [Fin.natAdd]
  have hj : finSumFinEquiv.symm
      (Fin.cast (by omega : 2 * (n + 0) = 0 + 2 * n) j) = Sum.inr j := by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [Fin.natAdd]
  simp [evenBlockSum, Matrix.fromBlocks, hi, hj]

/-- The block sum with an empty second block is the first matrix, reindexed. -/
@[simp] theorem evenBlockSum_zero_right {K : Type*} [Zero K] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (B : Matrix (Fin 0) (Fin 0) K) :
    evenBlockSum (n := 0) A B =
      fun i j => A (Fin.cast (by omega : 2 * (0 + m) = 2 * m) i)
        (Fin.cast (by omega : 2 * (0 + m) = 2 * m) j) := by
  funext i j
  have hi : finSumFinEquiv.symm
      (Fin.cast (by omega : 2 * (0 + m) = 2 * m + 0) i) =
        Sum.inl (Fin.cast (by omega : 2 * (0 + m) = 2 * m) i) := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  have hj : finSumFinEquiv.symm
      (Fin.cast (by omega : 2 * (0 + m) = 2 * m + 0) j) =
        Sum.inl (Fin.cast (by omega : 2 * (0 + m) = 2 * m) j) := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    apply Fin.ext
    rfl
  simp [evenBlockSum, Matrix.fromBlocks, hi, hj]

/-- On the first two indices the block sum of a `2 × 2` block with `B` has the entries of the
    block. -/
@[simp] theorem evenBlockSum_pair_entry {K : Type*} [Zero K] {n : ℕ}
    (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i j : Fin 2) :
    evenBlockSum (m := 1) A B
      (Fin.cast (by omega : 2 + 2 * n = 2 * (n + 1)) (Fin.castAdd (2 * n) i))
      (Fin.cast (by omega : 2 + 2 * n = 2 * (n + 1)) (Fin.castAdd (2 * n) j)) = A i j := by
  simp [evenBlockSum, Matrix.fromBlocks]

/-- Beyond the first two indices the block sum of a `2 × 2` block with `B` has the entries of `B`. -/
@[simp] theorem evenBlockSum_tail_entry {K : Type*} [Zero K] {n : ℕ}
    (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (i j : Fin (2 * n)) :
    evenBlockSum (m := 1) A B i.succ.succ j.succ.succ = B i j := by
  have hi : (Fin.cast (by omega : 2 * (n + 1) = 2 + 2 * n)
      i.succ.succ) = Fin.natAdd 2 i := by
    apply Fin.ext
    simp [Fin.natAdd]
    omega
  have hj : (Fin.cast (by omega : 2 * (n + 1) = 2 + 2 * n)
      j.succ.succ) = Fin.natAdd 2 j := by
    apply Fin.ext
    simp [Fin.natAdd]
    omega
  simp [evenBlockSum, Matrix.fromBlocks, hi, hj]

/-- The first ordered pair factors from any even skew tail. -/
theorem pfaffian_evenBlockSum_pair {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (A : Matrix (Fin 2) (Fin 2) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    (hA : ∀ i j, A j i = -A i j)
    (hB : ∀ i j, B j i = -B i j) :
    pfaffian (evenBlockSum (m := 1) A B) = A 0 1 * pfaffian B := by
  have hdiag : A 0 0 = 0 := by
    have h := hA 0 0
    have htwo : (2 : K) * A 0 0 = 0 := by linear_combination h
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hrow : ∀ j : Fin (2 * (n + 1)), j ≠ 1 →
      evenBlockSum (m := 1) A B 0 j = 0 := by
    intro j hj
    let j' : Fin (2 + 2 * n) :=
      Fin.cast (by omega : 2 * (n + 1) = 2 + 2 * n) j
    cases hcase : finSumFinEquiv.symm j' with
    | inl i =>
      fin_cases i
      · have hj0 : j = 0 := by
          apply Fin.ext
          have heq : j' = Fin.castAdd (2 * n) (0 : Fin 2) := by
            calc
              j' = finSumFinEquiv (finSumFinEquiv.symm j') :=
                (Equiv.apply_symm_apply _ _).symm
              _ = _ := by simp [hcase]
          have := congrArg Fin.val heq
          simp [j'] at this
          omega
        subst j
        calc
          evenBlockSum (m := 1) A B 0 0 = A 0 0 := by
            convert evenBlockSum_pair_entry A B 0 0 using 1; rfl
          _ = 0 := hdiag
      · have hj1 : j = 1 := by
          apply Fin.ext
          have heq : j' = Fin.castAdd (2 * n) (1 : Fin 2) := by
            calc
              j' = finSumFinEquiv (finSumFinEquiv.symm j') :=
                (Equiv.apply_symm_apply _ _).symm
              _ = _ := by simp [hcase]
          have := congrArg Fin.val heq
          change j.val = 1 at this
          fin_omega
        exact (hj hj1).elim
    | inr i =>
      have hright : finSumFinEquiv.symm
          (Fin.cast (by omega : 2 * (n + 1) = 2 + 2 * n) j) = Sum.inr i := by
        simpa [j'] using hcase
      have hleft : finSumFinEquiv.symm (0 : Fin (2 + 2 * n)) = Sum.inl 0 := rfl
      simp [evenBlockSum, Matrix.fromBlocks, hright, hleft]
  have hminor : (fun i j : Fin (2 * n) =>
      evenBlockSum (m := 1) A B i.succ.succ j.succ.succ) = B := by
    funext i j
    exact evenBlockSum_tail_entry A B i j
  rw [pfaffian_isolated _ (evenBlockSum_skew A B hA hB) hrow,
    hminor]
  have h01 : evenBlockSum (m := 1) A B 0 1 = A 0 1 := by
    convert evenBlockSum_pair_entry A B 0 1 using 1; rfl
  rw [h01]

/-- The Pfaffian of a skew-symmetric `2 × 2` matrix is its `(0, 1)` entry. -/
theorem pfaffian_fin_two {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ i j, A j i = -A i j) : pfaffian A = A 0 1 := by
  let B : Matrix (Fin 0) (Fin 0) K := 0
  have hB : ∀ i j, B j i = -B i j := by
    intro i
    exact i.elim0
  have h := pfaffian_evenBlockSum_pair (n := 0) A B hA hB
  rw [evenBlockSum_zero_right,
    pfaffian_fin_cast (by omega : 2 = 2 * (0 + 1)) A,
    pfaffian_fin_zero, mul_one] at h
  exact h

/-- Both empty-block cases obey the product law. -/
theorem pfaffian_evenBlockSum_zero_left {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin 0) (Fin 0) K)
    (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K) :
    pfaffian (evenBlockSum (m := 0) A B) = pfaffian A * pfaffian B := by
  simp

/-- The Pfaffian of an ordered direct sum of two even skew matrices is
the product of their Pfaffians. Empty blocks are included. -/
theorem pfaffian_evenBlockSum {K : Type*} [Field K] [CharZero K] :
    ∀ (m n : ℕ)
      (A : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
      (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K),
      (∀ i j, A j i = -A i j) →
      (∀ i j, B j i = -B i j) →
      pfaffian (evenBlockSum A B) = pfaffian A * pfaffian B := by
  intro m
  induction m with
  | zero =>
    intro n A B _ _
    exact pfaffian_evenBlockSum_zero_left A B
  | succ m ih =>
    intro n A B hA hB
    by_cases hrow : ∃ pivot : Fin (2 * (m + 1)),
        pivot ≠ 0 ∧ A 0 pivot ≠ 0
    · obtain ⟨pivot, hpivot0, hpivotNZ⟩ := hrow
      let σA : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap 1 pivot
      let σM : Equiv.Perm (Fin (2 * (n + (m + 1)))) :=
        Equiv.swap 1 (evenBlockLeftIndex (m + 1) n pivot)
      let A' := relabel A σA
      have hσzero : σA 0 = 0 := by
        change Equiv.swap (1 : Fin (2 * (m + 1))) pivot 0 = 0
        exact Equiv.swap_apply_of_ne_of_ne (by simp) hpivot0.symm
      have hσone : σA 1 = pivot := by simp [σA]
      have hA' : ∀ i j, A' j i = -A' i j := relabel_skew A hA σA
      have hpivot' : A' 0 1 ≠ 0 := by
        simpa only [A', relabel, hσzero, hσone] using hpivotNZ
      have hprod' :
          pfaffian (evenBlockSum A' B) = pfaffian A' * pfaffian B :=
        pfaffian_evenBlockSum_firstPivot A' B hA' hB hpivot'
          (fun C hC => ih n C B hC hB)
      let M := evenBlockSum (m := m + 1) A B
      calc
        pfaffian M = ((Equiv.Perm.sign σM : ℤ) : K) *
            pfaffian (relabel M σM) :=
          pfaffian_eq_sign_mul_relabel M σM
        _ = ((Equiv.Perm.sign σA : ℤ) : K) *
            pfaffian (evenBlockSum A' B) := by
          rw [show relabel M σM = evenBlockSum A' B from
            evenBlockSum_relabel_first_swap A B pivot,
            evenBlockSwap_sign m n pivot]
        _ = ((Equiv.Perm.sign σA : ℤ) : K) *
            (pfaffian A' * pfaffian B) := by rw [hprod']
        _ = pfaffian A * pfaffian B := by
          rw [← mul_assoc]
          exact congrArg (fun x : K => x * pfaffian B)
            (pfaffian_eq_sign_mul_relabel A σA).symm
    · have hzeroA : ∀ j, A 0 j = 0 := by
        intro j
        by_cases hj : j = 0
        · subst j
          exact skew_diagonal_zero A hA 0
        · by_contra hne
          exact hrow ⟨j, hj, hne⟩
      have hzeroM := evenBlockSum_zero_first_row A B hzeroA
      have hM : ∀ i j, evenBlockSum (m := m + 1) A B j i =
          -evenBlockSum (m := m + 1) A B i j :=
        evenBlockSum_skew A B hA hB
      rw [pfaffian_zero_first_row A hA hzeroA,
        pfaffian_zero_first_row (m := n + m)
          (evenBlockSum (m := m + 1) A B) hM hzeroM]
      simp

end

end SymPlGH.Algorithm.Pfaffian
