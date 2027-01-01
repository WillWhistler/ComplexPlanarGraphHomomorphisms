module

public import SymPlGH.Algorithm.Pfaffian.RowOperations

/-!
# Pfaffian invariance under a relabelled row addition

The first-row operation can act at any vertex after a simultaneous
permutation of rows and columns. This is the matrix operation needed by
Pfaffian pivot elimination. The source row is distinct from the target row.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section

/-- Simultaneous permutation of row and column labels. -/
def relabel {K : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  fun i j => M (σ i) (σ j)

/-- Simultaneously permuting the rows and columns of a skew-symmetric matrix gives a skew-symmetric
    matrix. -/
theorem relabel_skew {K : Type*} [AddGroup K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ i j, M j i = -M i j)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    relabel M σ j i = -relabel M σ i j :=
  hM (σ i) (σ j)

/-- The inverse form of the relabelling sign law. -/
theorem pfaffian_eq_sign_mul_relabel
    {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) :
    pfaffian M = (Equiv.Perm.sign σ : ℤ) * pfaffian (relabel M σ) := by
  have hsign : ((Equiv.Perm.sign σ : ℤ) : K) *
      ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs]
  rw [show pfaffian (relabel M σ) =
      (Equiv.Perm.sign σ : ℤ) * pfaffian M from reindex M σ]
  rw [← mul_assoc, hsign, one_mul]

/-- Add `t` times row `r` to row zero, apply the matching column
operation, then restore the original vertex labels. The operation is
specified in coordinates using only field addition and multiplication. -/
def relabelledRowAddition {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (r : Fin (2 * (m + 1))) (t : K) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
  let N := relabel M σ
  relabel
    (replaceFirst N
      (fun j => if j = 0 then 0 else N 0 j + t * N r j))
    σ.symm

/-- The relabelled row addition keeps a matrix skew. -/
theorem relabelledRowAddition_skew
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (r : Fin (2 * (m + 1))) (t : K) (i j : Fin (2 * (m + 1))) :
    relabelledRowAddition M σ r t j i =
      -relabelledRowAddition M σ r t i j := by
  unfold relabelledRowAddition
  apply relabel_skew
  apply replaceFirst_skew
  · exact relabel_skew M hM σ
  · simp

/-- The selected target row changes by exactly `t` times the selected
source row, except that its diagonal entry remains zero. -/
theorem relabelledRowAddition_target
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (r j : Fin (2 * (m + 1))) (t : K) :
    relabelledRowAddition M σ r t (σ 0) (σ j) =
      if j = 0 then 0 else M (σ 0) (σ j) + t * M (σ r) (σ j) := by
  simp [relabelledRowAddition, relabel, replaceFirst]

/-- Entries off the target row and column are unchanged. -/
theorem relabelledRowAddition_off_target
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (r i j : Fin (2 * (m + 1))) (t : K)
    (hi : i ≠ 0) (hj : j ≠ 0) :
    relabelledRowAddition M σ r t (σ i) (σ j) = M (σ i) (σ j) := by
  simp [relabelledRowAddition, relabel, replaceFirst, hi, hj]

/-- A simultaneous row/column addition preserves the exact Pfaffian.
This is valid for every even matrix size over a characteristic-zero field. -/
theorem pfaffian_relabelledRowAddition
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (σ : Equiv.Perm (Fin (2 * (m + 1))))
    (r : Fin (2 * (m + 1))) (hr : r ≠ 0) (t : K) :
    pfaffian (relabelledRowAddition M σ r t) = pfaffian M := by
  unfold relabelledRowAddition
  change pfaffian (relabel
    (replaceFirst (relabel M σ)
      (fun j => if j = 0 then 0 else
        relabel M σ 0 j + t * relabel M σ r j)) σ.symm) = _
  rw [show pfaffian (relabel
      (replaceFirst (relabel M σ)
        (fun j => if j = 0 then 0 else
          relabel M σ 0 j + t * relabel M σ r j)) σ.symm) =
        (Equiv.Perm.sign σ.symm : ℤ) *
          pfaffian (replaceFirst (relabel M σ)
            (fun j => if j = 0 then 0 else
              relabel M σ 0 j + t * relabel M σ r j)) by
      exact reindex _ σ.symm]
  rw [pfaffian_firstRow_add_other (relabel M σ)
    (relabel_skew M hM σ) r hr t]
  rw [show pfaffian (relabel M σ) =
      (Equiv.Perm.sign σ : ℤ) * pfaffian M from reindex M σ]
  have hsign : ((Equiv.Perm.sign σ.symm : ℤ) : K) *
      ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    change ((Equiv.Perm.sign σ⁻¹ : ℤ) : K) *
      ((Equiv.Perm.sign σ : ℤ) : K) = 1
    rw [Equiv.Perm.sign_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs]
  rw [← mul_assoc, hsign, one_mul]

/-- Simultaneously add a multiple of one row and column to another.
The conjugating swap moves `target` to the first row; `source` is moved
along with it. -/
def rowColAdd {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (target source : Fin (2 * (m + 1))) (t : K) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K :=
  let σ := Equiv.swap (0 : Fin (2 * (m + 1))) target
  relabelledRowAddition M σ (σ source) t

/-- Adding a multiple of one row and the same column to another keeps a matrix skew-symmetric. -/
theorem rowColAdd_skew
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target source : Fin (2 * (m + 1))) (t : K)
    (i j : Fin (2 * (m + 1))) :
    rowColAdd M target source t j i =
      -rowColAdd M target source t i j :=
  relabelledRowAddition_skew M hM _ _ _ i j

/-- Adding a multiple of one row and column to another leaves the Pfaffian of a skew-symmetric
    matrix unchanged. -/
theorem pfaffian_rowColAdd
    {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hM : ∀ i j, M j i = -M i j)
    (target source : Fin (2 * (m + 1)))
    (hneq : target ≠ source) (t : K) :
    pfaffian (rowColAdd M target source t) = pfaffian M := by
  let σ := Equiv.swap (0 : Fin (2 * (m + 1))) target
  have hr : σ source ≠ 0 := by
    have htarget : σ target = 0 := by simp [σ]
    rw [← htarget]
    exact σ.injective.ne hneq.symm
  exact pfaffian_relabelledRowAddition M hM σ (σ source) hr t

/-- The concrete target-row update in original vertex labels. -/
theorem rowColAdd_target
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (target source j : Fin (2 * (m + 1))) (t : K) :
    rowColAdd M target source t target j =
      if j = target then 0 else M target j + t * M source j := by
  let σ := Equiv.swap (0 : Fin (2 * (m + 1))) target
  obtain ⟨k, rfl⟩ := σ.surjective j
  have htarget : σ 0 = target := by simp [σ]
  have hsource : σ (σ source) = source := by simp [σ]
  have hiff : σ k = target ↔ k = 0 := by
    rw [← htarget]
    exact σ.injective.eq_iff
  have h := relabelledRowAddition_target M σ (σ source) k t
  rw [htarget, hsource] at h
  simpa only [rowColAdd, hiff] using h

/-- Every entry away from the target row and column is unchanged. -/
theorem rowColAdd_off_target
    {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (target source i j : Fin (2 * (m + 1))) (t : K)
    (hi : i ≠ target) (hj : j ≠ target) :
    rowColAdd M target source t i j = M i j := by
  let σ := Equiv.swap (0 : Fin (2 * (m + 1))) target
  obtain ⟨a, rfl⟩ := σ.surjective i
  obtain ⟨b, rfl⟩ := σ.surjective j
  have ha : a ≠ 0 := by
    intro h
    exact hi (by simp [σ, h])
  have hb : b ≠ 0 := by
    intro h
    exact hj (by simp [σ, h])
  exact relabelledRowAddition_off_target M σ (σ source) a b t ha hb

end

end SymPlGH.Algorithm.Pfaffian
