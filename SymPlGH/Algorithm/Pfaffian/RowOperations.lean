module

public import SymPlGH.Algorithm.Pfaffian.EdgeExpansion

/-!
# Exact Pfaffian row operations

This is the generic characteristic-zero row calculus adapted from
`OAI/Combinatorics/StripMass/InterpolantCovariance.lean` in the OpenAI math
repository (Apache 2.0). It needs only the standalone block expansion.
These identities are the algebraic starting point for a pivot evaluator.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

noncomputable section
open Finset
open scoped Classical

/-- A skew-symmetric matrix with two equal rows has Pfaffian zero. -/
theorem pfaffian_eq_zero_of_equal_rows {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M j i = -M i j)
    (a b : Fin n) (hab : a ≠ b) (hrows : ∀ j, M a j = M b j) : pfaffian M = 0 := by
  have hr (i j : Fin n) : M (Equiv.swap a b i) j = M i j := by
    by_cases hi : i = a
    · subst i; simpa using (hrows j).symm
    by_cases hi' : i = b
    · subst i; simpa using hrows j
    rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  have hc (i j : Fin n) : M i (Equiv.swap a b j) = M i j := by
    rw [hM, hr, hM, neg_neg]
  have hm : (fun i j => M (Equiv.swap a b i) (Equiv.swap a b j)) = M := by
    funext i j
    rw [hr, hc]
  have h := reindex M (Equiv.swap a b)
  rw [hm, Equiv.Perm.sign_swap hab] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
  have hz : (2:K)*pfaffian M = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)



/-- The matrix with its first row replaced by `v` and its first column by `-v`, keeping it skew
    when `v 0 = 0`. -/
def replaceFirst {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (v : Fin (n+1) → K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K := fun i j =>
  if i = 0 then v j else if j = 0 then -v i else M i j

/-- Replacing the first row by `v` puts `v` in row `0`. -/
@[simp] theorem replaceFirst_row {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (v : Fin (n+1) → K) (j : Fin (n+1)) :
    replaceFirst M v 0 j = v j := by simp [replaceFirst]

/-- Replacing the first row and column leaves the other entries unchanged. -/
@[simp] theorem replaceFirst_rest {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (v : Fin (n+1) → K) (i j : Fin n) :
    replaceFirst M v i.succ j.succ = M i.succ j.succ := by
  simp [replaceFirst, Fin.succ_ne_zero]

/-- Replacing the first row and column of a skew-symmetric matrix by a vector with zero first entry
    keeps it skew-symmetric. -/
theorem replaceFirst_skew {K : Type*} [CommRing K] {n : ℕ}
    (M : Matrix (Fin (n+1)) (Fin (n+1)) K) (hM : ∀ i j, M j i = -M i j)
    (v : Fin (n+1) → K) (hv : v 0 = 0) (i j : Fin (n+1)) :
    replaceFirst M v j i = -replaceFirst M v i j := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [replaceFirst, hi, hj, ite_true, ite_false]
  all_goals first | exact hM i j | simp only [hv, neg_zero, neg_neg]

/-- The Pfaffian is additive in the first row and column. -/
theorem pfaffian_replaceFirst_add {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K) (hM : ∀ i j, M j i = -M i j)
    (v w : Fin (2*(m+1)) → K) (hv : v 0 = 0) (hw : w 0 = 0) :
    pfaffian (replaceFirst M (v+w)) = pfaffian (replaceFirst M v) +
      pfaffian (replaceFirst M w) := by
  apply pfaffian_firstRow_add
  · exact replaceFirst_skew M hM _ (by simp [hv,hw])
  · exact replaceFirst_skew M hM v hv
  · exact replaceFirst_skew M hM w hw
  · intro j; simp
  · intro i j; simp only [replaceFirst_rest]
  · intro i j; simp only [replaceFirst_rest]

/-- The Pfaffian is homogeneous of degree one in the first row and column. -/
theorem pfaffian_replaceFirst_smul {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K) (hM : ∀ i j, M j i = -M i j)
    (v : Fin (2*(m+1)) → K) (hv : v 0 = 0) (t : K) :
    pfaffian (replaceFirst M (t • v)) = t * pfaffian (replaceFirst M v) := by
  rw [pfaffian_eq_block (m := m+1) (replaceFirst M (t • v)),
    pfaffian_eq_block (m := m+1) (replaceFirst M v),
    blockSummand_sum_fixedZero _ (replaceFirst_skew M hM _ (by simp [hv])),
    blockSummand_sum_fixedZero _ (replaceFirst_skew M hM v hv)]
  simp only [blockSummand_fixZero, replaceFirst_row, replaceFirst_rest, Pi.smul_apply,
    smul_eq_mul]
  simp only [mul_left_comm _ t, mul_assoc, ← Finset.mul_sum]

/-- The diagonal entries of a skew-symmetric matrix in characteristic zero vanish. -/
theorem skew_diagonal_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M j i = -M i j) (i : Fin n) :
    M i i = 0 := by
  have h := hM i i
  have hz : (2:K)*M i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)



/-- Replacing the first row and column by another row and column gives Pfaffian zero. -/
theorem pfaffian_replaceFirst_otherRow {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K) (hM : ∀ i j, M j i = -M i j)
    (r : Fin (2*(m+1))) (hr : r ≠ 0) :
    pfaffian (replaceFirst M (fun j => if j = 0 then 0 else M r j)) = 0 := by
  apply pfaffian_eq_zero_of_equal_rows _ (replaceFirst_skew M hM _ (by simp)) 0 r hr.symm
  intro j
  by_cases hj : j = 0
  · subst j
    simp [replaceFirst, hr, skew_diagonal_zero M hM r]
  · simp [replaceFirst, hr, hj]



/-- Adding a multiple of another row and column to the first leaves the Pfaffian unchanged. -/
theorem pfaffian_firstRow_add_other {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (M : Matrix (Fin (2*(m+1))) (Fin (2*(m+1))) K) (hM : ∀ i j, M j i = -M i j)
    (r : Fin (2*(m+1))) (hr : r ≠ 0) (t : K) :
    pfaffian (replaceFirst M (fun j => if j = 0 then 0 else M 0 j + t * M r j)) =
      pfaffian M := by
  let v : Fin (2*(m+1)) → K := fun j => M 0 j
  let w : Fin (2*(m+1)) → K := fun j => if j = 0 then 0 else M r j
  have hv : v 0 = 0 := skew_diagonal_zero M hM 0
  have hw : w 0 = 0 := by simp [w]
  have he : (fun j => if j = 0 then 0 else M 0 j + t * M r j) = v + t • w := by
    funext j
    by_cases hj : j = 0
    · subst j; simp [v,w,skew_diagonal_zero M hM 0]
    · simp [v,w,hj]
  apply Eq.trans (congrArg (fun x => pfaffian (replaceFirst M x)) he)
  have hw0 : pfaffian (replaceFirst M w) = 0 :=
    pfaffian_replaceFirst_otherRow M hM r hr
  rw [pfaffian_replaceFirst_add M hM v _ hv (by simp [hw]),
    pfaffian_replaceFirst_smul M hM w hw t, hw0,
    mul_zero, add_zero]
  congr 1
  funext i j
  by_cases hi : i = 0
  · subst i; simp [v]
  by_cases hj : j = 0
  · subst j; simp only [replaceFirst,hi,ite_false,ite_true,v]
    exact (hM 0 i).symm
  · simp [replaceFirst,hi,hj]







end

end SymPlGH.Algorithm.Pfaffian
