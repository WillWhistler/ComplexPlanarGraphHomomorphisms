module

public import Mathlib

/-!
# Nonnegative power sums with finite range

Every positive coefficient of a finite-range power sum is attached to
base zero or one. A base above one makes the sum unbounded. Once those
bases are excluded, a base strictly between zero and one gives strict
decrease on the positive exponents.
-/

@[expose] public section

namespace SymPlGH

open Filter Finset
open scoped Topology

variable {I : Type*} [Fintype I]

/-- The bases seen by a nonnegative power sum with finite range. -/
theorem finite_nonnegativePowerSums_bases
    (weight base : I → ℝ) (wpos : ∀ i, 0 ≤ weight i) (bpos : ∀ i, 0 ≤ base i)
    (finite : (Set.range (fun n : ℕ => ∑ i, weight i * base i ^ (n + 1))).Finite)
    (i : I) (live : 0 < weight i) :
    base i = 0 ∨ base i = 1 := by
  let f (n : ℕ) : ℝ := ∑ j, weight j * base j ^ (n + 1)
  have upper (j : I) (hj : 0 < weight j) : base j ≤ 1 := by
    by_contra! large
    obtain ⟨bound, bounded⟩ : BddAbove (Set.range f) := finite.bddAbove
    have tends : Tendsto (fun n : ℕ => weight j * base j ^ (n + 1)) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt large).const_mul_atTop hj).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := ((tendsto_atTop.mp tends) (bound + 1)).exists
    have term : weight j * base j ^ (n + 1) ≤ f n :=
      Finset.single_le_sum (fun k _ => mul_nonneg (wpos k) (pow_nonneg (bpos k) _))
        (Finset.mem_univ j)
    have total : f n ≤ bound := bounded (Set.mem_range_self n)
    linarith
  rcases (bpos i).eq_or_lt with zero | pos
  · exact Or.inl zero.symm
  right
  by_contra ne
  have below : base i < 1 := lt_of_le_of_ne (upper i live) ne
  have strictly : StrictAnti f := by
    apply strictAnti_nat_of_succ_lt
    intro n
    apply Finset.sum_lt_sum
    · intro j _
      by_cases zero : weight j = 0
      · simp [zero]
      have hj := lt_of_le_of_ne (wpos j) (Ne.symm zero)
      rw [pow_succ (base j) (n + 1)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (pow_nonneg (bpos j) _) (upper j hj)) (wpos j)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [pow_succ (base i) (n + 1)]
      exact mul_lt_mul_of_pos_left
        (mul_lt_of_lt_one_right (pow_pos pos _) below) live
  exact (Set.infinite_of_injective_forall_mem strictly.injective (fun n => Set.mem_range_self n)).not_finite finite

/-- Every positive exponent gives the same value in a finite-range
nonnegative power sum. -/
theorem nonnegativePowerSum_eq_first_of_finite
    (weight base : I → ℝ) (wpos : ∀ i, 0 ≤ weight i) (bpos : ∀ i, 0 ≤ base i)
    (finite : (Set.range (fun n : ℕ => ∑ i, weight i * base i ^ (n + 1))).Finite)
    (n : ℕ) :
    (∑ i, weight i * base i ^ (n + 1)) = ∑ i, weight i * base i := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (wpos i).eq_or_lt with zero | positive
  · rw [← zero, zero_mul, zero_mul]
  · rcases finite_nonnegativePowerSums_bases weight base wpos bpos finite i positive with h | h
    · simp [h]
    · simp [h]

end SymPlGH
