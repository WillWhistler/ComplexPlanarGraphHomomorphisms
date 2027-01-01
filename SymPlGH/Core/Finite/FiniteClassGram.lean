module

public import SymPlGH.Core.FlatGramTypePartition

/-!
# Pair counts as a Gram matrix of finite class counts

This is the finite combinatorial identity behind Type Partition. An
extension is either inactive or belongs to exactly one class. The
number of pairs of active extensions in a common class is the Gram
entry of their class-count vectors.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators
open scoped Classical

variable {A U J : Type*} [Fintype U] [Fintype J]

/-- Number of active extensions of `a` in class `j`, as a real number. -/
noncomputable def finiteClassCount
    (active : A → U → Prop) (label : A → U → J)
    (a : A) (j : J) : ℝ :=
  ∑ u : U, if active a u ∧ label a u = j then 1 else 0

/-- Number of pairs of active extensions in the same class. -/
noncomputable def finiteClassPairCount
    (active : A → U → Prop) (label : A → U → J)
    (a b : A) : ℝ :=
  ∑ u : U, ∑ v : U,
    if active a u ∧ active b v ∧ label a u = label b v
    then 1 else 0

omit [Fintype J] in
/-- Class counts are nonnegative. -/
theorem finiteClassCount_nonneg
    (active : A → U → Prop) (label : A → U → J)
    (a : A) (j : J) :
    0 ≤ finiteClassCount active label a j := by
  unfold finiteClassCount
  apply Finset.sum_nonneg
  intro u _
  split_ifs <;> norm_num

omit [Fintype J] in
/-- A class count is positive exactly when the class is occupied. -/
theorem finiteClassCount_pos_iff
    (active : A → U → Prop) (label : A → U → J)
    (a : A) (j : J) :
    0 < finiteClassCount active label a j ↔
      ∃ u : U, active a u ∧ label a u = j := by
  unfold finiteClassCount
  rw [Finset.sum_pos_iff_of_nonneg]
  · simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu⟩
      by_cases h : active a u ∧ label a u = j
      · exact ⟨u, h⟩
      · simp [h] at hu
    · rintro ⟨u, hu⟩
      exact ⟨u, by simp [hu]⟩
  · intro u _
    split_ifs <;> norm_num

/-- The class pair count is the Gram entry of the class counts. -/
theorem finiteClassPairCount_eq_gram
    (active : A → U → Prop) (label : A → U → J)
    (a b : A) :
    finiteClassPairCount active label a b =
      extensionCountGram (finiteClassCount active label) a b := by
  classical
  have hpoint (u v : U) :
      (∑ j : J,
        (if active a u ∧ label a u = j then (1 : ℝ) else 0) *
          (if active b v ∧ label b v = j then (1 : ℝ) else 0)) =
      (if active a u ∧ active b v ∧ label a u = label b v
        then 1 else 0) := by
    by_cases hu : active a u
    · by_cases hv : active b v
      · by_cases heq : label a u = label b v
        · simp [hu, hv, heq]
        · simp [hu, hv, heq, eq_comm]
      · simp [hv]
    · simp [hu]
  unfold finiteClassPairCount extensionCountGram finiteClassCount
  calc
    (∑ u : U, ∑ v : U,
        if active a u ∧ active b v ∧ label a u = label b v
        then (1 : ℝ) else 0) =
      ∑ u : U, ∑ v : U, ∑ j : J,
        (if active a u ∧ label a u = j then (1 : ℝ) else 0) *
          (if active b v ∧ label b v = j then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact (hpoint u v).symm
    _ = ∑ u : U, ∑ j : J, ∑ v : U,
        (if active a u ∧ label a u = j then (1 : ℝ) else 0) *
          (if active b v ∧ label b v = j then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ j : J, ∑ u : U, ∑ v : U,
        (if active a u ∧ label a u = j then (1 : ℝ) else 0) *
          (if active b v ∧ label b v = j then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
    _ = ∑ j : J,
        (∑ u : U,
          if active a u ∧ label a u = j then (1 : ℝ) else 0) *
        (∑ v : U,
          if active b v ∧ label b v = j then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul_sum]

end SymPlGH
