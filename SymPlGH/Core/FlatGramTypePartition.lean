module

public import Mathlib.Tactic

/-!
# Flat positive Gram matrices and type partition

The Type Partition argument reduces to nonnegative vectors indexed by
row classes. If every positive Gram entry has one value, two vectors
sharing a positive coordinate are equal: their three Gram entries are
equal, so the squared distance between them is zero. This module states
that finite counting fact independently of any particular gadget
realization or purification.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

variable {A J : Type*} [Fintype J]

/-- Gram entry of two finite nonnegative extension-count vectors. -/
def extensionCountGram (count : A → J → ℝ) (a b : A) : ℝ :=
  ∑ j : J, count a j * count b j

/-- Sharing a positive class makes the Gram entry positive. -/
theorem extensionCountGram_pos_of_common
    (count : A → J → ℝ)
    (hcount : ∀ a j, 0 ≤ count a j)
    (a b : A)
    (hcommon : ∃ j, 0 < count a j ∧ 0 < count b j) :
    0 < extensionCountGram count a b := by
  obtain ⟨j, hja, hjb⟩ := hcommon
  have hterm : 0 < count a j * count b j :=
    mul_pos hja hjb
  have hbound : count a j * count b j ≤
      extensionCountGram count a b := by
    unfold extensionCountGram
    exact Finset.single_le_sum
      (s := Finset.univ)
      (fun k _ => mul_nonneg (hcount a k) (hcount b k))
      (Finset.mem_univ j)
  exact lt_of_lt_of_le hterm hbound

/-- The squared distance of two count vectors is the difference of
their three Gram entries. -/
theorem extensionCountGram_squaredDistance
    (count : A → J → ℝ) (a b : A) :
    (∑ j : J, (count a j - count b j) ^ 2) =
      extensionCountGram count a a +
        extensionCountGram count b b -
          2 * extensionCountGram count a b := by
  change (∑ j : J, (count a j - count b j) ^ 2) =
    (∑ j : J, count a j * count a j) +
      (∑ j : J, count b j * count b j) -
        2 * (∑ j : J, count a j * count b j)
  calc
    (∑ j : J, (count a j - count b j) ^ 2) =
      ∑ j : J, (count a j * count a j +
        count b j * count b j -
          2 * (count a j * count b j)) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]

/-- Flat positive Gram entries force equal extension-count vectors
whenever their types intersect. -/
theorem extensionCountVectors_equal_of_flat_positiveGram
    (count : A → J → ℝ)
    (hcount : ∀ a j, 0 ≤ count a j)
    (hflat : ∀ a b c e,
      0 < extensionCountGram count a b →
      0 < extensionCountGram count c e →
      extensionCountGram count a b =
        extensionCountGram count c e)
    (a b : A)
    (hcommon : ∃ j, 0 < count a j ∧ 0 < count b j) :
    count a = count b := by
  have hab : 0 < extensionCountGram count a b :=
    extensionCountGram_pos_of_common count hcount a b hcommon
  obtain ⟨j, hja, hjb⟩ := hcommon
  have haa : 0 < extensionCountGram count a a :=
    extensionCountGram_pos_of_common count hcount a a
      ⟨j, hja, hja⟩
  have hbb : 0 < extensionCountGram count b b :=
    extensionCountGram_pos_of_common count hcount b b
      ⟨j, hjb, hjb⟩
  have hsameA := hflat a a a b haa hab
  have hsameB := hflat b b a b hbb hab
  have hsum : (∑ j : J, (count a j - count b j) ^ 2) = 0 := by
    rw [extensionCountGram_squaredDistance]
    linarith
  funext k
  have hbound : (count a k - count b k) ^ 2 ≤
      ∑ j : J, (count a j - count b j) ^ 2 := by
    exact Finset.single_le_sum
      (s := Finset.univ)
      (f := fun j : J => (count a j - count b j) ^ 2)
      (fun j _ => sq_nonneg (count a j - count b j))
      (Finset.mem_univ k)
  rw [hsum] at hbound
  nlinarith [sq_nonneg (count a k - count b k)]

/-- The resulting type sets are equal when they intersect, and
otherwise disjoint. -/
theorem extensionTypes_equal_or_disjoint
    (count : A → J → ℝ)
    (hcount : ∀ a j, 0 ≤ count a j)
    (hflat : ∀ a b c e,
      0 < extensionCountGram count a b →
      0 < extensionCountGram count c e →
      extensionCountGram count a b =
        extensionCountGram count c e)
    (a b : A) :
    {j | 0 < count a j} = {j | 0 < count b j} ∨
      Disjoint {j | 0 < count a j} {j | 0 < count b j} := by
  by_cases hcommon : ∃ j, 0 < count a j ∧ 0 < count b j
  · left
    rw [extensionCountVectors_equal_of_flat_positiveGram
      count hcount hflat a b hcommon]
  · right
    apply Set.disjoint_left.mpr
    intro j hja hjb
    exact hcommon ⟨j, hja, hjb⟩

end SymPlGH
