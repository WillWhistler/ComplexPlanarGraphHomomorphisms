module

public import SymPlGH.Core.KoszulEvenBlockSwap

/-!
# Crossings between whole homogeneous mode blocks

When every destination rank of one block is beyond every rank of a
second block, their cross inversion phase is the product of their
total odd parities. When all ranks are ordered the same way as the
source blocks, the cross phase is zero. These lemmas are the generic
cross-edge part of the Fock-mode/Koszul comparison.
-/

@[expose] public section

namespace SymPlGH.Statement.OddInversions

variable {α : Type}

/-- When every letter of the first list ranks above every letter of the second, the cross phase is
    the product of the odd masses. -/
theorem listCrossPhase_of_all_rank_gt
    (odd : α → Bool) (rank : α → ℕ)
    (first second : List α)
    (hgt : ∀ a ∈ first, ∀ b ∈ second, rank a > rank b) :
    listCrossPhase odd rank first second =
      listOddMass odd first * listOddMass odd second := by
  unfold listCrossPhase listOddMass
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hrank := hgt (first.get i) (List.get_mem first i)
    (second.get j) (List.get_mem second j)
  simp only [List.get_eq_getElem] at *
  by_cases hi : odd first[i.val]
  · by_cases hj : odd second[j.val]
    · simp [hi, hj, hrank]
    · simp [hi, hj]
  · simp [hi]

/-- If every rank in the first list is at most every rank in the second, their cross phase is zero. -/
theorem listCrossPhase_of_all_rank_le
    (odd : α → Bool) (rank : α → ℕ)
    (first second : List α)
    (hle : ∀ a ∈ first, ∀ b ∈ second, rank a ≤ rank b) :
    listCrossPhase odd rank first second = 0 := by
  unfold listCrossPhase
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hrank := hle (first.get i) (List.get_mem first i)
    (second.get j) (List.get_mem second j)
  simp only [List.get_eq_getElem] at *
  simp [Nat.not_lt.mpr hrank]

/-- With all letters odd the odd mass is the length modulo two. -/
theorem listOddMass_const_true (letters : List α) :
    listOddMass (fun _ : α => true) letters =
      (letters.length : ZMod 2) := by
  simp [listOddMass]

/-- If both blocks consist entirely of odd mode letters and their
destination ranks are reversed, each pair of letters crosses once. -/
theorem listCrossPhase_const_true_of_all_rank_gt
    (rank : α → ℕ) (first second : List α)
    (hgt : ∀ a ∈ first, ∀ b ∈ second, rank a > rank b) :
    listCrossPhase (fun _ : α => true) rank first second =
      ((first.length * second.length : ℕ) : ZMod 2) := by
  rw [listCrossPhase_of_all_rank_gt _ _ _ _ hgt,
    listOddMass_const_true, listOddMass_const_true]
  norm_cast

end SymPlGH.Statement.OddInversions
