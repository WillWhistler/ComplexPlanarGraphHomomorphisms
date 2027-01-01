module

public import SymPlGH.Core.SymmetricExchangeRepresentation

/-!
# Moving one port right through a consecutive interval

The slide is a product of adjacent transpositions. The original
first port moves to the end of the interval and the intervening
ports each move left by one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv

/-- Move port `start` right by `length` using adjacent exchanges. -/
def adjacentSlideRight {width : ℕ} (start : ℕ) :
    (length : ℕ) → start + length < width → Perm (Fin width)
  | 0, _ => 1
  | length + 1, inside =>
    swap (⟨start + length, by omega⟩ : Fin width) ⟨start + length + 1, inside⟩ *
      adjacentSlideRight start length (by omega)

/-- Sliding right by one more step composes with one more adjacent transposition. -/
theorem adjacentSlideRight_succ {width start length : ℕ} (inside : start + (length + 1) < width) :
    adjacentSlideRight start (length + 1) inside =
      swap (⟨start + length, by omega⟩ : Fin width) ⟨start + length + 1, inside⟩ *
        adjacentSlideRight start length (by omega) :=
  rfl

/-- The point map of a consecutive adjacent slide. -/
theorem adjacentSlideRight_val {width start length : ℕ} (inside : start + length < width) (j : Fin width) :
    (adjacentSlideRight start length inside j).val =
      if j.val = start then start + length
      else if start < j.val ∧ j.val ≤ start + length then j.val - 1
      else j.val := by
  induction length with
  | zero =>
    rw [adjacentSlideRight, Perm.one_apply]
    split_ifs <;> omega
  | succ length ih =>
    let a : Fin width := ⟨start + length, by omega⟩
    let b : Fin width := ⟨start + length + 1, inside⟩
    let p := adjacentSlideRight start length (by omega : start + length < width)
    rw [adjacentSlideRight_succ, Perm.mul_apply]
    change (swap a b (p j)).val = _
    have read := ih (by omega : start + length < width)
    change (p j).val = _ at read
    by_cases first : j.val = start
    · have here : p j = a := Fin.ext (by simpa only [first, ite_true] using read)
      rw [here, swap_apply_left, ite_eq_left first]
      rfl
    · by_cases last : j.val = start + length + 1
      · have here : p j = b := by
          apply Fin.ext
          rw [read, ite_eq_right first, ite_eq_right (by omega)]
          exact last
        rw [here, swap_apply_right, ite_eq_right first, ite_eq_left (by omega)]
        change start + length = j.val - 1
        omega
      · have noEnd : p j ≠ b := by
          intro eq
          have val : (p j).val = start + length + 1 := congrArg Fin.val eq
          rw [ite_eq_right first] at read
          split_ifs at read <;> omega
        have noStart : p j ≠ a := by
          intro eq
          have val : (p j).val = start + length := congrArg Fin.val eq
          rw [ite_eq_right first] at read
          split_ifs at read <;> omega
        rw [swap_apply_of_ne_of_ne noStart noEnd, read, ite_eq_right first, ite_eq_right first]
        split_ifs <;> omega

end SymPlGH.CopyPartition
