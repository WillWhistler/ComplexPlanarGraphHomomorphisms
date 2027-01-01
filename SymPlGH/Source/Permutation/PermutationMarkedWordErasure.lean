module

public import SymPlGH.Source.Permutation.PermutationCycleWordSplice
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap

/-!
# Consumed targets in a marked face cycle

The first-return permutation on marked targets is represented by
`List.formPerm` when their cyclic order is known. Erasing a used
target from that permutation agrees with deleting it from the word.
The repeated-gap update below combines the exact face-output swap,
two erasures, and rotation to the next active target.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- Erasing the head of a cycle word gives the cycle of the tail. -/
theorem eraseReturnPoint_formPerm_head
    (head : α) (tail : List α)
    (hnodup : (head :: tail).Nodup) :
    eraseReturnPoint (List.formPerm (head :: tail)) head =
      List.formPerm tail := by
  cases tail with
  | nil => simp [eraseReturnPoint]; rfl
  | cons next rest =>
      have hnext : List.formPerm (head :: next :: rest) head = next :=
        List.formPerm_apply_head head next rest hnodup
      rw [eraseReturnPoint, hnext, List.formPerm_cons_cons]
      simp

/-- Erasing the last point of a cycle word gives the cycle of the rest. -/
theorem eraseReturnPoint_formPerm_last
    (head last : α) (middle : List α)
    (hnodup : (head :: middle ++ [last]).Nodup) :
    eraseReturnPoint (List.formPerm (head :: middle ++ [last]))
      last = List.formPerm (head :: middle) := by
  have hlast : List.formPerm (head :: middle ++ [last]) last =
      head := by
    simpa only [List.cons_append] using
      List.formPerm_cons_concat_apply_last head last middle
  rw [eraseReturnPoint, hlast,
    formPerm_append_fresh_last head last middle hnodup]
  rw [swap_comm last head]
  simp

end SymPlGH.Source.Permutation
