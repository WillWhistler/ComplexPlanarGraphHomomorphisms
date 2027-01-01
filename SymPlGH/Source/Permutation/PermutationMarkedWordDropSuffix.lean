module

public import SymPlGH.Source.Permutation.PermutationMarkedWordErasure

/-!
# Drop a suffix from an exact marked return word

Erasing the last marked point of a nodup cyclic word restricts its
first-return presentation to the prefix. Repeating this drops any
suffix while keeping the literal ambient permutation unchanged.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- Dropping the head of a cyclic first return word gives the first return word on the tail. -/
theorem FirstReturnOnMarked.dropHead_formPerm
    (permutation : Equiv.Perm α)
    (head : α) (tail : List α)
    (hnodup : (head :: tail).Nodup)
    (hreturn : FirstReturnOnMarked permutation
      {point | point ∈ head :: tail}
      (List.formPerm (head :: tail))) :
    FirstReturnOnMarked permutation
      {point | point ∈ tail}
      (List.formPerm tail) := by
  have hheadNot : head ∉ tail := (List.nodup_cons.mp hnodup).1
  have hset : ({point | point ∈ head :: tail} \ {head}) =
      {point | point ∈ tail} := by
    ext point
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, List.mem_cons]
    by_cases hpoint : point = head
    · subst point
      simp [hheadNot]
    · simp [hpoint]
  have herase := hreturn.erase permutation
    {point | point ∈ head :: tail}
    (List.formPerm (head :: tail))
    head (by simp)
  rw [hset, eraseReturnPoint_formPerm_head head tail hnodup] at herase
  exact herase

end SymPlGH.Source.Permutation
