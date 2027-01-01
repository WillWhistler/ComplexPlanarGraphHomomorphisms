module

public import SymPlGH.Source.Permutation.PermutationMarkedOrbitReflect
public import SymPlGH.Source.Permutation.PermutationFreshSwapFold
public import SymPlGH.Source.Permutation.PermutationSwapOrbit

/-!
# Orbit-count balance under marked output swaps

A swap at two marked targets merges or splits an ambient face exactly
when it merges or splits the marked first-return cycle. Thus the
difference between the ambient and marked-return orbit counts is
invariant under any finite packet of such swaps. This includes all
unmarked internal faces without explicitly listing them.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Swapping two marked points keeps the marked set closed. -/
theorem marked_closed_swap
    (next : Equiv.Perm α) (marked : Set α)
    (a b : α) (ha : a ∈ marked) (hb : b ∈ marked)
    (hclosed : ∀ point ∈ marked, next point ∈ marked) :
    ∀ point ∈ marked,
      (swap a b * next) point ∈ marked := by
  intro point hpoint
  rw [Equiv.Perm.mul_apply]
  have hnext := hclosed point hpoint
  by_cases hfirst : next point = a
  · rw [hfirst, Equiv.swap_apply_left]
    exact hb
  by_cases hsecond : next point = b
  · rw [hsecond, Equiv.swap_apply_right]
    exact ha
  · rw [Equiv.swap_apply_of_ne_of_ne hfirst hsecond]
    exact hnext

end SymPlGH.Source.Permutation
