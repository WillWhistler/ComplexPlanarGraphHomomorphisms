module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbedding
public import Mathlib.Data.Nat.Find

/-!
# Existence and uniqueness of the return on retained darts

The least positive visit to the retained set gives a successor.
Its injectivity follows because two visits ending at one flag
cannot share a proper final segment through another retained flag.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {A B : Type*} {ambient : Perm A} {origin : B → A}

/-- The first-return endpoint on a fixed embedding is unique. -/
theorem FirstReturnOnEmbedding.unique {left right : Perm B}
    (first : FirstReturnOnEmbedding ambient left origin)
    (second : FirstReturnOnEmbedding ambient right origin)
    (injective : Function.Injective origin) : left = right := by
  ext d
  obtain ⟨m,positiveM,endM,avoidM⟩ := first d
  obtain ⟨n,positiveN,endN,avoidN⟩ := second d
  have both : m = n := le_antisymm
    (Nat.le_of_not_gt (fun before => avoidM n positiveN before (right d) endN))
    (Nat.le_of_not_gt (fun before => avoidN m positiveM before (left d) endM))
  rw [both,endN] at endM
  exact (injective endM).symm

/-- An injectively embedded finite set inherits the ambient cyclic
successor that skips all other flags, also when the set is empty. -/
theorem exists_firstReturnOnEmbedding [Finite A] [Finite B]
    (ambient : Perm A) (origin : B → A) (injective : Function.Injective origin) :
    ∃ returned : Perm B, FirstReturnOnEmbedding ambient returned origin := by
  classical
  letI := Fintype.ofFinite A
  have positiveVisit (d : B) : ∃ n : ℕ, 0 < n ∧ ∃ e : B, (ambient ^ n) (origin d) = origin e := by
    refine ⟨orderOf ambient,orderOf_pos ambient,d,?_⟩
    rw [pow_orderOf_eq_one,Equiv.Perm.one_apply]
  let length (d : B) := Nat.find (positiveVisit d)
  have exit (d : B) : 0 < length d ∧ ∃ e : B, (ambient ^ length d) (origin d) = origin e :=
    Nat.find_spec (positiveVisit d)
  let next (d : B) := Classical.choose (exit d).2
  have finish (d : B) : (ambient ^ length d) (origin d) = origin (next d) :=
    Classical.choose_spec (exit d).2
  have avoid (d : B) (k : ℕ) (positive : 0 < k) (early : k < length d) (e : B) :
      (ambient ^ k) (origin d) ≠ origin e := by
    intro hit
    have minimal := Nat.find_min' (positiveVisit d) ⟨positive,e,hit⟩
    exact (Nat.not_le_of_gt early) minimal
  have earlier (d e : B) (hit : next d = next e) : ¬length d < length e := by
    intro order
    have read : (ambient ^ length d) ((ambient ^ (length e - length d)) (origin e)) =
        (ambient ^ length d) (origin d) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le order.le, finish, finish, hit]
    exact avoid e (length e - length d) (by omega) (by have := (exit d).1; omega) d
      ((ambient ^ length d).injective read)
  have nextInjective : Function.Injective next := by
    intro d e hit
    have sameLength := le_antisymm (Nat.le_of_not_gt (earlier e d hit.symm)) (Nat.le_of_not_gt (earlier d e hit))
    have read := finish d
    rw [hit,sameLength,← finish e] at read
    exact injective ((ambient ^ length e).injective read)
  let returned := Equiv.ofBijective next ⟨nextInjective,Finite.injective_iff_surjective.mp nextInjective⟩
  exact ⟨returned,fun d => ⟨length d,(exit d).1,finish d,avoid d⟩⟩

end SymPlGH.Source.Permutation
