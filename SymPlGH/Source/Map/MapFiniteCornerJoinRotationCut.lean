module

public import SymPlGH.Source.Map.MapFiniteCornerJoinPredicateInvariant
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Vertex cuts through fixed-dart corner joins

A predicate invariant under rotation alone separates vertex cycles.
Corner joins preserve it when the two selected corners have equal
predicate values.  Pairing invariance is not needed for this resource.
-/

@[expose] public section

namespace SymPlGH.Source.FixedDartMap

open scoped Classical

/-- A predicate invariant under rotation separates vertices. -/
theorem notSameVertex_of_rotation_predicate
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (predicate : Fin n → Prop)
    (hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart)
    (first second : Fin n)
    (hfirst : predicate first) (hsecond : ¬ predicate second) :
    ¬(state.val.rotationPermutation hwell).SameCycle
      (Fin.cast state.property.symm first)
      (Fin.cast state.property.symm second) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  let permutation := code.rotationPermutation hwell
  have hinvariant : ∀ dart,
      predicate (permutation dart) ↔ predicate dart := hrotation
  have hpower : ∀ k : ℕ, ∀ dart,
      predicate ((permutation ^ k) dart) ↔ predicate dart := by
    intro k
    induction k with
    | zero => intro dart; simp
    | succ k ih =>
        intro dart
        rw [pow_succ, Equiv.Perm.mul_apply]
        exact (ih (permutation dart)).trans (hinvariant dart)
  intro hsame
  obtain ⟨k, hk⟩ := hsame.exists_nat_pow_eq
  change (permutation ^ k) first = second at hk
  have hp := (hpower k first).mpr hfirst
  rw [hk] at hp
  exact hsecond hp

end SymPlGH.Source.FixedDartMap
