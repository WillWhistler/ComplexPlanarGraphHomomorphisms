module

public import SymPlGH.Source.Permutation.PermutationFirstReturnEmbeddingComposition

/-!
# Rewire the retained starts of a first-return permutation

A permutation supported on the retained darts changes only the
start of each ambient return interval. Every skipped position
keeps the same successor throughout the interval.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv.Perm

variable {A B : Type*}

/-- Multiplying by an ambient rewire that fixes all skipped darts
updates the indexed first return by exactly the retained rewire. -/
theorem FirstReturnOnEmbedding.mul_right_supported
    {ambient : Equiv.Perm A} {returned : Equiv.Perm B} {embed : B → A}
    (read : FirstReturnOnEmbedding ambient returned embed)
    (rewire : Equiv.Perm A) (retained : Equiv.Perm B)
    (commute : ∀ b, rewire (embed b) = embed (retained b))
    (off : ∀ a, (∀ b, a ≠ embed b) → rewire a = a) :
    FirstReturnOnEmbedding (ambient * rewire) (returned * retained) embed := by
  intro b
  obtain ⟨length,positive,finish,skip⟩ := read (retained b)
  have positions (k : ℕ) (pos : 0 < k) (within : k ≤ length) :
      ((ambient * rewire) ^ k) (embed b) = (ambient ^ k) (embed (retained b)) := by
    induction k with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ k prior =>
      by_cases first : k = 0
      · subst k
        change ((ambient * rewire) ^ (1 : ℕ)) (embed b) = (ambient ^ (1 : ℕ)) (embed (retained b))
        rw [pow_one,pow_one,Equiv.Perm.mul_apply,commute]
      · have before : k < length := by omega
        have kPos : 0 < k := Nat.pos_of_ne_zero first
        rw [pow_succ',Equiv.Perm.mul_apply,prior kPos before.le,pow_succ',Equiv.Perm.mul_apply]
        change ambient (rewire ((ambient ^ k) (embed (retained b)))) = _
        rw [off _ (skip k kPos before)]
        rfl
  refine ⟨length,positive,?_,?_⟩
  · rw [positions length positive le_rfl,Equiv.Perm.mul_apply]
    exact finish
  · intro k pos shorter other
    rw [positions k pos shorter.le]
    exact skip k pos shorter other

end SymPlGH.Source.Permutation
