module

public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient

/-!
# Marked first-return cycles reflect ambient face cycles

The forward implication, from a marked return cycle to an ambient
face, already follows by concatenating segments. Conversely, two
marked points on one finite ambient face must lie on one marked
return cycle: any ambient walk to the next marked point must finish
at the prescribed first return. This is needed to keep distinct
compact grid faces distinct in the full 64/66-dart map.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem firstReturn_pow_of_marked
    (permutation next : Equiv.Perm α) (marked : Set α)
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (first second : α) (hfirst : first ∈ marked)
    (hsecond : second ∈ marked)
    (count : ℕ) (hcount : (permutation ^ count) first = second) :
    ∃ steps : ℕ, (next ^ steps) first = second := by
  induction count using Nat.strong_induction_on generalizing first with
  | ind count ih =>
      by_cases hzero : count = 0
      · subst count
        exact ⟨0, by simpa using hcount⟩
      obtain ⟨length, hpositive, hfinish, havoid⟩ :=
        hreturn first hfirst
      have hle : length ≤ count := by
        by_contra hnot
        have hshort : count < length := by omega
        have hnonzero : 0 < count := by omega
        exact havoid count hnonzero hshort (hcount ▸ hsecond)
      have htail :
          (permutation ^ (count - length)) (next first) = second := by
        calc
          _ = (permutation ^ (count - length))
              ((permutation ^ length) first) := by rw [hfinish]
          _ = (permutation ^ count) first := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
          _ = second := hcount
      obtain ⟨steps, hsteps⟩ := ih (count - length)
        (by omega) (next first) (hclosed first hfirst) htail
      refine ⟨steps + 1, ?_⟩
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact hsteps

omit [DecidableEq α] in
/-- Two marked points are on the same ambient face exactly when
they lie on the same first-return cycle. -/
theorem FirstReturnOnMarked.sameCycle_iff
    [Finite α]
    (permutation next : Equiv.Perm α) (marked : Set α)
    (hreturn : FirstReturnOnMarked permutation marked next)
    (hclosed : ∀ point ∈ marked, next point ∈ marked)
    (first second : α) (hfirst : first ∈ marked)
    (hsecond : second ∈ marked) :
    permutation.SameCycle first second ↔
      next.SameCycle first second := by
  constructor
  · intro hcycle
    obtain ⟨count, hcount⟩ := hcycle.exists_nat_pow_eq
    obtain ⟨steps, hsteps⟩ := firstReturn_pow_of_marked
      permutation next marked hreturn hclosed
      first second hfirst hsecond count hcount
    exact ⟨(steps : ℤ), by simpa only [zpow_natCast] using hsteps⟩
  · intro hcycle
    exact hreturn.sameCycle permutation marked next hclosed
      first second hfirst hcycle

end SymPlGH.Source.Permutation
