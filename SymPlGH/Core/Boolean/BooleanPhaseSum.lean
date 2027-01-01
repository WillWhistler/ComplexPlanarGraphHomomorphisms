module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Finite Boolean phase sums

These identities are the elementary sum operations in the Boolean
fixed-pairing sufficiency proof. The first factors a sum with no
pairwise interaction. The second gives exact orthogonality of a
linear sign character, the inner sum in the squared-magnitude proof
for a quadratic Gauss sum. Both hold over any commutative ring and
make no assumption about an embedding in the complex numbers.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {I K : Type*} [Fintype I] [CommRing K]

/-- Sum over independent Boolean choices. This is the unsigned branch
of the closed-curve sum after its scalar and unary factors are read. -/
theorem boolean_product_sum (weight : I → K) :
    (∑ bits : I → Bool,
        ∏ i, if bits i then weight i else 1) =
      ∏ i, (1 + weight i) := by
  rw [← Fintype.prod_sum
    (f := fun i (bit : Bool) => if bit then weight i else 1)]
  congr 1
  funext i
  simp
  exact add_comm _ _

/-- The product form of a Boolean sign character. -/
def booleanCharacter (mask bits : I → Bool) : K :=
  ∏ i, if bits i then (if mask i then -1 else 1) else 1

/-- Every nontrivial Boolean sign character has sum zero. The
trivial character has sum `2 ^ |I|`. The statement remains valid in
positive characteristic, where that scalar may itself vanish. -/
theorem sum_booleanCharacter (mask : I → Bool) :
    (∑ bits : I → Bool, booleanCharacter (K := K) mask bits) =
      if ∀ i, mask i = false then (2 : K) ^ Fintype.card I else 0 := by
  classical
  have hfactor :
      (∑ bits : I → Bool, booleanCharacter (K := K) mask bits) =
        ∏ i, (1 + if mask i then (-1 : K) else 1) := by
    unfold booleanCharacter
    rw [← Fintype.prod_sum
      (f := fun i (bit : Bool) =>
        if bit then (if mask i then (-1 : K) else 1) else 1)]
    congr 1
    funext i
    simp
    exact add_comm _ _
  rw [hfactor]
  by_cases hzero : ∀ i, mask i = false
  · rw [ite_eq_left hzero]
    calc
      (∏ i, (1 + if mask i then (-1 : K) else 1)) =
          ∏ _i : I, (2 : K) := by
            apply Finset.prod_congr rfl
            intro i _
            simp [hzero i, one_add_one_eq_two]
      _ = (2 : K) ^ Fintype.card I := by
        simp
  · have hpos : ∃ i, mask i = true := by
      push Not at hzero
      obtain ⟨i, hi⟩ := hzero
      exact ⟨i, by cases h : mask i <;> simp_all⟩
    obtain ⟨i, hi⟩ := hpos
    have hfactorZero :
        (1 + if mask i then (-1 : K) else 1) = 0 := by
      simp [hi]
    rw [ite_eq_right hzero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hfactorZero

end SymPlGH.Core
