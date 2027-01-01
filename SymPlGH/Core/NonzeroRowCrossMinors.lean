module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic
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
public import Batteries.Tactic.Alias
public import Batteries.Tactic.PermuteGoals
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Prod.Basic
public import Mathlib.Data.Sum.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.TypeStar

/-!
# Proportional nonzero rows and cross minors

For two nonzero finite rows over a field, vanishing of every two-by-two
cross minor is equivalent to proportionality by a nonzero scalar.
-/

@[expose] public section

namespace SymPlGH

/-- Two nonzero rows are proportional exactly when all their two-by-two minors vanish. -/
theorem nonzeroRows_proportional_iff_crossMinors
    {K κ : Type*} [Field K]
    (a b : κ → K)
    (ha : ∃ k, a k ≠ 0) (hb : ∃ k, b k ≠ 0) :
    (∃ scalar : K, scalar ≠ 0 ∧
      ∀ k, a k = scalar * b k) ↔
      ∀ k l, a k * b l = a l * b k := by
  constructor
  · rintro ⟨scalar, _, hrow⟩ k l
    rw [hrow k, hrow l]
    ring
  · intro hminor
    obtain ⟨pivot, hpivot⟩ := hb
    have haPivot : a pivot ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := ha
      have h := hminor k pivot
      rw [hz, zero_mul] at h
      exact (mul_ne_zero hk hpivot) h
    refine ⟨a pivot / b pivot, div_ne_zero haPivot hpivot, ?_⟩
    intro k
    have h := hminor pivot k
    calc
      a k = (a k * b pivot) / b pivot := by
        field_simp [hpivot]
      _ = (a pivot * b k) / b pivot := by
        rw [← h]
      _ = (a pivot / b pivot) * b k := by ring

end SymPlGH
