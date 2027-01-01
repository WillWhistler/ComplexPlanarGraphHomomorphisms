module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Coefficient-one extension of an ordered group-product fan

The first fan closes an ordered prefix, an inversion cup carries its
product to a ternary fan, and the ternary fan appends two factors.
The two internal labels are unique. No commutativity of the group is
used.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {G K : Type} [Group G] [Fintype G] [Semiring K]

/-- The two contractions in a planar fan extension have exactly the
ordered product table, with coefficient one. -/
theorem group_product_fan_extend_weight (p b c : G) :
    (∑ y : G, (∑ x : G,
        (if p * x = 1 then (1 : K) else 0) *
          (if x * y = 1 then (1 : K) else 0)) *
        (if y * b * c = 1 then (1 : K) else 0)) =
      if p * b * c = 1 then (1 : K) else 0 := by
  classical
  have hfirst (x : G) :
      (p * x = 1) ↔ x = p⁻¹ :=
    mul_eq_one_iff_eq_inv'
  simp_rw [hfirst]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  have hsecond (y : G) :
      (p⁻¹ * y = 1) ↔ y = p := by
    rw [mul_eq_one_iff_eq_inv', inv_inv]
  simp_rw [hsecond]
  simp

end SymPlGH.Core
