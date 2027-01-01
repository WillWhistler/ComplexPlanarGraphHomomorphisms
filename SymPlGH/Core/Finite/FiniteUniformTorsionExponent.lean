module

public import Mathlib.GroupTheory.OrderOfElement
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
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# One exponent for a finite family of torsion elements

The product of the individual positive orders is a common positive
exponent. This elementary packet is used for fixed finite phase tables.
-/

@[expose] public section

namespace SymPlGH

/-- A finite family of elements of finite order has a common positive exponent. -/
theorem exists_uniform_pow_eq_one_of_finite
    {G ι : Type*} [Monoid G] [Fintype ι]
    (value : ι → G)
    (hfinite : ∀ i, IsOfFinOrder (value i)) :
    ∃ order : ℕ, 0 < order ∧
      ∀ i, value i ^ order = 1 := by
  classical
  let order : ℕ := ∏ i, orderOf (value i)
  refine ⟨order, ?_, ?_⟩
  · exact Finset.prod_pos (fun i _ => (hfinite i).orderOf_pos)
  · intro i
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Finset.dvd_prod_of_mem
      (fun j => orderOf (value j)) (Finset.mem_univ i)

end SymPlGH
