module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Basic.UnivLE
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Skew matrices with signed column norm additivity

An equality in both signed triangle inequalities forces
disjoint supports. When all columns are live, the supports
therefore select a permutation of the rows. Skew symmetry turns
this permutation into disjoint pairs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators Classical Matrix

variable {J : Type} [Fintype J]

private theorem abs_add_and_sub_eq_zero_or_zero (a b : ℝ)
    (plus : |a + b| = |a| + |b|) (minus : |a - b| = |a| + |b|) :
    a = 0 ∨ b = 0 := by
  have squarePlus := congrArg (fun t : ℝ => t ^ 2) plus
  have squareMinus := congrArg (fun t : ℝ => t ^ 2) minus
  simp only [sq_abs] at squarePlus squareMinus
  exact mul_eq_zero.mp (by nlinarith : a * b = 0)

private theorem abs_sub_le_sum (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- The signed column norm equalities imply coordinatewise
disjoint supports at any two distinct column addresses. -/
theorem disjointColumns_of_signedL1Additivity
    (A : Matrix J J ℝ)
    (plus : ∀ i j, i ≠ j → ∑ z, |A z i + A z j| = ∑ z, (|A z i| + |A z j|))
    (minus : ∀ i j, i ≠ j → ∑ z, |A z i - A z j| = ∑ z, (|A z i| + |A z j|)) :
    ∀ i j, i ≠ j → ∀ z, A z i = 0 ∨ A z j = 0 := by
  intro i j different z
  have add := (Finset.sum_eq_sum_iff_of_le (fun x _ => abs_add_le (A x i) (A x j))).mp
    (plus i j different) z (Finset.mem_univ z)
  have sub := (Finset.sum_eq_sum_iff_of_le (fun x _ => abs_sub_le_sum (A x i) (A x j))).mp
    (minus i j different) z (Finset.mem_univ z)
  exact abs_add_and_sub_eq_zero_or_zero _ _ add sub

/-- Every live column of a skew matrix with the signed norm
equalities has one nonzero entry. Its row address defines a
fixed-point-free involution. -/
theorem exists_skewMatching_of_signedL1Additivity
    (A : Matrix J J ℝ) (skew : Aᵀ = -A)
    (live : ∀ i, ∃ z, A z i ≠ 0)
    (plus : ∀ i j, i ≠ j → ∑ z, |A z i + A z j| = ∑ z, (|A z i| + |A z j|))
    (minus : ∀ i j, i ≠ j → ∑ z, |A z i - A z j| = ∑ z, (|A z i| + |A z j|)) :
    ∃ matching : J ≃ J,
      Function.Involutive matching ∧ (∀ j, matching j ≠ j) ∧
      ∀ i j, A i j ≠ 0 ↔ i = matching j := by
  choose row nonzero using live
  have disjoint := disjointColumns_of_signedL1Additivity A plus minus
  have injective : Function.Injective row := by
    intro i j same
    by_contra different
    rcases disjoint i j different (row i) with zero | zero
    · exact nonzero i zero
    · exact nonzero j (same ▸ zero)
  let matching := Equiv.ofBijective row ⟨injective,Finite.injective_iff_surjective.mp injective⟩
  have support (i j : J) : A i j ≠ 0 ↔ i = matching j := by
    constructor
    · intro value
      obtain ⟨k,rfl⟩ := matching.surjective i
      by_contra different
      have different' : k ≠ j := fun eq => different (congrArg matching eq)
      exact (disjoint k j different' (matching k)).elim (nonzero k) value
    · rintro rfl
      exact nonzero j
  have reflected (i j : J) : A j i = -(A i j) :=
    congrFun (congrFun skew i) j
  have involutive : Function.Involutive matching := by
    intro j
    have val : A (matching j) j ≠ 0 := (support _ _).mpr rfl
    have other : A j (matching j) ≠ 0 := by
      rw [reflected (matching j) j]
      exact neg_ne_zero.mpr val
    exact ((support _ _).mp other).symm
  refine ⟨matching,involutive,fun j fixed => ?_,support⟩
  have atDiagonal := reflected j j
  have zero : A j j = 0 := by linarith
  exact ((support _ _).mpr fixed.symm) zero

end SymPlGH
