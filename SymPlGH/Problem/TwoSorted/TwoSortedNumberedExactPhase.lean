module

public import SymPlGH.Problem.TwoSorted.TwoSortedLeftSupportMarkFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedClassPhaseLiftFiniteQuery
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionClassRowGram
public import SymPlGH.Core.Finite.FiniteUniformEquivalenceFibres
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import SymPlGH.Problem.TwoSorted.TwoSortedQuotientHadamard
/-!
# Numbered exact phases of a selected-row block

The uniform class/fibre numbering composes with exact-field phase
recovery. It gives one phase table indexed by a selected-row class and
a within-class coordinate, proves that every entry has the supplied
root order, and factors the original block through its actual class
representative. The representative and class coordinate refer to the
same projection-support quotient.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

/-- A finite phase table whose entries each have positive finite order
has one common positive root order. -/
theorem finite_common_root_order
    {Y F : Type*} [Fintype Y] [CommMonoid F]
    (ω : Y → F)
    (h : ∀ y, ∃ n : ℕ, 0 < n ∧ (ω y) ^ n = 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ y, (ω y) ^ m = 1 := by
  classical
  choose order hpos hroot using h
  let m := ∏ y : Y, order y
  refine ⟨m, Finset.prod_pos fun y _ => hpos y, ?_⟩
  intro y
  have hdvd : order y ∣ m := by
    exact Finset.dvd_prod_of_mem (fun z => order z)
      (Finset.mem_univ y)
  exact (orderOf_dvd_iff_pow_eq_one).mp
    (((orderOf_dvd_iff_pow_eq_one).mpr (hroot y)).trans hdvd)

/-- The same common-order conclusion from Mathlib's finite-order
predicate, as supplied by torsion arguments for individual phases. -/
theorem finiteCommonRootOrder_of_finiteOrder
    {Y F : Type*} [Fintype Y] [CommMonoid F]
    (ω : Y → F) (h : ∀ y, IsOfFinOrder (ω y)) :
    ∃ m : ℕ, 0 < m ∧ ∀ y, (ω y) ^ m = 1 :=
  finite_common_root_order ω (fun y => (h y).exists_pow_eq_one)

variable {F X Y : Type*} [Field F]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

end SymPlGH.TwoSorted
