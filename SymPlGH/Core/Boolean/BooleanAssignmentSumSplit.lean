module

public import SymPlGH.Core.Boolean.BooleanAssignmentRemoval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Data.List.Pairwise
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten

/-!
# Finite sums under physical index removal

These reindexing identities isolate one or two specified terms and
sum the remaining terms in the same order as physical row deletion.
They are valid in any additive commutative monoid.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- A sum over `Fin n` is the term at a pivot plus the sum over the remaining indices. -/
theorem sum_removeOne
    {n : ℕ} {M : Type*} [AddCommMonoid M]
    (pivot : Fin n) (f : Fin n → M) :
    (∑ i, f i) = f pivot +
      ∑ j : Fin (n - 1),
        f (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
          pivot).symm j).val) := by
  classical
  have hrest :
      (∑ i : {i : Fin n // i ≠ pivot}, f i.val) =
        ∑ j : Fin (n - 1),
          f (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
            pivot).symm j).val) := by
    apply Fintype.sum_equiv
      (SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex pivot)
    intro i
    simp
  rw [Fintype.sum_eq_add_sum_subtype_ne f pivot, hrest]

/-- The nested subtype after deleting two named indices is the
physical two-index survivor subtype. -/
private def twoSurvivorSubtypeEquiv
    {n : ℕ} (first second : Fin n)
    (hdistinct : first ≠ second) :
    {j : {i : Fin n // i ≠ first} //
      j ≠ (⟨second, hdistinct.symm⟩ : {i : Fin n // i ≠ first})} ≃
      {i : Fin n // i ≠ first ∧ i ≠ second} where
  toFun j :=
    ⟨j.val.val, ⟨j.val.property, by
      intro h
      apply j.property
      apply Subtype.ext
      exact h⟩⟩
  invFun j :=
    ⟨⟨j.val, j.property.1⟩, by
      intro h
      apply j.property.2
      exact congrArg Subtype.val h⟩
  left_inv j := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv j := by
    apply Subtype.ext
    rfl

/-- A sum over `Fin n` is the terms at two distinct pivots plus the sum over the remaining indices. -/
theorem sum_removeTwo
    {n : ℕ} {M : Type*} [AddCommMonoid M]
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (f : Fin n → M) :
    (∑ i, f i) = f first + f second +
      ∑ j : Fin (n - 2),
        f (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm j).val) := by
  classical
  let second' : {i : Fin n // i ≠ first} :=
    ⟨second, hdistinct.symm⟩
  have hrest :
      (∑ i : {i : Fin n // i ≠ first}, f i.val) =
        f second +
          ∑ j : Fin (n - 2),
            f (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
              first second hdistinct).symm j).val) := by
    have hrest' :
        (∑ i : {j : {i : Fin n // i ≠ first} // j ≠ second'},
          f i.val.val) =
            ∑ j : Fin (n - 2),
              f (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
                first second hdistinct).symm j).val) := by
      apply Fintype.sum_equiv
        ((twoSurvivorSubtypeEquiv first second hdistinct).trans
          (SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct))
      intro i
      simp [twoSurvivorSubtypeEquiv]
    rw [Fintype.sum_eq_add_sum_subtype_ne
      (fun i : {i : Fin n // i ≠ first} => f i.val)
        second', hrest']
  rw [Fintype.sum_eq_add_sum_subtype_ne f first, hrest]
  simp only [add_assoc]

end SymPlGH.Core
