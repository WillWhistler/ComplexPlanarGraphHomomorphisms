module

public import SymPlGH.Core.RegularTupleProjector
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Distinct tuples and complete matchings in an algebra of equality tests (Lemma 13.27)

See Lemma 13.27: each pair of lists gives exactly one `g`. In a commutative ring with
equality elements `E i j` (reflexive, symmetric, idempotent, transitive) we prove the algebraic
half of this statement. Let `P` be the distinct-tuple element `∏_{a ≠ b} (1 − E(u a, u b))` of a
family `u`.

* `distinct_mul_pair`: `P · E(u a, c) · E(u b, c) = 0` for `a ≠ b`: a point equal to two slots of
  a distinct tuple is impossible.
* `distinct_mul_sum_of_full`: if moreover `P ∏_j (1 − E(u j, c)) = 0` (no point outside the tuple:
  the tuple is full), then `P · ∑_j E(u j, c) = P`: the point `c` equals exactly one slot.
* `prod_offDiag_succ`: the product over the ordered pairs of distinct elements of `Fin (k + 1)`
  splits off the pairs with the last element.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Frames

open Finset

section Algebra

variable {A : Type} [CommRing A] {I : Type} (E : I → I → A)

/-- The distinct-tuple element of a family `u` of indices. -/
def distinctOf {J : Type} [Fintype J] [DecidableEq J] (u : J → I) : A :=
  ∏ p ∈ univ.filter (fun p : J × J => p.1 ≠ p.2), (1 - E (u p.1) (u p.2))

variable {E}

/-- The distinctness element absorbs each of its factors. -/
theorem distinctOf_mul_factor {J : Type} [Fintype J] [DecidableEq J] (u : J → I)
    (idem : ∀ i j, E i j * E i j = E i j) {a b : J} (h : a ≠ b) :
    distinctOf E u * E (u a) (u b) = 0 := by
  unfold distinctOf
  rw [← mul_prod_erase _ _ (mem_filter.mpr ⟨mem_univ (a, b), h⟩)]
  have : (1 - E (u a) (u b)) * E (u a) (u b) = 0 := by
    rw [sub_mul, one_mul, idem, sub_self]
  rw [mul_comm (1 - E (u (a, b).1) (u (a, b).2)), mul_assoc, this, mul_zero]

/-- In an algebra of symmetric, idempotent, transitive equality tests, the distinctness element of
    a tuple annihilates the test of two of its entries being equal. -/
theorem distinct_mul_pair {J : Type} [Fintype J] [DecidableEq J] (u : J → I)
    (symm : ∀ i j, E i j = E j i) (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k) {a b : J} (h : a ≠ b) (c : I) :
    distinctOf E u * (E (u a) c * E (u b) c) = 0 := by
  have t := trans (u a) c (u b)
  rw [← symm (u b) c] at t
  rw [← t, mul_comm (E (u a) c * E (u b) c), ← mul_assoc, distinctOf_mul_factor u idem h,
    zero_mul]

/-- Multiplied by the distinctness element, the product of the complementary tests `1 - E (u j) c`
    over `s` becomes `1 - ∑ j ∈ s, E (u j) c`. -/
theorem distinct_mul_prod_one_sub {J : Type} [Fintype J] [DecidableEq J] (u : J → I)
    (symm : ∀ i j, E i j = E j i) (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k) (c : I) (s : Finset J) :
    distinctOf E u * ∏ j ∈ s, (1 - E (u j) c) = distinctOf E u * (1 - ∑ j ∈ s, E (u j) c) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, sum_insert hk, mul_comm (1 - E (u k) c), ← mul_assoc, ih]
    have cross : distinctOf E u * ((∑ j ∈ s, E (u j) c) * E (u k) c) = 0 := by
      rw [sum_mul, mul_sum]
      refine sum_eq_zero fun j hj => ?_
      exact distinct_mul_pair u symm idem trans (by rintro rfl; exact hk hj) c
    have expand : distinctOf E u * (1 - ∑ j ∈ s, E (u j) c) * (1 - E (u k) c) =
        distinctOf E u * (1 - (E (u k) c + ∑ j ∈ s, E (u j) c)) +
          distinctOf E u * ((∑ j ∈ s, E (u j) c) * E (u k) c) := by ring
    rw [expand, cross, add_zero]

/-- In an algebra of equality tests, a full distinct tuple absorbs the sum of the tests matching it
    against a fixed entry. -/
theorem distinct_mul_sum_of_full {J : Type} [Fintype J] [DecidableEq J] (u : J → I)
    (symm : ∀ i j, E i j = E j i) (idem : ∀ i j, E i j * E i j = E i j)
    (trans : ∀ i j k, E i j * E j k * E i k = E i j * E j k) (c : I)
    (full : distinctOf E u * ∏ j, (1 - E (u j) c) = 0) :
    distinctOf E u * ∑ j, E (u j) c = distinctOf E u := by
  rw [distinct_mul_prod_one_sub u symm idem trans c univ, mul_sub, mul_one, sub_eq_zero] at full
  exact full.symm

end Algebra

/-- The ordered pairs of distinct elements of `Fin (k + 1)`: those of `Fin k` and the pairs with
the last element. -/
theorem prod_offDiag_succ {M : Type} [CommMonoid M] {k : ℕ} (h : Fin (k + 1) → Fin (k + 1) → M) :
    ∏ p ∈ univ.filter (fun p : Fin (k + 1) × Fin (k + 1) => p.1 ≠ p.2), h p.1 p.2 =
      (∏ p ∈ univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2), h p.1.castSucc p.2.castSucc) *
        (∏ j : Fin k, h j.castSucc (Fin.last k)) * ∏ j : Fin k, h (Fin.last k) j.castSucc := by
  rw [prod_filter, prod_filter, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_castSucc, ne_eq, Fin.castSucc_inj, Fin.castSucc_ne_last,
    (Fin.castSucc_ne_last _).symm, not_false_eq_true, ite_true, not_true_eq_false, ite_false,
    mul_one, prod_mul_distrib]
  rw [mul_assoc, mul_assoc, mul_comm (∏ x : Fin k, h (Fin.last k) x.castSucc)]

end SymPlGH.Evaluation.Frames
