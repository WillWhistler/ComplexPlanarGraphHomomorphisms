module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Odd power sums from finitely many exponents

See Section 45. On a code the period of the phases is not at hand.
The test needs none: for `t` complex numbers the odd power sums vanish at
every odd exponent as soon as they vanish at the odd exponents below `2t`.

* `expSum_eq_zero_of_lt`: an exponential sum `∑ₖ cₖ wₖⁿ` with `m` terms
  vanishing at `n < m` vanishes identically (the sequence satisfies the
  linear recurrence of the monic polynomial `∏ₖ (X - wₖ)` of degree `m`).
* `oddPowerSum_eq_zero`: odd power sums vanishing below `2t` vanish at
  every odd exponent.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open Polynomial
open scoped BigOperators

/-- **Exponential sums with `m` terms are determined by `m` values.** -/
theorem expSum_eq_zero_of_lt {κ : Type*} [Fintype κ] (c w : κ → ℂ)
    (h : ∀ n < Fintype.card κ, ∑ k, c k * w k ^ n = 0) (n : ℕ) :
    ∑ k, c k * w k ^ n = 0 := by
  classical
  set Q : ℂ[X] := ∏ k, (X - C (w k)) with hQ
  have hmon : Q.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (w k)
  have hdeg : Q.natDegree = Fintype.card κ := by
    rw [hQ, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C (w k)]
    simp
  set m := Fintype.card κ
  have hroot : ∀ k, Q.eval (w k) = 0 := by
    intro k
    rw [hQ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  set g : ℕ → ℂ := fun n => ∑ k, c k * w k ^ n with hg
  -- the recurrence
  have hrec : ∀ n, ∑ j ∈ Finset.range (m + 1), Q.coeff j * g (n + j) = 0 := by
    intro n
    have : ∀ k, ∑ j ∈ Finset.range (m + 1), Q.coeff j * (c k * w k ^ (n + j)) =
        c k * w k ^ n * Q.eval (w k) := by
      intro k
      rw [eval_eq_sum_range, hdeg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    simp only [hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [this, hroot, mul_zero, Finset.sum_const_zero]
  have hlead : Q.coeff m = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < m
    · exact h n hn
    · obtain ⟨d, rfl⟩ : ∃ d, n = d + m := ⟨n - m, by omega⟩
      have r := hrec d
      rw [Finset.sum_range_succ, hlead, one_mul] at r
      have hz : ∑ j ∈ Finset.range m, Q.coeff j * g (d + j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hj := Finset.mem_range.mp hj
          change Q.coeff j * g (d + j) = 0
          rw [show g (d + j) = 0 from ih (d + j) (by omega), mul_zero]
      rw [hz, zero_add] at r
      exact r

/-- **Odd power sums** (for Lemma 45.1): if `∑ᵢ zᵢⁿ = 0` at every odd
`n < 2t`, `t` the number of terms, then at every odd `n`. -/
theorem oddPowerSum_eq_zero {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (h : ∀ n, Odd n → n < 2 * Fintype.card ι → ∑ i, z i ^ n = 0) {n : ℕ} (hn : Odd n) :
    ∑ i, z i ^ n = 0 := by
  let c : ι ⊕ ι → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
  let w : ι ⊕ ι → ℂ := Sum.elim z (fun i => -z i)
  have key : ∀ n, ∑ k, c k * w k ^ n = ∑ i, z i ^ n - ∑ i, (-z i) ^ n := by
    intro n
    simp [c, w, Fintype.sum_sum_type, sub_eq_add_neg, Finset.sum_neg_distrib]
  have hvan := expSum_eq_zero_of_lt c w (by
    intro n hn'
    rw [key]
    rw [Fintype.card_sum] at hn'
    rcases Nat.even_or_odd n with he | ho
    · simp [he.neg_pow]
    · simp only [ho.neg_pow, Finset.sum_neg_distrib, sub_neg_eq_add]
      rw [h n ho (by omega), add_zero]) n
  rw [key] at hvan
  simp only [hn.neg_pow, Finset.sum_neg_distrib, sub_neg_eq_add] at hvan
  have : (2 : ℂ) * ∑ i, z i ^ n = 0 := by rw [two_mul]; exact hvan
  simpa using this

end SymPlGH.Decision.Branch
