module

public import Mathlib.Algebra.MvPolynomial.Funext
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Avoiding finitely many polynomial zero loci at positive integers

A nonzero multivariate polynomial over a characteristic-zero field
cannot vanish on every tuple of positive integers. Multiplying a
finite family gives one positive-integer tuple avoiding all their zero
loci. The tuple is chosen once for a fixed family; this theorem makes
no variable-input search claim.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

/-- In characteristic zero, finitely many nonzero polynomials have a common nonvanishing point with
    positive integer coordinates. -/
theorem exists_positiveIntegerTuple_avoiding_finite_polynomials
    {K ι J : Type*} [Field K] [CharZero K] [Fintype J]
    (polynomials : J → MvPolynomial ι K)
    (hnonzero : ∀ j, polynomials j ≠ 0) :
    ∃ z : ι → ℕ,
      ∀ j, MvPolynomial.eval
        (fun i => ((z i + 1 : ℕ) : K)) (polynomials j) ≠ 0 := by
  classical
  let positiveInteger : ℕ → K := fun n => ((n + 1 : ℕ) : K)
  have hinj : Function.Injective positiveInteger := by
    intro m n h
    exact Nat.add_right_cancel (Nat.cast_injective h)
  let product : MvPolynomial ι K := ∏ j, polynomials j
  have hproduct : product ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact hnonzero j
  have hexists : ∃ x : ι → K,
      x ∈ Set.univ.pi (fun _ => Set.range positiveInteger) ∧
        MvPolynomial.eval x product ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have heq : product = 0 :=
      MvPolynomial.funext_set
        (fun _ => Set.range positiveInteger)
        (fun _ => Set.infinite_range_of_injective hinj)
        (by
          intro x hx
          simpa using hnone x hx)
    exact hproduct heq
  obtain ⟨x, hx, heval⟩ := hexists
  have hpoint (i : ι) : x i ∈ Set.range positiveInteger :=
    hx i (Set.mem_univ i)
  choose z hz using hpoint
  have hxeq : x = fun i => positiveInteger (z i) := by
    funext i
    exact (hz i).symm
  refine ⟨z, ?_⟩
  intro j
  have hj : MvPolynomial.eval x (polynomials j) ≠ 0 := by
    intro hzero
    apply heval
    change MvPolynomial.eval x (∏ k, polynomials k) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hzero
  simpa only [hxeq, positiveInteger] using hj

end SymPlGH
