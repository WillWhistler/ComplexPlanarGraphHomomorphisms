/-
Copied from `planar-homomorphisms-lean/PlanarHom/PolynomialChoiceExpansion.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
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
public import Mathlib.Algebra.Ring.Semiconj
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

/-! Literal Boolean-choice expansion of all coefficients of a product of linear factors. -/

@[expose] public section

noncomputable section
open scoped BigOperators
namespace PlanarHom.PolynomialChoiceExpansion
open Polynomial
variable {K : Type} [CommRing K] {N : ℕ}

/-- Number of selected X terms in a Boolean expansion choice. -/
def choiceDegree (b : Fin N → Bool) : ℕ := ∑ i, if b i then 1 else 0

/-- The corresponding product of constant terms. -/
def choiceWeight (μ : Fin N → K) (b : Fin N → Bool) : K := ∏ i, if b i then 1 else -μ i

/-- Multiplying actual monomials adds degrees and multiplies coefficients. -/
theorem prod_monomial {I : Type*} (s : Finset I) (d : I → ℕ) (c : I → K) :
    (∏ i ∈ s, monomial (d i) (c i)) = monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

/-- All coefficients are actual finite sums of signed products, without an interpolation premise. -/
theorem linear_product_coefficient (μ : Fin N → K) (k : ℕ) :
    (∏ i, (X - C (μ i))).coeff k =
      ∑ b : Fin N → Bool, if choiceDegree b = k then choiceWeight μ b else 0 := by
  classical
  have hfactor (i : Fin N) : X - C (μ i) =
      ∑ b : Bool, monomial (if b then 1 else 0) (if b then 1 else -μ i) := by
    simp [sub_eq_add_neg]
    rfl
  simp_rw [hfactor]
  rw [Fintype.prod_sum]
  simp_rw [prod_monomial]
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, @eq_comm ℕ k, choiceDegree, choiceWeight]
  rfl

end PlanarHom.PolynomialChoiceExpansion
