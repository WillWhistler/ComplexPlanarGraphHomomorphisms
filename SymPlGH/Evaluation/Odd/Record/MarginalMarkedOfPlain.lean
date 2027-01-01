module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# A plain marginal is a marked marginal constant in the junction (Lemma 15.17)

Lemma 15.17 (A).

If the junction blocks `Q_p` sum to `1`, a combination `r = Σ_h f(h) ρ_h` of slices is the marked combination
`Σ_(h, p) f(h) ρ_h (Q_p ⊗ 1)` with coefficients constant in `p` (`marked_of_plain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace SymPlGH.Evaluation.Odd.Record

/-- **A plain marginal is a marked marginal constant in the junction**: for `Σ_p Q_p = 1`,
`Σ_h f(h) ρ_h = Σ_(h, p) f(h) ρ_h (Q_p ⊗ 1)`. -/
theorem marked_of_plain {H P A B : Type} [Fintype H] [Fintype P] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : H → Matrix (A × B) (A × B) ℂ) (Q : P → Matrix A A ℂ) (hQ : ∑ p, Q p = 1) (f : H → ℂ) :
    ∑ h, f h • ρ h = ∑ y : H × P, f y.1 • (ρ y.1 * (Q y.2 ⊗ₖ (1 : Matrix B B ℂ))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : ∑ p, Q p ⊗ₖ (1 : Matrix B B ℂ) = 1 := by
    have h1 : ∑ p, Q p ⊗ₖ (1 : Matrix B B ℂ) = (∑ p, Q p) ⊗ₖ (1 : Matrix B B ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
    rw [h1, hQ, Matrix.one_kronecker_one]
  show f h • ρ h = ∑ p, f h • (ρ h * (Q p ⊗ₖ (1 : Matrix B B ℂ)))
  rw [← Finset.smul_sum, ← Matrix.mul_sum, e, Matrix.mul_one]

end SymPlGH.Evaluation.Odd.Record
