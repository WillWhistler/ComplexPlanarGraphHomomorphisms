module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Factors in the span of single-pin factors commute with the pins (Lemma 15.17)

See Lemma 15.17.

The points of the opened centre lie over the pins only in a basis adapted to the pins, which the coordinates of the
range of the code need not be. What is basis free is the span: every point is a combination `Z_z = Σ_t κ_z(t) Y_t`
of factors `Y_t` each under a single pin `π t`, `a_x Y_t = Y_t a_x = [x = π t] Y_t`. Such a combination commutes
with the pins `a_x` (`Fine.comm_of_pinSpan`, `Fine.comm_of_pinSpan_all`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

variable {ι T M : Type} [Fintype M] [Fintype T] [DecidableEq ι]

/-- **A combination of factors under single pins commutes with the pins**: from
`a_x Y_t = Y_t a_x = [x = π t] Y_t` and `Z = Σ_t κ(t) Y_t`, `a_x Z = Z a_x`. -/
theorem comm_of_pinSpan (a : ι → Matrix M M ℂ) (Y : T → Matrix M M ℂ) (π : T → ι)
    (hY : ∀ x t, a x * Y t = (if x = π t then Y t else 0) ∧ Y t * a x = (if x = π t then Y t else 0))
    (κ : T → ℂ) (Z : Matrix M M ℂ) (hZ : Z = ∑ t, κ t • Y t) (x : ι) :
    a x * Z = Z * a x := by
  subst hZ
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (hY x t).1, (hY x t).2]

/-- **Points in the span of factors under single pins commute with the pins**: the input `hZL`, `hZR` of the left
factors with the centre leg, for any coordinates of the range of the centre. -/
theorem comm_of_pinSpan_all {ζ : Type} (a : ι → Matrix M M ℂ) (Y : T → Matrix M M ℂ) (π : T → ι)
    (hY : ∀ x t, a x * Y t = (if x = π t then Y t else 0) ∧ Y t * a x = (if x = π t then Y t else 0))
    (κ : ζ → T → ℂ) (Z : ζ → Matrix M M ℂ) (hZ : ∀ z, Z z = ∑ t, κ z t • Y t) :
    ∀ x z, a x * Z z = Z z * a x := fun x z =>
  comm_of_pinSpan a Y π hY (κ z) (Z z) (hZ z) x

end SymPlGH.Evaluation.Odd.Fine
