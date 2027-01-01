module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Equality in a finite complex Gram estimate

The phase Gram argument needs the equality case of Cauchy–Schwarz for
two finite rows whose squared norms both equal the same positive
support count. The statement below keeps that analytic step separate
from the nonplanar gadget and number-field constructions.
-/

@[expose] public section

namespace SymPlGH

open scoped InnerProductSpace

/-- The penultimate power of a complex root of unity is its complex
conjugate. -/
theorem complex_pow_pred_eq_star
    (z : ℂ) (M : ℕ) (hM : 0 < M) (hz : z ^ M = 1) :
    z ^ (M - 1) = star z := by
  have hzNonzero : z ≠ 0 := by
    intro hzero
    rw [hzero] at hz
    simp [hM.ne'] at hz
  have hproduct : z ^ (M - 1) * z = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hM]
    exact hz
  have hinverse : z ^ (M - 1) = z⁻¹ := by
    calc
      z ^ (M - 1) = z ^ (M - 1) * (z * z⁻¹) := by
        simp [hzNonzero]
      _ = (z ^ (M - 1) * z) * z⁻¹ := by ring
      _ = z⁻¹ := by rw [hproduct, one_mul]
  have hnorm : ‖z‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hz hM.ne'
  rw [hinverse, Complex.inv_eq_conj hnorm]
  rfl

/-- Two complex rows with a common positive squared norm are
proportional whenever their inner product has the maximal magnitude. -/
theorem complexRows_proportional_of_maximalGram
    {ι : Type*} [Fintype ι]
    (first second : EuclideanSpace ℂ ι)
    (supportSize : ℝ) (hpositive : 0 < supportSize)
    (hfirst : ‖first‖ ^ 2 = supportSize)
    (hsecond : ‖second‖ ^ 2 = supportSize)
    (hgram : ‖(⟪first, second⟫_ℂ)‖ = supportSize) :
    ∃ scalar : ℂ, scalar ≠ 0 ∧ second = scalar • first := by
  have hfirstNonzero : first ≠ 0 := by
    intro hzero
    subst first
    simp at hfirst
    linarith
  have hsecondNonzero : second ≠ 0 := by
    intro hzero
    subst second
    simp at hsecond
    linarith
  have hnorm : ‖first‖ = ‖second‖ := by
    nlinarith [norm_nonneg first, norm_nonneg second,
      sq_nonneg (‖first‖ - ‖second‖)]
  have hnormGram : ‖(⟪first, second⟫_ℂ)‖ =
      ‖first‖ * ‖second‖ := by
    rw [hnorm, ← pow_two, hsecond]
    exact hgram
  exact (norm_inner_eq_norm_iff hfirstNonzero hsecondNonzero).mp
    hnormGram

/-- The same equality criterion stated on ordinary finite coordinate
functions. -/
theorem complexCoordinateRows_proportional_of_maximalGram
    {ι : Type*} [Fintype ι]
    (first second : ι → ℂ)
    (supportSize : ℝ) (hpositive : 0 < supportSize)
    (hfirst : ∑ i, ‖first i‖ ^ 2 = supportSize)
    (hsecond : ∑ i, ‖second i‖ ^ 2 = supportSize)
    (hgram : ‖(∑ i, star (first i) * second i)‖ =
      supportSize) :
    ∃ scalar : ℂ, scalar ≠ 0 ∧
      ∀ i, second i = scalar * first i := by
  let firstVector : EuclideanSpace ℂ ι := WithLp.toLp 2 first
  let secondVector : EuclideanSpace ℂ ι := WithLp.toLp 2 second
  have hfirstVector : ‖firstVector‖ ^ 2 = supportSize := by
    simpa only [EuclideanSpace.norm_sq_eq] using hfirst
  have hsecondVector : ‖secondVector‖ ^ 2 = supportSize := by
    simpa only [EuclideanSpace.norm_sq_eq] using hsecond
  have hinner : ‖(⟪firstVector, secondVector⟫_ℂ)‖ =
      supportSize := by
    change ‖(∑ i, second i * star (first i))‖ = supportSize
    simpa only [mul_comm] using hgram
  obtain ⟨scalar, hscalar, hproportional⟩ :=
    complexRows_proportional_of_maximalGram
      firstVector secondVector supportSize hpositive
      hfirstVector hsecondVector hinner
  refine ⟨scalar, hscalar, ?_⟩
  intro i
  have hcoord := congrArg (fun v : EuclideanSpace ℂ ι => v i)
    hproportional
  change second i = scalar * first i at hcoord
  exact hcoord

end SymPlGH
