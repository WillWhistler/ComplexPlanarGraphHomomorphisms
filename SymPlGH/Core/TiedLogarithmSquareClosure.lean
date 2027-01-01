module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.Module.FiniteDimension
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
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.Monotone.Odd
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
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.WithTopology

/-!
# Pointwise algebra from the logarithms of Ising squares

The scalar-normalized square of a strict positive Ising factor takes
its logarithmic parameter to minus log cosh. A closed finite-dimensional
real parameter space stable under that operation is closed under
coordinatewise multiplication.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Filter
open scoped Topology

private theorem tendsto_log_cosh_div_sq (x : ℝ) :
    Tendsto (fun t : ℝ => Real.log (Real.cosh (t * x)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (x ^ 2 / 2)) := by
  have diffSinh (t : ℝ) : HasDerivAt (fun u : ℝ => Real.sinh (u * x)) (Real.cosh (t * x) * x) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (t * x)).comp t ((hasDerivAt_id t).mul_const x)
  have slope : Tendsto (fun t : ℝ => Real.sinh (t * x) / t) (𝓝[≠] 0) (𝓝 x) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using (diffSinh 0).tendsto_slope_zero
  have coshOne : Tendsto (fun t : ℝ => Real.cosh (t * x)) (𝓝[≠] 0) (𝓝 1) := by
    have continuous : Continuous (fun t : ℝ => Real.cosh (t * x)) :=
      Real.continuous_cosh.comp (continuous_id.mul continuous_const)
    have h : Tendsto (fun t : ℝ => Real.cosh (t * x)) (𝓝 0) (𝓝 (Real.cosh (0 * x))) :=
      continuous.continuousAt.tendsto
    simpa only [zero_mul,Real.cosh_zero] using h.mono_left nhdsWithin_le_nhds
  have slopeRatio : Tendsto (fun t : ℝ => ((Real.cosh (t * x))⁻¹ * (Real.sinh (t * x) * x)) / (2 * t))
      (𝓝[≠] 0) (𝓝 (x ^ 2 / 2)) := by
    have compare := (((coshOne.inv₀ one_ne_zero).mul slope).mul_const x).div_const 2
    refine (show Tendsto (fun t : ℝ => ((Real.cosh (t * x))⁻¹ * (Real.sinh (t * x) / t)) * x / 2)
      (𝓝[≠] 0) (𝓝 (x ^ 2 / 2)) by simpa [pow_two] using compare).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have nonzero : t ≠ 0 := ht
    field_simp
  apply HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun t => (Real.cosh (t * x))⁻¹ * (Real.sinh (t * x) * x)) (g' := fun t => 2 * t)
  · exact Filter.Eventually.of_forall fun t => by
      have inner : HasDerivAt (fun u : ℝ => Real.cosh (u * x)) (Real.sinh (t * x) * x) t :=
        (hasDerivAt_mul_const x).cosh
      have outer := inner.log (Real.cosh_pos (t * x)).ne'
      rw [div_eq_inv_mul] at outer
      exact outer
  · exact Filter.Eventually.of_forall fun t => by
      simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (show t ≠ 0 from ht)
  · simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp coshOne
  · simpa [Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · exact slopeRatio

/-- Closure under the logarithm of the series square gives closure under
pointwise squares by taking the second-order term at zero. -/
theorem pointwiseSquare_mem_of_logCosh
    {I : Type*} [Fintype I] (V : Submodule ℝ (I → ℝ))
    (stable : ∀ f ∈ V, (fun i => Real.log (Real.cosh (f i))) ∈ V)
    (f : I → ℝ) (hf : f ∈ V) : f ^ 2 ∈ V := by
  let sample (t : ℝ) (i : I) := Real.log (Real.cosh (t * f i)) / t ^ 2
  have each (t : ℝ) : sample t ∈ V := by
    have h := V.smul_mem ((t ^ 2)⁻¹) (stable (t • f) (V.smul_mem t hf))
    convert h using 1
    funext i
    simp [sample, div_eq_mul_inv, mul_comm]
  have limit : Tendsto sample (𝓝[≠] 0) (𝓝 (fun i => f i ^ 2 / 2)) := by
    apply tendsto_pi_nhds.mpr
    exact fun i => tendsto_log_cosh_div_sq (f i)
  have half : (fun i => f i ^ 2 / 2) ∈ V :=
    V.isClosed_of_finiteDimensional.mem_of_tendsto limit (Filter.Eventually.of_forall each)
  convert V.smul_mem 2 half using 1
  funext i
  simp [mul_div_cancel₀, Pi.pow_apply, smul_eq_mul]

/-- The polarization identity recovers the pointwise product. -/
theorem pointwiseProduct_mem_of_logCosh
    {I : Type*} [Fintype I] (V : Submodule ℝ (I → ℝ))
    (stable : ∀ f ∈ V, (fun i => Real.log (Real.cosh (f i))) ∈ V)
    (f g : I → ℝ) (hf : f ∈ V) (hg : g ∈ V) : f * g ∈ V := by
  have sq := pointwiseSquare_mem_of_logCosh V stable
  have sumSq := sq (f + g) (V.add_mem hf hg)
  have h := V.smul_mem (1 / 2 : ℝ) (V.sub_mem (V.sub_mem sumSq (sq f hf)) (sq g hg))
  convert h using 1
  funext i
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.pow_apply,Pi.add_apply]
  ring

end SymPlGH
