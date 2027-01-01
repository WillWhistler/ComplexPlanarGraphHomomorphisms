module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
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
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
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
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.WithTopology

/-!
# Matrix multiplication in logarithmic coordinates

For a finite real matrix space, suppose entrywise logarithms of
positive series products stay in the space. If positive
exponentials have common row sums, varying the right argument
at zero differentiates to a fixed scalar times the product of the
left exponential with the right derivative. Varying the left
argument then gives the ordinary matrix product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Filter
open scoped Topology Matrix BigOperators

variable {I : Type} [Fintype I] [Nonempty I]

/-- The ordinary matrix logarithm here is taken entry by entry
after the two positive tables have been multiplied in series. -/
def logOfExpSeries (A B : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => Real.log (∑ z, Real.exp (A i z) * Real.exp (B z j))

omit [Nonempty I] in
private theorem matrix_mem_of_entry_derivatives
    (V : Submodule ℝ (Matrix I I ℝ)) (f : ℝ → Matrix I I ℝ) (g : Matrix I I ℝ)
    (each : ∀ t, f t ∈ V)
    (derivative : ∀ i j, HasDerivAt (fun t => f t i j) (g i j) 0) :
    g ∈ V := by
  let slope (t : ℝ) := t⁻¹ • (f t - f 0)
  have localMem (t : ℝ) : slope t ∈ V := V.smul_mem _ (V.sub_mem (each t) (each 0))
  change g ∈ (V : Set (Matrix I I ℝ))
  have limit : Tendsto slope (𝓝[≠] 0) (𝓝 g) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [slope, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, zero_add] using
      (derivative i j).tendsto_slope_zero
  exact V.isClosed_of_finiteDimensional.mem_of_tendsto limit (.of_forall localMem)

omit [Nonempty I] in
private theorem hasDerivAt_exp_linear (a : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t * a)) a 0 := by
  simpa only [Function.comp_def, id_eq, zero_mul, Real.exp_zero, one_mul] using
    (Real.hasDerivAt_exp (0 * a)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const a)

/-- A logarithmic matrix space closed under log of exponential
series products, with uniform positive row sums, is a matrix
algebra at the level of its multiplication. -/
theorem matrix_mul_mem_of_logExpSeries_uniformRows
    (V : Submodule ℝ (Matrix I I ℝ))
    (series : ∀ A ∈ V, ∀ B ∈ V, logOfExpSeries A B ∈ V)
    (uniform : ∀ A ∈ V, ∃ r : ℝ, ∀ i, ∑ z, Real.exp (A i z) = r)
    {A B : Matrix I I ℝ} (a : A ∈ V) (b : B ∈ V) : A * B ∈ V := by
  have seriesDerivative (C : Matrix I I ℝ) (c : C ∈ V) :
      (Matrix.of fun i j => ∑ z, Real.exp (C i z) * B z j) ∈ V := by
    obtain ⟨r, read⟩ := uniform C c
    let root : I := Classical.choice inferInstance
    have positive : 0 < r := (read root) ▸
      Finset.sum_pos (fun z _ => Real.exp_pos (C root z)) Finset.univ_nonempty
    let g : Matrix I I ℝ := Matrix.of fun i j => (∑ z, Real.exp (C i z) * B z j) / r
    have gMem : g ∈ V := by
      apply matrix_mem_of_entry_derivatives V (fun t => logOfExpSeries C (t • B)) g
        (fun t => series _ c _ (V.smul_mem t b))
      intro i j
      let h (t : ℝ) := ∑ z, Real.exp (C i z) * Real.exp (t * B z j)
      have derivative : HasDerivAt h (∑ z, Real.exp (C i z) * B z j) 0 := by
        exact HasDerivAt.fun_sum (fun z _ => (hasDerivAt_exp_linear (B z j)).const_mul _)
      have atZero : h 0 = r := by
        simp only [h, zero_mul, Real.exp_zero, mul_one, read]
      have chain := (Real.hasDerivAt_log (show h 0 ≠ 0 by rw [atZero]; exact positive.ne')).comp 0 derivative
      simpa only [Function.comp_def, atZero, g, logOfExpSeries, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, div_eq_mul_inv, mul_comm] using chain
    have scaled : r • g = Matrix.of (fun i j => ∑ z, Real.exp (C i z) * B z j) := by
      ext i j
      simp only [g, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact mul_div_cancel₀ _ positive.ne'
    exact scaled ▸ V.smul_mem r gMem
  apply matrix_mem_of_entry_derivatives V
    (fun t => Matrix.of fun i j => ∑ z, Real.exp ((t • A) i z) * B z j) (A * B)
    (fun t => seriesDerivative _ (V.smul_mem t a))
  intro i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  exact HasDerivAt.fun_sum (fun z _ => (hasDerivAt_exp_linear (A i z)).mul_const _)

omit [Nonempty I] in
/-- Equal row sums of the positive exponentials give equal row
sums of the logarithms by one derivative at the same point. -/
theorem rowSums_equal_of_uniformExp
    (V : Submodule ℝ (Matrix I I ℝ))
    (uniform : ∀ A ∈ V, ∀ i j, ∑ z, Real.exp (A i z) = ∑ z, Real.exp (A j z))
    {A : Matrix I I ℝ} (member : A ∈ V) (i j : I) :
    ∑ z, A i z = ∑ z, A j z := by
  let curve (a : I) (t : ℝ) := ∑ z, Real.exp (t * A a z)
  have same : curve i = curve j := by
    funext t
    exact uniform (t • A) (V.smul_mem t member) i j
  have derivative (a : I) : HasDerivAt (curve a) (∑ z, A a z) 0 :=
    HasDerivAt.fun_sum (fun z _ => hasDerivAt_exp_linear (A a z))
  have left := derivative i
  rw [same] at left
  exact left.unique (derivative j)

end SymPlGH
