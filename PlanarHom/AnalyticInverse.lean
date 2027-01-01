/-
Adapted from `planar-homomorphisms-lean/PlanarHom/AnalyticInverse.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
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
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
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
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.WithTopology

/-!
# Analytic inverses patched by injectivity

A locally invertible analytic map with global injectivity has a single analytic
inverse throughout its image. Domain and codomain may differ, as needed for the
matrix support space and its continuous dual in Lemma 4.5.
-/

@[expose] public section

open scoped Topology
open Filter
noncomputable section

namespace PlanarHom.AnalyticInverse

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The global choice inverse agrees locally with the analytic inverse supplied
by the inverse function theorem, because the original map is injective. -/
theorem analyticAt_invFun_of_equiv {f : E → F} (hinj : Function.Injective f)
    (x : E) (hf : AnalyticAt ℝ f x) (e : E ≃L[ℝ] F)
    (he : fderiv ℝ f x = (e : E →L[ℝ] F)) :
    AnalyticAt ℝ (Function.invFun f) (f x) := by
  have hd : HasStrictFDerivAt f (e : E →L[ℝ] F) x := by
    simpa only [he] using hf.hasStrictFDerivAt
  let g := hd.toOpenPartialHomeomorph f
  have hx : x ∈ g.source := hd.mem_toOpenPartialHomeomorph_source
  have hy : f x ∈ g.target := hd.image_mem_toOpenPartialHomeomorph_target
  have hg : AnalyticAt ℝ g.symm (f x) := by
    exact g.analyticAt_symm' hx hf he
  apply hg.congr
  filter_upwards [g.open_target.mem_nhds hy] with y hy'
  have hgy : f (g.symm y) = y := g.right_inv hy'
  calc
    g.symm y = Function.invFun f (f (g.symm y)) := (Function.leftInverse_invFun (f := f) hinj (g.symm y)).symm
    _ = Function.invFun f y := by rw [hgy]

/-- A bijective linear derivative gives the required continuous linear
equivalence in finite dimension. -/
theorem analyticAt_invFun {f : E → F} [FiniteDimensional ℝ E]
    (hinj : Function.Injective f) (x : E) (hf : AnalyticAt ℝ f x)
    (hderiv : Function.Bijective (fderiv ℝ f x)) :
    AnalyticAt ℝ (Function.invFun f) (f x) := by
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hderiv).toContinuousLinearEquiv
  apply analyticAt_invFun_of_equiv hinj x hf e
  rfl

/-- Global injectivity patches all local analytic inverses on the image. -/
theorem analyticOnNhd_invFun [FiniteDimensional ℝ E] {f : E → F}
    (hinj : Function.Injective f) (hf : ∀ x, AnalyticAt ℝ f x)
    (hderiv : ∀ x, Function.Bijective (fderiv ℝ f x)) :
    AnalyticOnNhd ℝ (Function.invFun f) (Set.range f) := by
  rintro y ⟨x, rfl⟩
  exact analyticAt_invFun hinj x (hf x) (hderiv x)

/-- Applying the inverse along an analytic curve in the range preserves
analyticity; this is the continuation-curve interface. -/
theorem analyticAt_invFun_comp [FiniteDimensional ℝ E] {f : E → F}
    (hinj : Function.Injective f) (hf : ∀ x, AnalyticAt ℝ f x)
    (hderiv : ∀ x, Function.Bijective (fderiv ℝ f x))
    {a : ℝ → F} {t : ℝ} (ha : AnalyticAt ℝ a t) (hmem : a t ∈ Set.range f) :
    AnalyticAt ℝ (fun s => Function.invFun f (a s)) t :=
  (analyticOnNhd_invFun hinj hf hderiv _ hmem).comp ha

end PlanarHom.AnalyticInverse
