module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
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
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.CategoryTheory.Limits.Types.Images
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Square-root lift of a path leaving zero

The positive interval has an ordinary continuous branch of the root.
The square-root norm gives continuity at the initial branch point.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval
open scoped Topology

/-- A continuous path starting at zero and avoiding zero afterwards has
a continuous square-root lift on its whole closed parameter interval. -/
theorem exists_pathSquareRoot (curve : C(I,ℂ)) (start : curve 0 = 0)
    (off : ∀ t : I, 0 < t → curve t ≠ 0) :
    ∃ lift : C(I,ℂ), lift 0 = 0 ∧ ∀ t : I, lift t ^ 2 = curve t := by
  let arc : Path 0 (curve 1) := ⟨curve,start,rfl⟩
  let positive := Ioi (0 : ℝ)
  have domain : IsSimplyConnected positive := by
    let : ContractibleSpace positive :=
      (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩
    change SimplyConnectedSpace positive
    infer_instance
  have avoids : 0 ∉ arc.extend '' positive := by
    rintro ⟨t,tPos,zero⟩
    have clean : 0 < t := tPos
    by_cases within : t ≤ 1
    · rw [arc.extend_apply ⟨clean.le,within⟩] at zero
      exact off ⟨t,clean.le,within⟩ clean zero
    · rw [arc.extend_of_one_le (le_of_not_ge within)] at zero
      exact off 1 zero_lt_one zero
  obtain ⟨root,rootContinuous,squared⟩ := Complex.exists_continuousOn_pow_eq domain isOpen_Ioi
    arc.extend.continuous.continuousOn avoids (by decide : (2 : ℕ) ≠ 0)
  let lift (t : I) := root (t : ℝ)
  have read (t : I) : lift t ^ 2 = curve t := (squared (t : ℝ)).trans (arc.extend_extends' t)
  have zero : lift 0 = 0 := by
    by_contra nonzero
    exact pow_ne_zero 2 nonzero ((read 0).trans start)
  have normRead (t : I) : ‖lift t‖ = Real.sqrt ‖curve t‖ := by
    have sq : ‖lift t‖ ^ 2 = ‖curve t‖ := (norm_pow _ _).symm.trans (congrArg norm (read t))
    rw [← sq,Real.sqrt_sq (norm_nonneg _)]
  have cont : Continuous lift := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases first : t = 0
    · subst t
      rw [ContinuousAt,zero,tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [normRead]
      have gCont : Continuous (fun t : I => Real.sqrt ‖curve t‖) :=
        Real.continuous_sqrt.comp (continuous_norm.comp curve.continuous)
      have gAt := gCont.continuousAt (x := (0 : I))
      rw [ContinuousAt] at gAt
      simpa only [start,norm_zero,Real.sqrt_zero] using gAt
    · have tPos : (0 : ℝ) < t := lt_of_le_of_ne t.prop.1 (fun eq => first (Subtype.ext eq.symm))
      have near : positive ∈ 𝓝 (t : ℝ) := isOpen_Ioi.mem_nhds tPos
      exact (rootContinuous.continuousAt near).comp continuous_subtypeVal.continuousAt
  exact ⟨⟨lift,cont⟩,zero,read⟩

end PlanarHom.MultiGraph
