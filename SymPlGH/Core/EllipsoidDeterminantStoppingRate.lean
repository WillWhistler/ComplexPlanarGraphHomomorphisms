module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Action.ConjAct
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
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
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
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.CauSeqFilter
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.WithTopology

/-!
# Explicit halving rate for guarded ellipsoid determinants

The physical determinant contraction factor is at most
`1−1/(8n)`. Every block of `8n` cuts reduces the determinant by
at least one half, giving a polynomial iteration schedule for a
dyadic target determinant threshold.
-/

@[expose] public section

namespace SymPlGH.Core

/-- A block of `8n` physical determinant contractions gives at
least a factor-two decrease in dimension `n≥2`. -/
theorem ellipsoid_det_contraction_block_le_half
    (n : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (8 * (n : ℝ))) ^ (8 * n) ≤
      (1 / 2 : ℝ) := by
  have hblock :
      (1 - (1 : ℝ) / (8 * n : ℕ)) ^ (8 * n) ≤
        Real.exp (-1) :=
    Real.one_sub_div_pow_le_exp_neg
      (n := 8 * n) (t := 1)
      (by exact_mod_cast
        (show 1 ≤ 8 * n by omega))
  have hfactor :
      (1 - 1 / (8 * (n : ℝ))) ^ (8 * n) ≤
        Real.exp (-1) := by
    simpa only [Nat.cast_mul,
      Nat.cast_ofNat] using hblock
  have hexp : Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    have h := Real.exp_one_gt_two
    simpa only [one_div] using
      (one_div_lt_one_div_of_lt
        (by norm_num) h)
  exact hfactor.trans hexp.le

/-- `t` complete blocks contract the determinant by at least
`2⁻ᵗ`, with no asymptotic notation. -/
theorem ellipsoid_det_contraction_blocks_le_two_pow
    (n t : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (8 * (n : ℝ))) ^
        ((8 * n) * t) ≤
      (1 / 2 : ℝ) ^ t := by
  rw [pow_mul]
  exact pow_le_pow_left₀
    (by
      have hnReal : (2 : ℝ) ≤ n := by
        exact_mod_cast hn
      apply pow_nonneg
      apply sub_nonneg.mpr
      apply (div_le_iff₀ (by positivity :
        (0 : ℝ) < 8 * n)).2
      nlinarith)
    (ellipsoid_det_contraction_block_le_half n hn) t

/-- Any later cut count inherits the same dyadic decrease. -/
theorem ellipsoid_det_contraction_le_two_pow
    (n t cuts : ℕ) (hn : 2 ≤ n)
    (hcuts : (8 * n) * t ≤ cuts) :
    (1 - 1 / (8 * (n : ℝ))) ^ cuts ≤
      (1 / 2 : ℝ) ^ t := by
  have hnReal : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hfactor₀ :
      (0 : ℝ) ≤
        1 - 1 / (8 * n) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity :
      (0 : ℝ) < 8 * n)).2
    nlinarith
  have hfactor₁ :
      1 - 1 / (8 * (n : ℝ)) ≤ 1 := by
    exact sub_le_self _ (by positivity)
  exact
    (pow_le_pow_of_le_one
      hfactor₀ hfactor₁ hcuts).trans
      (ellipsoid_det_contraction_blocks_le_two_pow
        n t hn)

end SymPlGH.Core
