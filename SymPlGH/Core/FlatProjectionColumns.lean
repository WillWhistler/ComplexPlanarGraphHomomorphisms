module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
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
# Flat column restrictions of Hermitian projections
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Matrix InnerProductSpace

variable {I : Type*} [Fintype I]

/-- When an entry of a Hermitian projection attains the
Cauchy–Schwarz bound from both diagonal entries, its columns
are proportional with the indicated coefficient. -/
theorem flatProjection_column_product (A : Matrix I I ℂ) (hermitian : A.IsHermitian)
    (idempotent : A * A = A) {c : ℝ} (positive : 0 < c) {x y : I}
    (atX : A x x = (c : ℂ)) (atY : A y y = (c : ℂ)) (flat : ‖A x y‖ = c) (i : I) :
    A i x * A x y = (c : ℂ) * A i y := by
  let v (j : I) : EuclideanSpace ℂ I := WithLp.toLp 2 (A.col j)
  have gram (j k : I) : ⟪v j, v k⟫_ℂ = A j k := by
    calc
      _ = (Aᴴ * A) j k := by
        rw [PiLp.inner_apply,Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro t _
        change A t k * star (A t j) = star (A t j) * A t k
        exact mul_comm _ _
      _ = _ := by rw [hermitian.eq,idempotent]
  have length (j : I) (d : A j j = (c : ℂ)) : ‖v j‖ = Real.sqrt c := by
    rw [← Real.sqrt_sq (norm_nonneg (v j)),norm_sq_eq_re_inner (𝕜 := ℂ),gram,d]
    rfl
  have nonzero (j : I) (d : A j j = (c : ℂ)) : v j ≠ 0 := by
    intro zero
    have live := Real.sqrt_pos.mpr positive
    rw [← length j d,zero,norm_zero] at live
    exact (lt_irrefl (0 : ℝ)) live
  obtain ⟨s,_,proportional⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) (nonzero x atX) (nonzero y atY)).mp (by
    rw [gram,flat,length x atX,length y atY,← pow_two,Real.sq_sqrt positive.le])
  have read (j : I) : A j y = s * A j x := congrArg (fun q : EuclideanSpace ℂ I => q j) proportional
  rw [read x,atX,read i]
  ring

/-- On a flat component, a subprojection has the same column
as its parent up to the ratio of their diagonal entries. -/
theorem flatProjection_subprojection_column (classes : Setoid I) (A B : Matrix I I ℂ)
    (hermitian : A.IsHermitian) (idempotent : A * A = A) (absorbs : A * B = B)
    {c : ℝ} (positive : 0 < c) (diagonal : ∀ i, A i i = (c : ℂ))
    (outside : ∀ i j, ¬ classes.r i j → A i j = 0)
    (flat : ∀ i j, classes.r i j → ‖A i j‖ = c)
    {i x : I} (same : classes.r i x) : (c : ℂ) * B i x = A i x * B x x := by
  calc
    _ = (c : ℂ) * (A * B) i x := by rw [absorbs]
    _ = A i x * (A * B) x x := by
      simp only [Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hit : classes.r x j
      · rw [flatProjection_column_product A hermitian idempotent positive
          (diagonal x) (diagonal j) (flat x j hit) i]
      · have miss : ¬ classes.r i j := fun h => hit (classes.trans (classes.symm same) h)
        rw [outside i j miss,outside x j hit,mul_zero,mul_zero,zero_mul]
    _ = _ := by rw [absorbs]

end SymPlGH.Core
