module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue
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
public import Mathlib.Algebra.BigOperators.Associated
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
public import Mathlib.Algebra.Ring.Action.Pointwise.Set
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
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
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# A small image circle crosses each marked ray once

A positive source-arm segment maps into its named target ray.
Continuity allows the source circle to be small enough that its
image never reaches any marked arm's endpoint norm.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set Metric

/-- A nonnegative real times a unit complex number has modulus the real number. -/
theorem norm_positive_mul_circle (a : ℝ) (nonneg : 0 ≤ a) (u : Circle) :
    ‖(a : ℂ) * (u : ℂ)‖ = a := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nonneg,Circle.norm_coe,mul_one]

/-- A sufficiently small source circle hits each marked target ray
only in the corresponding original arm direction. The arm
hypothesis is forward containment in a positive ray. -/
theorem exists_smallCircle_with_unique_markedRays {J : Type*} [Finite J]
    (f : ℂ ≃ₜ ℂ) (x : ℂ) {R : ℝ} (positive : 0 < R)
    (source target : J → Circle)
    (arms : ∀ (j : J) (s : ℝ), 0 < s → s ≤ R →
      ∃ t : ℝ, 0 < t ∧ f (x + (s : ℂ) * (source j : ℂ)) - f x = (t : ℂ) * (target j : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      (∀ j : J, ∃ t : ℝ, 0 < t ∧ f (x + (r : ℂ) * (source j : ℂ)) - f x = (t : ℂ) * (target j : ℂ)) ∧
      ∀ (j : J) (u : Circle) (t : ℝ), 0 < t →
        f (x + (r : ℂ) * (u : ℂ)) - f x = (t : ℂ) * (target j : ℂ) → u = source j := by
  classical
  have endpoints (j : J) := arms j R positive le_rfl
  choose radius radiusPos endpoint using endpoints
  have someLower : ∃ M : ℝ, 0 < M ∧ ∀ j : J, M ≤ radius j := by
    by_cases live : Nonempty J
    · let _ := Fintype.ofFinite J
      let values := Finset.univ.image radius
      have mem (j : J) : radius j ∈ values :=
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
      have nonempty : values.Nonempty := ⟨_,mem (Classical.choice live)⟩
      let M := values.min' nonempty
      obtain ⟨j,_,read⟩ := Finset.mem_image.mp (values.min'_mem nonempty)
      have MPos : 0 < M := by
        change 0 < values.min' nonempty
        rw [← read]
        exact radiusPos j
      exact ⟨M,MPos,fun j => values.min'_le _ (mem j)⟩
    · exact ⟨1,zero_lt_one,fun j => (live ⟨j⟩).elim⟩
  obtain ⟨M,Mpos,lower⟩ := someLower
  obtain ⟨δ,δPos,near⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt M Mpos
  let r := min R δ / 2
  have rPos : 0 < r := div_pos (lt_min positive δPos) (by norm_num)
  have rSmall : r ≤ R := (div_le_self (lt_min positive δPos).le (by norm_num)).trans (min_le_left _ _)
  have rNear : r < δ := (div_lt_self (lt_min positive δPos) (by norm_num)).trans_le (min_le_right _ _)
  refine ⟨r,rPos,rSmall,fun j => arms j r rPos rSmall,?_⟩
  intro j u t tPos onRay
  have sourceNear : dist (x + (r : ℂ) * (u : ℂ)) x < δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_positive_mul_circle r rPos.le u]
    exact rNear
  have targetNear : ‖f (x + (r : ℂ) * (u : ℂ)) - f x‖ < M := by
    rw [← dist_eq_norm]
    exact near sourceNear
  rw [onRay,norm_positive_mul_circle t tPos.le (target j)] at targetNear
  let h (s : ℝ) := ‖f (x + (s : ℂ) * (source j : ℂ)) - f x‖
  have hContinuous : Continuous h := by
    unfold h
    exact (f.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub
      continuous_const |>.norm
  have hZero : h 0 = 0 := by simp [h]
  have hEnd : h R = radius j := by
    change ‖f (x + (R : ℂ) * (source j : ℂ)) - f x‖ = _
    rw [endpoint,norm_positive_mul_circle _ (radiusPos j).le]
  have sample : t ∈ Icc (h 0) (h R) := by
    rw [hZero,hEnd]
    exact ⟨tPos.le,targetNear.le.trans (lower j)⟩
  obtain ⟨s,sRange,hAt⟩ := (intermediate_value_Icc positive.le hContinuous.continuousOn) sample
  have sPos : 0 < s := by
    refine lt_of_le_of_ne sRange.1 (fun zero => ?_)
    rw [← zero,hZero] at hAt
    exact tPos.ne' hAt.symm
  obtain ⟨q,qPos,arm⟩ := arms j s sPos sRange.2
  have qEq : q = t := by
    change ‖f (x + (s : ℂ) * (source j : ℂ)) - f x‖ = t at hAt
    rwa [arm,norm_positive_mul_circle q qPos.le] at hAt
  have same : (r : ℂ) * (u : ℂ) = (s : ℂ) * (source j : ℂ) := by
    rw [qEq] at arm
    exact add_left_cancel (f.injective (sub_left_inj.mp (onRay.trans arm.symm)))
  have sameRadii := congrArg norm same
  rw [norm_positive_mul_circle r rPos.le,norm_positive_mul_circle s sPos.le] at sameRadii
  apply Circle.ext
  rw [sameRadii] at same
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr sPos.ne') same

end PlanarHom.PlaneOrientation
