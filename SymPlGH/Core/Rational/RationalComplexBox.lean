module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Instances.Real.Lemmas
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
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
# Rational coordinate boxes in an open complex neighbourhood

Each coordinate may range independently over infinitely many
rational real parts and imaginary parts. The real parts can be
chosen nonzero, so every box point has nonzero coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical

private theorem rationalInterval_infinite {a b : ℝ} (h : a < b) :
    (Set.Ioo a b ∩ Set.range ((↑) : ℚ → ℝ)).Infinite := by
  obtain ⟨p,ap,pb⟩ := exists_rat_btwn h
  obtain ⟨q,pq,qb⟩ := exists_rat_btwn pb
  have pq' : p < q := Rat.cast_lt.mp pq
  refine ((Set.Ioo_infinite pq').image (Rat.cast_injective (α := ℝ)).injOn).mono ?_
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨⟨ap.trans (Rat.cast_lt.mpr ht.1), (Rat.cast_lt.mpr ht.2).trans qb⟩, ⟨t,rfl⟩⟩

/-- Every nonempty open set of complex tuples contains a rational box: the tuples `u + i v` with each
coordinate of `u` in an infinite set of nonzero rationals and each coordinate of `v` in an infinite set of
rationals. -/
theorem exists_rationalComplexBox_of_isOpen {T : Type} [Fintype T] {U : Set (T → ℂ)}
    (openU : IsOpen U) {z₀ : T → ℂ} (inside : z₀ ∈ U) :
    ∃ (re im : T → Set ℝ), (∀ t, (re t).Infinite) ∧ (∀ t, (im t).Infinite) ∧
      (∀ t, re t ⊆ Set.range ((↑) : ℚ → ℝ)) ∧ (∀ t, im t ⊆ Set.range ((↑) : ℚ → ℝ)) ∧
      (∀ t, 0 ∉ re t) ∧
      ∀ u v : T → ℝ, (∀ t, u t ∈ re t) → (∀ t, v t ∈ im t) →
        (fun t => (u t : ℂ) + Complex.I * (v t : ℂ)) ∈ U := by
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp openU z₀ inside
  let radius := ε / 3
  have radiusPos : 0 < radius := div_pos pos (by norm_num)
  let re (t : T) := (Set.Ioo ((z₀ t).re-radius) ((z₀ t).re+radius) ∩
    Set.range ((↑) : ℚ → ℝ)) \ {0}
  let im (t : T) := Set.Ioo ((z₀ t).im-radius) ((z₀ t).im+radius) ∩
    Set.range ((↑) : ℚ → ℝ)
  refine ⟨re,im,fun t => (rationalInterval_infinite (by linarith)).sdiff (Set.finite_singleton 0),
    fun t => rationalInterval_infinite (by linarith),fun _ _ hx => hx.1.2,fun _ _ hx => hx.2,
    fun _ hx => hx.2 rfl,fun u v hu hv => ?_⟩
  apply ball
  rw [Metric.mem_ball,dist_pi_lt_iff pos]
  intro t
  have reBound : |u t - (z₀ t).re| < radius := by
    rw [abs_lt]
    exact ⟨by linarith [(hu t).1.1.1], by linarith [(hu t).1.1.2]⟩
  have imBound : |v t - (z₀ t).im| < radius := by
    rw [abs_lt]
    exact ⟨by linarith [(hv t).1.1], by linarith [(hv t).1.2]⟩
  have zRead : z₀ t = ((z₀ t).re : ℂ) + Complex.I * ((z₀ t).im : ℂ) := by
    rw [mul_comm Complex.I]
    exact (Complex.re_add_im (z₀ t)).symm
  rw [dist_eq_norm]
  have split : (u t : ℂ) + Complex.I * (v t : ℂ) - z₀ t =
      ((u t - (z₀ t).re : ℝ) : ℂ) + Complex.I * ((v t - (z₀ t).im : ℝ) : ℂ) := by
    calc
      _ = (u t : ℂ) + Complex.I * (v t : ℂ) -
          (((z₀ t).re : ℂ) + Complex.I * ((z₀ t).im : ℂ)) :=
        congrArg (fun z : ℂ => (u t : ℂ) + Complex.I * (v t : ℂ) - z) zRead
      _ = _ := by rw [Complex.ofReal_sub,Complex.ofReal_sub]; ring
  rw [split]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  dsimp only [radius] at reBound imBound
  linarith

end SymPlGH
