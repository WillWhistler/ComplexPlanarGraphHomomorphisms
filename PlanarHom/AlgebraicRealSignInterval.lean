/-
Adapted from `planar-homomorphisms-lean/PlanarHom/AlgebraicRealSignInterval.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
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
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.WithTopology

/-! # Fixed rational sign intervals around algebraic real constants

Separability supplies a simple root. Factoring out its real linear factor and
using continuity gives a rational interval on which a fixed rational polynomial
has precisely the sign of `t-a`. Only fixed program data is selected here.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.AlgebraicRealSignInterval
open Polynomial

theorem interval_of_positive_factor (p : ℚ[X]) (q : ℝ[X]) (a : ℝ)
    (hp : p.map (algebraMap ℚ ℝ) = (X-C a)*q) (hq : 0 < q.eval a) :
    ∃ l u : ℚ, (l:ℝ) < a ∧ a < (u:ℝ) ∧
      ∀ t : ℚ, l ≤ t → t ≤ u → (0 ≤ p.eval t ↔ a ≤ (t:ℝ)) := by
  have hpos : ∀ᶠ t in nhds a, 0 < q.eval t :=
    continuousAt_const.eventually_lt q.continuousAt hq
  obtain ⟨δ, hδ, hδq⟩ := Metric.eventually_nhds_iff.mp hpos
  obtain ⟨l, hla, hla'⟩ := exists_rat_btwn (show a-δ < a by linarith)
  obtain ⟨u, hau, hau'⟩ := exists_rat_btwn (show a < a+δ by linarith)
  refine ⟨l, u, hla', hau, ?_⟩
  intro t ht ht'
  have htl : (l:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht
  have htu : (t:ℝ) ≤ (u:ℝ) := by exact_mod_cast ht'
  have hdist : dist (t:ℝ) a < δ := by rw [Real.dist_eq]; apply abs_lt.mpr; constructor <;> linarith
  have hqt : 0 < q.eval (t:ℝ) := hδq hdist
  have he : ((p.eval t : ℚ):ℝ) = ((t:ℝ)-a)*q.eval (t:ℝ) := by
    change (algebraMap ℚ ℝ) (p.eval t) = _
    rw [← Polynomial.eval₂_at_apply (algebraMap ℚ ℝ), ← Polynomial.eval_map, hp]
    simp
  rw [← Rat.cast_nonneg (K:=ℝ), he, mul_nonneg_iff_of_pos_right hqt, sub_nonneg]

theorem exists_sign_interval (a : ℝ) (ha : IsAlgebraic ℚ a) :
    ∃ p : ℚ[X], ∃ l u : ℚ, (l:ℝ) < a ∧ a < (u:ℝ) ∧
      ∀ t : ℚ, l ≤ t → t ≤ u → (0 ≤ p.eval t ↔ a ≤ (t:ℝ)) := by
  let p := minpoly ℚ a
  let P := p.map (algebraMap ℚ ℝ)
  have hr : P.IsRoot a := by
    change P.eval a = 0
    simpa [P, p, Polynomial.eval_map, Polynomial.aeval_def] using minpoly.aeval ℚ a
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hs : p.Separable := (minpoly.irreducible ha.isIntegral).separable
  have hd : P.derivative.eval a ≠ 0 := by
    simpa [P, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def] using
      hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a)
  have hqa : q.eval a ≠ 0 := by
    simpa [hq, Polynomial.derivative_mul] using hd
  rcases lt_or_gt_of_ne hqa with hn | hp
  · have hmap : (-p).map (algebraMap ℚ ℝ) = (X-C a)*(-q) := by
      rw [Polynomial.map_neg]
      change -P = _
      rw [hq]
      ring
    obtain ⟨l, u, hl, hu, ht⟩ := interval_of_positive_factor (-p) (-q) a hmap (by simpa using neg_pos.mpr hn)
    exact ⟨-p, l, u, hl, hu, ht⟩
  · obtain ⟨l, u, hl, hu, ht⟩ := interval_of_positive_factor p q a hq hp
    exact ⟨p, l, u, hl, hu, ht⟩

end PlanarHom.AlgebraicRealSignInterval
