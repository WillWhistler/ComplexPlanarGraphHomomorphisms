module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# A nondegenerate prime-power Gram matrix has a unit entry

Reduction modulo the residue prime sends every nonunit entry to zero.
An invertible positive-dimensional Gram matrix cannot reduce to the
zero matrix. This supplies the mathematical witness required by the
source-paid minimum-valuation pivot selector.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix

/-- In a prime-power residue ring, an element is a unit exactly when
its reduction modulo the residue prime is nonzero. -/
theorem primePower_isUnit_iff_residue_ne_zero
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (x : ZMod (p ^ a)) :
    IsUnit x ↔
      ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt ha))
        (ZMod p) x ≠ 0 := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let f : ZMod (p ^ a) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt ha)) (ZMod p)
  have hcast : f x = (x.val : ZMod p) := by
    rw [ZMod.castHom_apply, ← ZMod.natCast_val]
  constructor
  · intro hunit hzero
    have hnondvd : ¬ p ∣ x.val := by
      have hnat : IsUnit ((x.val : ℕ) : ZMod (p ^ a)) := by
        simpa only [ZMod.natCast_zmod_val] using hunit
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).1 hnat
    apply hnondvd
    exact (ZMod.natCast_eq_zero_iff _ _).1
      (hcast ▸ hzero)
  · intro hnonzero
    have hnondvd : ¬ p ∣ x.val := by
      intro hdiv
      apply hnonzero
      rw [hcast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    have hnat : IsUnit ((x.val : ℕ) : ZMod (p ^ a)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).2 hnondvd
    simpa only [ZMod.natCast_zmod_val] using hnat

/-- If both diagonal entries reduce to zero but an off-diagonal
entry is a unit, the symmetric two-generator Gram determinant is a
unit. This holds at `p=2` without an alternating hypothesis. -/
theorem primePower_pairGram_det_isUnit
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d : ZMod (p ^ a))
    (hb : ¬ IsUnit b) (hc : IsUnit c) (hd : ¬ IsUnit d) :
    IsUnit (b * d - c * c) := by
  letI : NeZero (p ^ a) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos a)⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  let f : ZMod (p ^ a) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt ha)) (ZMod p)
  have hbzero : f b = 0 := by
    by_contra hne
    exact hb ((primePower_isUnit_iff_residue_ne_zero
      p a hp ha b).2 hne)
  have hdzero : f d = 0 := by
    by_contra hne
    exact hd ((primePower_isUnit_iff_residue_ne_zero
      p a hp ha d).2 hne)
  have hcne : f c ≠ 0 :=
    (primePower_isUnit_iff_residue_ne_zero p a hp ha c).1 hc
  apply (primePower_isUnit_iff_residue_ne_zero
    p a hp ha (b * d - c * c)).2
  change f (b * d - c * c) ≠ 0
  rw [map_sub, map_mul, map_mul, hbzero, hdzero]
  apply sub_ne_zero.mpr
  simpa only [zero_mul] using
    (mul_ne_zero hcne hcne).symm

end SymPlGH.Core
