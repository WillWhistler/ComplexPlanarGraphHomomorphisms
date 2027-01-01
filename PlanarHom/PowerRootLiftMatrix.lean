/-
Adapted from `planar-homomorphisms-lean/PlanarHom/PowerRootLiftMatrix.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.BigOperators.Fin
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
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

/-! # A fixed cyclic matrix lift for algebraic power roots

If `A` has eigenvalue `r^n`, its cyclic `n`-block lift has eigenvalue `r`.
This construction uses only matrix entries, zeros and ones. In particular it
does not assume a factorization, root-finding, or eigenvector algorithm.
-/

@[expose] public section

noncomputable section
namespace PlanarHom.PowerRootLiftMatrix
open scoped BigOperators
open Matrix

variable {R : Type*} [CommRing R] {J : Type*} [Fintype J] [DecidableEq J]

def lift (n : ℕ) (A : Matrix J J R) : Matrix (Fin n × J) (Fin n × J) R :=
  fun i j => if h : i.1.val + 1 < n then
    if j.1 = ⟨i.1.val + 1, h⟩ then if j.2 = i.2 then 1 else 0 else 0
  else if j.1.val = 0 then A i.2 j.2 else 0

def eigenvector (n : ℕ) (r : R) (v : J → R) : (Fin n × J) → R :=
  fun i => r ^ i.1.val * v i.2

theorem lift_mulVec (n : ℕ) (A : Matrix J J R) {r : R} (v : J → R) (i : Fin n × J) :
    (lift n A *ᵥ eigenvector n r v) i =
      if h : i.1.val + 1 < n then r^(i.1.val+1) * v i.2
      else (A *ᵥ v) i.2 := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, lift, eigenvector]
  split_ifs with h
  · simp [h]
  · have hn : 0 < n := Nat.zero_lt_of_lt i.1.isLt
    let z : Fin n := ⟨0, hn⟩
    have hz (j : Fin n) : j.val = 0 ↔ j = z := by simp [z, Fin.ext_iff]
    simp [h, hz, z]

theorem lift_eigen (n : ℕ) (A : Matrix J J R) (r : R) (v : J → R)
    (hv : A *ᵥ v = (r^n) • v) :
    lift n A *ᵥ eigenvector n r v = r • eigenvector n r v := by
  funext i
  rw [lift_mulVec]
  split_ifs with h
  · simp [eigenvector, pow_succ, mul_assoc, mul_comm, mul_left_comm]
  · have he : n = i.1.val + 1 := by omega
    rw [hv]
    simp only [eigenvector, Pi.smul_apply, smul_eq_mul]
    rw [show r^n = r^(i.1.val+1) from congrArg (fun k => r^k) he, pow_succ]
    ring

theorem eigenvector_ne_zero (n : ℕ) (hn : 0 < n) (r : R) (v : J → R)
    (hv : v ≠ 0) : eigenvector n r v ≠ 0 := by
  intro h
  apply hv
  funext j
  have he := congrFun h (⟨0, hn⟩, j)
  simpa [eigenvector] using he

theorem lift_map {S : Type*} [CommRing S] (f : R →+* S)
    (n : ℕ) (A : Matrix J J R) :
    (lift n A).map f = lift n (A.map f) := by
  ext i j
  simp only [Matrix.map_apply, lift]
  split_ifs <;> simp

theorem charpoly_eval_zero_of_eigen {K : Type*} [Field K]
    (A : Matrix J J K) (r : K) (v : J → K)
    (hv : v ≠ 0) (he : A *ᵥ v = r • v) : A.charpoly.eval r = 0 := by
  rw [Matrix.eval_charpoly]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, he]
  funext j
  simp [Matrix.scalar, Matrix.mulVec, dotProduct, Matrix.diagonal, Pi.smul_apply]

end PlanarHom.PowerRootLiftMatrix
