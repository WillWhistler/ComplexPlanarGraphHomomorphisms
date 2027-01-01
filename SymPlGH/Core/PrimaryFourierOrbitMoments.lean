module

public import SymPlGH.Problem.TwoSorted.TwoSortedEdgeGaugeValue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Galois.Basic
public import SymPlGH.Core.Finite.FinitePositiveRationalDenominator
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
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
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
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
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TautoSet
public import Mathlib.Tactic.TypeStar

/-!
# Projected root-valued moments on degree orbits

A degree slot selects an original label and a conjugating power.
If two such selections give the same slot, they have the same
label and agree on every original root. This gives a Galois
coherent moment table with no new marks at unassigned degrees.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {n count modulus : ℕ} [NeZero n]

def degreeSlots : Fin n ≃ ZMod n where
  toFun d := d.val
  invFun d := ⟨d.val,d.val_lt⟩
  left_inv d := Fin.ext (ZMod.val_natCast_of_lt d.isLt)
  right_inv := ZMod.natCast_zmod_val

def unitMulDegree (u : (ZMod n)ˣ) : Equiv.Perm (ZMod n) where
  toFun d := (u : ZMod n) * d
  invFun d := (↑u⁻¹ : ZMod n) * d
  left_inv d := by change (↑u⁻¹ : ZMod n) * ((u : ZMod n) * d) = d; rw [← mul_assoc,Units.inv_mul,one_mul]
  right_inv d := by change (u : ZMod n) * ((↑u⁻¹ : ZMod n) * d) = d; rw [← mul_assoc,Units.mul_inv,one_mul]

/-- Multiplication by a unit permutes the literal degree slots. -/
def primaryPhaseDegreePerm (u : (ZMod n)ˣ) : Equiv.Perm (Fin n) :=
  degreeSlots.trans ((unitMulDegree u).trans degreeSlots.symm)

/-- The degree permutation by a unit `u` sends `d` to `u * d mod n`. -/
@[simp] theorem primaryPhaseDegreePerm_val (u : (ZMod n)ˣ) (d : Fin n) :
    (primaryPhaseDegreePerm u d).val = (u : ZMod n).val * d.val % n := by
  change ((u : ZMod n) * (d.val : ZMod n)).val = _
  rw [ZMod.val_mul,ZMod.val_natCast_of_lt d.isLt]

/-- The degree permutation of `1` is the identity. -/
@[simp] theorem primaryPhaseDegreePerm_one (d : Fin n) : primaryPhaseDegreePerm 1 d = d := by
  apply degreeSlots.injective
  simp only [primaryPhaseDegreePerm,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact one_mul _

variable (anchor : Fin count → Fin n)

def OnOrbit (degree : Fin n) (p : Fin count × (ZMod n)ˣ) : Prop :=
  primaryPhaseDegreePerm p.2 (anchor p.1) = degree

/-- Choose the original label and conjugating power at a used degree. -/
def primaryPhaseOrbitLabel (degree : Fin n) : Option (Fin count × (ZMod n)ˣ) :=
  if h : ∃ p, OnOrbit anchor degree p then some h.choose else none

variable {K X Y : Type*} [Field K] [Fintype Y]
    (source : Fin count → X → Y → K) (copies : ℕ)

variable (big : 1 < n) (copiesPositive : 0 < copies)
    (distinct : Function.Injective anchor) (divides : ∀ j, (anchor j).val ∣ n)
    (overlap : ∀ j, modulus ∣ n / (anchor j).val)
    (rootValues : ∀ j x y, source j x y = 0 ∨ source j x y ^ modulus = 1)

variable [Algebra ℚ K] {ζ : K} (primitive : IsPrimitiveRoot ζ n)
    (period : modulus ∣ n)

end SymPlGH.TwoSorted
