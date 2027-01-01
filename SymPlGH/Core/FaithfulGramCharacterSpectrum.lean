module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Artinian.Instances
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
public import Mathlib.Algebra.Divisibility.Prod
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
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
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
public import Mathlib.Tactic.TypeStar

/-!
# Characters of a finite faithful Gram algebra

Faithfulness excludes nilpotents in a commutative involutive algebra.
A finite algebra of this form over an algebraically closed field
splits into its scalar character coordinates.
-/

@[expose] public section

namespace SymPlGH

variable {A : Type*} [CommRing A] [StarRing A]

/-- Faithful multiplication by adjoints makes the commutative
unit algebra reduced. -/
theorem isReduced_of_faithful_gram (faithful : ∀ a : A, a * star a = 0 → a = 0) : IsReduced A := by
  have squareZero (a : A) (zero : a ^ 2 = 0) : a = 0 := by
    have vanished : (a * star a) * star (a * star a) = 0 := by
      rw [star_mul, star_star]
      calc
        _ = (a * a) * (star a * star a) := by ac_rfl
        _ = _ := by rw [← pow_two a, zero, zero_mul]
    exact faithful a (faithful (a * star a) vanished)
  have powerZero (n : ℕ) : ∀ a : A, a ^ (2 ^ n) = 0 → a = 0 := by
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih =>
      intro a ha
      apply ih
      apply squareZero
      rwa [← pow_mul, ← pow_succ]
  have bound (n : ℕ) : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have positive : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega
  refine ⟨fun a ⟨n, h⟩ => powerZero n a (pow_eq_zero_of_le (bound n) h)⟩

variable (K : Type*) [Field K] [IsAlgClosed K] [Algebra K A] [Module.Finite K A]

/-- A finite faithful Gram algebra is the function algebra on
its maximal-spectrum characters, over its original base field. -/
noncomputable def faithfulGramCharacterSpectrum (faithful : ∀ a : A, a * star a = 0 → a = 0) :
    A ≃ₐ[K] MaximalSpectrum A → K := by
  letI : IsReduced A := isReduced_of_faithful_gram faithful
  letI : IsArtinianRing A := IsArtinianRing.of_finite K A
  letI field (m : MaximalSpectrum A) : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field m.asIdeal
  let coordinates := (IsArtinianRing.equivPi A).restrictScalars K
  exact coordinates.trans (AlgEquiv.piCongrRight fun m =>
    (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m.asIdeal))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm)

end SymPlGH
