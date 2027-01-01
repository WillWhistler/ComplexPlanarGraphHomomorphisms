module

public import SymPlGH.Core.Finite.FiniteTorusRelationTests
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Star.Pi
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Adjoin.Dimension
public import Mathlib.RingTheory.Adjoin.Singleton
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Factoring a torus point into single-table specializations

A point whose Laurent character respects the relations of a finite
family defines a character on the image of simultaneous evaluation.
An algebraically closed coefficient field has divisible units.
The character extends to the product of the unit groups and
therefore factors into one homomorphism for each source table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators

variable {I J G : Type*} [Fintype I] [Fintype J] [CommGroup G]

/-- In a divisible group, if `B` satisfies every character relation satisfied by all the points `A
    j`, there are endomorphisms `ψ j` with `B i = ∏ j, ψ j (A j i)`. -/
theorem exists_torusCharacterFactors_of_relations [IsDivisibleBy (Additive G) ℕ]
    (A : J → I → G) (B : I → G)
    (relations : ∀ e : I → ℤ, (∀ j, torusCharacter e (A j) = 1) → torusCharacter e B = 1) :
    ∃ ψ : J → G →* G, ∀ i, B i = ∏ j, ψ j (A j i) := by
  classical
  let read : (I → ℤ) →ₗ[ℤ] (J → Additive G) :=
    LinearMap.pi (fun j => torusExponentMap (A j))
  let want : (I → ℤ) →ₗ[ℤ] Additive G := torusExponentMap B
  have kernel : LinearMap.ker read ≤ LinearMap.ker want := by
    intro e h
    have evaluated (j : J) : torusCharacter e (A j) = 1 := by
      have equality := congrFun (LinearMap.mem_ker.mp h) j
      exact equality
    exact LinearMap.mem_ker.mpr (relations e evaluated)
  let quotient := (LinearMap.ker read).liftQ want kernel
  let hom : LinearMap.range read →ₗ[ℤ] Additive G :=
    quotient.comp read.quotKerEquivRange.symm.toLinearMap
  obtain ⟨extend, equal⟩ := (Module.Baer.of_isDivisibleBy (Additive G)).extension_property
    (LinearMap.range read).subtype Subtype.val_injective hom
  have extendRead (e : I → ℤ) : extend (read e) = want e := by
    have eq := congrArg (fun f : LinearMap.range read →ₗ[ℤ] Additive G => f (read.rangeRestrict e)) equal
    change extend (read e) = quotient (read.quotKerEquivRange.symm (read.rangeRestrict e)) at eq
    have recover : read.quotKerEquivRange.symm (read.rangeRestrict e) =
        (LinearMap.ker read).mkQ e :=
      LinearMap.quotKerEquivRange_symm_apply_image read e ⟨e, rfl⟩
    rw [recover] at eq
    exact eq
  let addFactor (j : J) : Additive G →ₗ[ℤ] Additive G :=
    extend.comp (LinearMap.single ℤ (fun _ : J => Additive G) j)
  let factor (j : J) : G →* G := {
    toFun g := (addFactor j (Additive.ofMul g)).toMul
    map_one' := by change (addFactor j 0).toMul = 1; rw [map_zero]; rfl
    map_mul' x y := by
      change (addFactor j (Additive.ofMul x + Additive.ofMul y)).toMul = _
      rw [map_add]
      rfl
  }
  refine ⟨factor, fun i => ?_⟩
  let e : I → ℤ := Pi.single i 1
  have probes (j : J) : (read e) j = Additive.ofMul (A j i) :=
    congrArg Additive.ofMul (torusCharacter_single (A j) i)
  have full : read e = ∑ j, LinearMap.single ℤ (fun _ : J => Additive G) j (Additive.ofMul (A j i)) := by
    funext j
    rw [probes, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ different
      change (Pi.single k (Additive.ofMul (A k i)) : J → Additive G) j = 0
      exact Pi.single_eq_of_ne different.symm _
    · simp
  have readWant : (want e).toMul = B i := torusCharacter_single B i
  rw [← readWant, ← extendRead e, full, map_sum, toMul_sum]
  rfl

/-- Over an algebraically closed field, if `B` satisfies every character relation satisfied by all
    the points `A j`, there are endomorphisms `ψ j` of `Kˣ` with `B i = ∏ j, ψ j (A j i)`. -/
theorem exists_torusCharacterFactors_of_algebraicClosure
    {K : Type*} [Field K] [IsAlgClosed K] (A : J → I → Kˣ) (B : I → Kˣ)
    (relations : ∀ e : I → ℤ, (∀ j, torusCharacter e (A j) = 1) → torusCharacter e B = 1) :
    ∃ ψ : J → Kˣ →* Kˣ, ∀ i, B i = ∏ j, ψ j (A j i) := by
  have _ : IsRootableBy Kˣ ℕ := (isRootableBy_iff_pow_surjective Kˣ ℕ).mpr fun {n} hn x => by
    obtain ⟨a, power⟩ := IsAlgClosed.exists_pow_nat_eq (x : K) (Nat.pos_of_ne_zero hn)
    have live : a ≠ 0 := by
      intro zero
      rw [zero, zero_pow hn] at power
      exact x.ne_zero power.symm
    exact ⟨Units.mk0 a live, Units.val_injective power⟩
  have _ : IsDivisibleBy (Additive Kˣ) ℕ := ⟨fun g {n} hn => by
    obtain ⟨m, hm⟩ := IsRootableBy.exists_root g.toMul hn
    exact ⟨Additive.ofMul m, hm⟩⟩
  exact exists_torusCharacterFactors_of_relations A B relations

end SymPlGH
