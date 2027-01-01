module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Polynomial identities on conjugate pairs

The change of variables from real and imaginary coordinates to
the two independent complex variables is invertible. A polynomial
identity on conjugate pairs in a product of infinite real sets
therefore holds for independent complex arguments.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial

private abbrev PairPolynomial (ι : Type*) := MvPolynomial (ι ⊕ ι) ℂ

private def splitComplexVariables (ι : Type*) : PairPolynomial ι →+* PairPolynomial ι :=
  eval₂Hom C fun
    | .inl j => X (.inl j) + C Complex.I * X (.inr j)
    | .inr j => X (.inl j) - C Complex.I * X (.inr j)

private def joinComplexVariables (ι : Type*) : PairPolynomial ι →+* PairPolynomial ι :=
  eval₂Hom C fun
    | .inl j => C ((2 : ℂ)⁻¹) * (X (.inl j) + X (.inr j))
    | .inr j => C (((2 : ℂ) * Complex.I)⁻¹) * (X (.inl j) - X (.inr j))

private theorem recover_pair {R : Type*} [CommRing R] (half a b : R) (twoHalves : half + half = 1) :
    half * (a+b) + half * (a-b) = a ∧ half * (a+b) - half * (a-b) = b := by
  constructor
  · calc
      _ = (half+half)*a := by ring
      _ = _ := by rw [twoHalves,one_mul]
  · calc
      _ = (half+half)*b := by ring
      _ = _ := by rw [twoHalves,one_mul]

private theorem splitComplexVariables_injective (ι : Type*) :
    Function.Injective (splitComplexVariables ι) := by
  have imCoefficient : (C Complex.I : PairPolynomial ι) * C (((2 : ℂ) * Complex.I)⁻¹) =
      C ((2 : ℂ)⁻¹) := by
    rw [← map_mul]
    congr 1
    field_simp [Complex.I_ne_zero]
  let s : PairPolynomial ι := C ((2 : ℂ)⁻¹)
  have twoHalves : s + s = 1 := by
    change (C ((2 : ℂ)⁻¹) : PairPolynomial ι) + C ((2 : ℂ)⁻¹) = 1
    rw [← map_add, ← map_one C]
    congr 1
    norm_num
  have leftInverse : (joinComplexVariables ι).comp (splitComplexVariables ι) =
      RingHom.id (PairPolynomial ι) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [splitComplexVariables,joinComplexVariables]
    · rintro (i | i)
      · simp only [RingHom.comp_apply, RingHom.id_apply, splitComplexVariables, joinComplexVariables,
          eval₂Hom_X', map_add, map_mul, eval₂Hom_C]
        rw [← mul_assoc (C Complex.I), imCoefficient]
        exact (recover_pair s (X (.inl i)) (X (.inr i)) twoHalves).1
      · simp only [RingHom.comp_apply, RingHom.id_apply, splitComplexVariables,joinComplexVariables,
          eval₂Hom_X', map_sub, map_mul, eval₂Hom_C]
        rw [← mul_assoc (C Complex.I), imCoefficient]
        exact (recover_pair s (X (.inl i)) (X (.inr i)) twoHalves).2
  apply Function.LeftInverse.injective (g := joinComplexVariables ι)
  intro P
  exact congrArg (fun f : PairPolynomial ι →+* PairPolynomial ι => f P) leftInverse

/-- Enough real and imaginary values in each coordinate determine
a polynomial identity in the independent pairs of variables. -/
theorem mvPolynomial_eq_of_eval_conjugate_box {ι : Type*}
    (P Q : MvPolynomial (ι ⊕ ι) ℂ) (real imag : ι → Set ℝ)
    (realInfinite : ∀ j, (real j).Infinite) (imagInfinite : ∀ j, (imag j).Infinite)
    (reads : ∀ u v : ι → ℝ, (∀ j, u j ∈ real j) → (∀ j, v j ∈ imag j) →
      let z (j : ι) := (u j : ℂ) + Complex.I * (v j : ℂ)
      eval (Sum.elim z (star ∘ z)) P = eval (Sum.elim z (star ∘ z)) Q) :
    P = Q := by
  apply splitComplexVariables_injective ι
  let box : ι ⊕ ι → Set ℂ := fun j => Complex.ofReal '' Sum.elim real imag j
  have infinite (j : ι ⊕ ι) : (box j).Infinite := by
    cases j with
    | inl i => exact (realInfinite i).image Complex.ofReal_injective.injOn
    | inr i => exact (imagInfinite i).image Complex.ofReal_injective.injOn
  apply MvPolynomial.funext_set box infinite
  intro x hx
  have inside (j : ι ⊕ ι) : ∃ r : ℝ, r ∈ Sum.elim real imag j ∧ (r : ℂ) = x j :=
    hx j (Set.mem_univ _)
  choose y ymem xy using inside
  let z (j : ι) := (y (.inl j) : ℂ) + Complex.I * (y (.inr j) : ℂ)
  have compare : (eval x).comp (splitComplexVariables ι) = eval (Sum.elim z (star ∘ z)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [splitComplexVariables]
    · rintro (j | j)
      · simp only [RingHom.comp_apply, splitComplexVariables, eval₂Hom_X', map_add, map_mul,
          eval_X, eval_C, Sum.elim_inl,z,xy]
      · simp only [RingHom.comp_apply, splitComplexVariables, eval₂Hom_X', map_sub, map_mul,
          eval_X, eval_C, Sum.elim_inr,Function.comp_apply,z]
        rw [← xy (.inl j), ← xy (.inr j)]
        simp [sub_eq_add_neg]
  exact (congrArg (fun R : PairPolynomial ι →+* ℂ => R P) compare).trans
    ((reads (fun j => y (.inl j)) (fun j => y (.inr j))
      (fun j => ymem (.inl j)) (fun j => ymem (.inr j))).trans
      (congrArg (fun R : PairPolynomial ι →+* ℂ => R Q) compare).symm)

end SymPlGH
