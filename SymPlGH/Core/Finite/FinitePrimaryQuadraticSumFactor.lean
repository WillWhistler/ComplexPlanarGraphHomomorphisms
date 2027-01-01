module

public import SymPlGH.Core.Finite.FiniteFixedExponentPrimaryProduct
public import SymPlGH.Core.Finite.FinitePrimaryCoprimeOrthogonality
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact factorization over all primary components

The fixed-exponent product presentation and pairwise primary
orthogonality give the full primary factorization of a normalized
quadratic sum. This is an equality in the coefficient ring, retaining
the complete phase.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- A normalized quadratic phase on a group of fixed exponent has an
exact sum equal to the product of its prime-primary sums. -/
theorem fixedExponent_quadratic_sum_primary_factor
    {A K : Type*} [AddCommGroup A] [Fintype A]
    [CommSemiring K]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    [∀ p : e.primeFactors,
      Fintype (AddCommGroup.primaryComponent A p.val)]
    (phase : A → K) (pairing : A → A → K)
    (hphaseZero : phase 0 = 1)
    (hquadratic : ∀ x y,
      phase (x + y) = phase x * phase y * pairing x y)
    (hzeroLeft : ∀ v, pairing 0 v = 1)
    (hzeroRight : ∀ u, pairing u 0 = 1)
    (haddRight : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (hleft : ∀ k u v,
      pairing (k • u) v = pairing u v ^ k)
    (hright : ∀ k u v,
      pairing u (k • v) = pairing u v ^ k) :
    (∑ x : A, phase x) =
      ∏ p : e.primeFactors,
        ∑ x : AddCommGroup.primaryComponent A p.val,
          phase x.val := by
  classical
  let index := e.primeFactors
  let P : index → Type _ := fun p =>
    ↥(AddCommGroup.primaryComponent A p.val)
  let equiv := fixedExponentPrimaryPiAddEquiv e he hkill
  have hpoint (components : (p : index) → P p) :
      phase (equiv components) =
        ∏ p : index, phase (components p).val := by
    let f : index → A := fun p => (components p).val
    have hcross (i j : index) (hij : i ≠ j) :
        pairing (f i) (f j) = 1 := by
      have hval : i.val ≠ j.val := by
        intro h
        exact hij (Subtype.ext h)
      exact pairing_one_on_distinct_primary_components
        pairing hzeroLeft hzeroRight hleft hright
        i.val j.val
        (Nat.prime_of_mem_primeFactors i.property)
        (Nat.prime_of_mem_primeFactors j.property)
        hval (components i) (components j)
    have hpairSum (j : index) (s : Finset index)
        (hj : j ∉ s) :
        pairing (f j) (∑ i ∈ s, f i) = 1 := by
      induction s using Finset.induction_on with
      | empty => simpa using hzeroRight (f j)
      | @insert i s hi ih =>
          have hji : j ≠ i := by
            intro h
            subst j
            exact hj (Finset.mem_insert_self i s)
          have hjs : j ∉ s := by
            intro h
            exact hj (Finset.mem_insert_of_mem h)
          rw [Finset.sum_insert hi, haddRight,
            hcross j i hji, ih hjs, one_mul]
    have hphaseSum (s : Finset index) :
        phase (∑ i ∈ s, f i) =
          ∏ i ∈ s, phase (f i) := by
      induction s using Finset.induction_on with
      | empty => simpa using hphaseZero
      | @insert i s hi ih =>
          rw [Finset.sum_insert hi,
            Finset.prod_insert hi, hquadratic,
            hpairSum i s hi, ih, mul_one]
    rw [fixedExponent_primary_piAddEquiv_apply]
    exact hphaseSum Finset.univ
  calc
    (∑ x : A, phase x) =
        ∑ components : (p : index) → P p,
          phase (equiv components) := by
            exact Fintype.sum_equiv equiv.symm _ _
              (fun x => by simp)
    _ = ∑ components : (p : index) → P p,
          ∏ p : index, phase (components p).val := by
            simp_rw [hpoint]
    _ = ∏ p : e.primeFactors,
          ∑ x : AddCommGroup.primaryComponent A p.val,
            phase x.val := by
      simpa [index, P] using
        (Finset.prod_univ_sum
          (t := fun p : index =>
            (Finset.univ : Finset (P p)))
          (f := fun p (x : P p) => phase x.val)).symm

end SymPlGH.Core
