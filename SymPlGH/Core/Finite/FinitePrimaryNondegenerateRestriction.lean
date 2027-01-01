module

public import SymPlGH.Core.Finite.FiniteFixedExponentPrimaryProduct
public import SymPlGH.Core.Finite.FinitePrimaryCoprimeOrthogonality

/-!
# Nondegeneracy on fixed-exponent primary components

The product of canonical primary components is the whole group, and
distinct components are pairwise orthogonal. Therefore a globally
nondegenerate bicharacter remains nondegenerate on each component.
This starts the cyclic/two-generator elimination on every primary
factor after the radical quotient.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

/-- Nondegeneracy of a bicharacter passes from a fixed-exponent group
to each of its canonical prime-primary components. -/
theorem fixedExponent_primary_component_nondegenerate
    {A K : Type*} [AddCommGroup A] [Monoid K]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (pairing : A → A → K)
    (hzeroLeft : ∀ v, pairing 0 v = 1)
    (hzeroRight : ∀ u, pairing u 0 = 1)
    (haddRight : ∀ x y z,
      pairing x (y + z) = pairing x y * pairing x z)
    (hleft : ∀ k u v,
      pairing (k • u) v = pairing u v ^ k)
    (hright : ∀ k u v,
      pairing u (k • v) = pairing u v ^ k)
    (hdetect : ∀ v : A,
      (∀ w : A, pairing v w = 1) → v = 0)
    (p : e.primeFactors) :
    ∀ v : AddCommGroup.primaryComponent A p.val,
      (∀ w : AddCommGroup.primaryComponent A p.val,
        pairing v.val w.val = 1) → v = 0 := by
  classical
  intro v hv
  apply Subtype.ext
  apply hdetect v.val
  intro w
  let equiv := fixedExponentPrimaryPiAddEquiv e he hkill
  let components := equiv.symm w
  have hterm (q : e.primeFactors) :
      pairing v.val (components q).val = 1 := by
    by_cases hpq : p.val = q.val
    · have heq : p = q := Subtype.ext hpq
      subst q
      exact hv (components p)
    · exact pairing_one_on_distinct_primary_components
        pairing hzeroLeft hzeroRight hleft hright
        p.val q.val
        (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property)
        hpq v (components q)
  have hsum (s : Finset e.primeFactors) :
      pairing v.val (∑ q ∈ s, (components q).val) = 1 := by
    induction s using Finset.induction_on with
    | empty => simpa using hzeroRight v.val
    | @insert q s hnot ih =>
        rw [Finset.sum_insert hnot, haddRight,
          hterm q, ih, one_mul]
  have hw : equiv components = w :=
    equiv.apply_symm_apply w
  have hdecomp :=
    fixedExponent_primary_piAddEquiv_apply
      e he hkill components
  rw [hw] at hdecomp
  rw [hdecomp]
  exact hsum Finset.univ

end SymPlGH.Core
