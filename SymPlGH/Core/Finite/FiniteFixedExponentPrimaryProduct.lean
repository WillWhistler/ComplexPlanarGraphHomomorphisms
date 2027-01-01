module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.OrderOfElement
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
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Finsupp.Span
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Int.LeastGreatest
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Primary product of a group with fixed exponent

For a finite abelian group killed by one fixed positive integer `e`,
the canonical prime-power torsion subgroups form an internal direct
sum. The index set and every component exponent depend only on `e`,
so their bounds do not grow with the graph instance.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical DirectSum

/-- Any number of coordinates over a fixed exponent-`e` group have
the same exponent bound. -/
theorem fixedExponent_pi_killed
    {G I : Type*} [AddCommGroup G]
    (e : ℕ) (hkill : ∀ x : G, e • x = 0) :
    ∀ x : I → G, e • x = 0 := by
  intro x
  funext i
  exact hkill (x i)

/-- The fixed exponent bound passes to every subgroup, including a
Smith solution kernel and its orthogonal remainders. -/
theorem fixedExponent_subgroup_killed
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (hkill : ∀ x : A, e • x = 0)
    (H : AddSubgroup A) :
    ∀ x : H, e • x = 0 := by
  intro x
  apply Subtype.ext
  exact hkill x.val

/-- The primary torsion subgroups at the prime factors of a fixed
annihilating exponent form an internal direct sum. -/
theorem fixedExponent_primary_internal
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0) :
    DirectSum.IsInternal
      (fun p : e.primeFactors =>
        Submodule.torsionBy ℤ A
          ((p.val ^ e.factorization p.val : ℕ) : ℤ)) := by
  classical
  let q : ℕ → ℤ :=
    fun p => ((p ^ e.factorization p : ℕ) : ℤ)
  have hpair :
      (e.primeFactors : Set ℕ).Pairwise
        (Function.onFun IsCoprime q) := by
    intro p hp r hr hpr
    have hprimeP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hprimeR : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hcoprime :
        (p ^ e.factorization p).Coprime
          (r ^ e.factorization r) :=
      ((Nat.coprime_primes hprimeP hprimeR).2 hpr).pow _ _
    exact hcoprime.cast
  have hprod :
      (∏ p ∈ e.primeFactors, q p) = (e : ℤ) := by
    dsimp [q]
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization
      (Nat.ne_of_gt he)).symm
  have htor :
      Module.IsTorsionBy ℤ A
        (∏ p ∈ e.primeFactors, q p) := by
    rw [hprod]
    intro x
    simpa only [natCast_zsmul] using hkill x
  simpa only [q] using
    (Submodule.torsionBy_isInternal
      (R := ℤ) (M := A)
      (S := e.primeFactors) (q := q) hpair htor)

/-- The canonical sum map from all fixed-exponent primary torsion
components to the ambient additive group is an equivalence. -/
noncomputable def fixedExponentPrimaryAddEquiv
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0) :
    (⨁ p : e.primeFactors,
      Submodule.torsionBy ℤ A
        ((p.val ^ e.factorization p.val : ℕ) : ℤ)) ≃+ A := by
  classical
  exact (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap
      (fun p : e.primeFactors =>
        Submodule.torsionBy ℤ A
          ((p.val ^ e.factorization p.val : ℕ) : ℤ)))
    (fixedExponent_primary_internal e he hkill)).toAddEquiv

/-- For an abelian group killed by `e > 0`, the primary decomposition sends an element of the `p ^
    v_p(e)`-torsion, placed in its summand, to itself. -/
@[simp] theorem fixedExponent_primary_addEquiv_of
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (x : Submodule.torsionBy ℤ A
      ((p.val ^ e.factorization p.val : ℕ) : ℤ)) :
    fixedExponentPrimaryAddEquiv e he hkill
      (DirectSum.of
        (fun p : e.primeFactors =>
          Submodule.torsionBy ℤ A
            ((p.val ^ e.factorization p.val : ℕ) : ℤ))
        p x) = x.val := by
  classical
  exact DirectSum.coeLinearMap_of
    (fun p : e.primeFactors =>
      Submodule.torsionBy ℤ A
        ((p.val ^ e.factorization p.val : ℕ) : ℤ)) p x

/-- Every primary modulus is a divisor of the original fixed
exponent, hence at most that exponent. -/
theorem fixedExponent_primary_modulus_dvd
    (e : ℕ) (he : 0 < e) (p : e.primeFactors) :
    p.val ^ e.factorization p.val ∣ e := by
  have hp : p.val.Prime :=
    Nat.prime_of_mem_primeFactors p.property
  exact (hp.pow_dvd_iff_le_factorization
    (Nat.ne_of_gt he)).2 le_rfl

/-- Each component is killed by its own fixed prime-power modulus. -/
theorem fixedExponent_primary_component_killed
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (p : e.primeFactors)
    (x : Submodule.torsionBy ℤ A
      ((p.val ^ e.factorization p.val : ℕ) : ℤ)) :
    (p.val ^ e.factorization p.val) • x.val = 0 := by
  simpa only [natCast_zsmul] using
    (Submodule.smul_coe_torsionBy
      ((p.val ^ e.factorization p.val : ℕ) : ℤ) x)

/-- Within a group killed by `e`, the fixed-power torsion subgroup
is exactly Mathlib's canonical `p`-primary component. -/
theorem fixedExponent_primary_torsion_eq_component
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors) :
    (Submodule.torsionBy ℤ A
      ((p.val ^ e.factorization p.val : ℕ) : ℤ)).toAddSubgroup =
      AddCommGroup.primaryComponent A p.val := by
  ext x
  constructor
  · intro hx
    apply AddCommGroup.mem_primaryComponent.mpr
    have hmod :
        ((p.val ^ e.factorization p.val : ℕ) : ℤ) • x = 0 := by
      change x ∈ Submodule.torsionBy ℤ A _ at hx
      exact (Submodule.mem_torsionBy_iff
        ((p.val ^ e.factorization p.val : ℕ) : ℤ) x).mp hx
    exact ⟨e.factorization p.val,
      by simpa only [natCast_zsmul] using hmod⟩
  · intro hx
    have hp : p.val.Prime :=
      Nat.prime_of_mem_primeFactors p.property
    letI : Fact p.val.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ :=
      AddCommGroup.mem_primaryComponent_iff_addOrderOf.mp hx
    have horderDvd : addOrderOf x ∣ e :=
      addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
    have hkDvd : p.val ^ k ∣ e := by
      simpa only [← hk] using horderDvd
    have hle : k ≤ e.factorization p.val :=
      (hp.pow_dvd_iff_le_factorization
        (Nat.ne_of_gt he)).mp hkDvd
    have hkillComponent :
        (p.val ^ e.factorization p.val) • x = 0 := by
      apply (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      rw [hk]
      exact pow_dvd_pow p.val hle
    change x ∈ Submodule.torsionBy ℤ A _
    apply (Submodule.mem_torsionBy_iff
      ((p.val ^ e.factorization p.val : ℕ) : ℤ) x).mpr
    simpa only [natCast_zsmul] using hkillComponent

set_option backward.proofsInPublic true in
/-- Identify each fixed-power torsion summand with the canonical
primary component. -/
def fixedExponentPrimaryComponentEquiv
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors) :
    (Submodule.torsionBy ℤ A
      ((p.val ^ e.factorization p.val : ℕ) : ℤ)) ≃+
        AddCommGroup.primaryComponent A p.val := by
  let H : Submodule ℤ A :=
    Submodule.torsionBy ℤ A
      ((p.val ^ e.factorization p.val : ℕ) : ℤ)
  let P : AddSubgroup A :=
    AddCommGroup.primaryComponent A p.val
  have hEq : H.toAddSubgroup = P :=
    fixedExponent_primary_torsion_eq_component e he hkill p
  refine {
    toFun := fun x => ⟨x.val, ?_⟩
    invFun := fun x => ⟨x.val, ?_⟩
    left_inv := by intro x; apply Subtype.ext; rfl
    right_inv := by intro x; apply Subtype.ext; rfl
    map_add' := by intro x y; apply Subtype.ext; rfl
  }
  · have hx : x.val ∈ H.toAddSubgroup := x.property
    rw [hEq] at hx
    exact hx
  · have hx : x.val ∈ P := x.property
    rw [← hEq] at hx
    exact hx

/-- A canonical additive product presentation of all primary
components of a group with fixed exponent `e`. -/
noncomputable def fixedExponentPrimaryAddEquivCanonical
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0) :
    (⨁ p : e.primeFactors,
      AddCommGroup.primaryComponent A p.val) ≃+ A := by
  classical
  exact (DirectSum.congrAddEquiv fun p =>
    (fixedExponentPrimaryComponentEquiv
      e he hkill p).symm).trans
    (fixedExponentPrimaryAddEquiv e he hkill)

/-- For an abelian group killed by `e > 0`, the canonical primary decomposition sends an element of
    the `p`-primary component, placed in its summand, to itself. -/
@[simp] theorem fixedExponent_primary_addEquiv_canonical_of
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (x : AddCommGroup.primaryComponent A p.val) :
    fixedExponentPrimaryAddEquivCanonical e he hkill
      (DirectSum.of
        (fun p : e.primeFactors =>
          AddCommGroup.primaryComponent A p.val)
        p x) = x.val := by
  classical
  change fixedExponentPrimaryAddEquiv e he hkill
    (DirectSum.map
      (fun p =>
        ((fixedExponentPrimaryComponentEquiv
          e he hkill p).symm).toAddMonoidHom)
      (DirectSum.of
        (fun p : e.primeFactors =>
          AddCommGroup.primaryComponent A p.val)
        p x)) = x.val
  rw [DirectSum.map_of, fixedExponent_primary_addEquiv_of]
  rfl

/-- Because `e` has finitely many prime factors, the canonical direct
sum is also the full product of its primary components. -/
noncomputable def fixedExponentPrimaryPiAddEquiv
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0) :
    ((p : e.primeFactors) →
      AddCommGroup.primaryComponent A p.val) ≃+ A := by
  classical
  exact (DirectSum.linearEquivFunOnFintype ℤ
    e.primeFactors
    (fun p : e.primeFactors =>
      AddCommGroup.primaryComponent A p.val)).symm.toAddEquiv.trans
    (fixedExponentPrimaryAddEquivCanonical e he hkill)

/-- For an abelian group killed by `e > 0`, the product primary decomposition sends an element of
    the `p`-primary component, placed at `p`, to itself. -/
@[simp] theorem fixedExponent_primary_piAddEquiv_single
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (p : e.primeFactors)
    (x : AddCommGroup.primaryComponent A p.val) :
    fixedExponentPrimaryPiAddEquiv e he hkill
      (Pi.single p x) = x.val := by
  classical
  change fixedExponentPrimaryAddEquivCanonical e he hkill
    ((DirectSum.linearEquivFunOnFintype ℤ
      e.primeFactors
      (fun p : e.primeFactors =>
        AddCommGroup.primaryComponent A p.val)).symm
        (Pi.single p x)) = x.val
  rw [DirectSum.linearEquivFunOnFintype_symm_single]
  change fixedExponentPrimaryAddEquivCanonical e he hkill
    (DirectSum.of
      (fun p : e.primeFactors =>
        AddCommGroup.primaryComponent A p.val)
      p x) = x.val
  exact fixedExponent_primary_addEquiv_canonical_of
    e he hkill p x

/-- The canonical primary-product equivalence sums the component
elements in the ambient group. -/
theorem fixedExponent_primary_piAddEquiv_apply
    {A : Type*} [AddCommGroup A]
    (e : ℕ) (he : 0 < e)
    (hkill : ∀ x : A, e • x = 0)
    (components : (p : e.primeFactors) →
      AddCommGroup.primaryComponent A p.val) :
    fixedExponentPrimaryPiAddEquiv e he hkill components =
      ∑ p : e.primeFactors, (components p).val := by
  classical
  have hdecompose : components =
      ∑ p : e.primeFactors,
        Pi.single p (components p) := by
    funext p
    simp
  rw [hdecompose, map_sum]
  simp

end SymPlGH.Core
