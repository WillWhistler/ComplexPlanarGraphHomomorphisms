module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Products of permuting finite p-groups

If two subgroup products agree in both orders, their product is
their join. The left cosets in that join are already represented
by the first subgroup, so the product still has p-power order.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Pointwise

variable {G : Type*} [Group G]

private def subgroupProduct (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) : Subgroup G where
  carrier := (H : Set G) * (K : Set G)
  one_mem' := Set.mem_mul.mpr ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_mul.mp hy
    have middle : b * c ∈ (H : Set G) * (K : Set G) := by
      rw [permute]
      exact Set.mem_mul.mpr ⟨b, hb, c, hc, rfl⟩
    obtain ⟨u, hu, v, hv, swap⟩ := Set.mem_mul.mp middle
    refine Set.mem_mul.mpr ⟨a * u, H.mul_mem ha hu, v * d, K.mul_mem hv hd, ?_⟩
    rw [mul_assoc a, ← mul_assoc u v, swap]
    simp only [mul_assoc]
  inv_mem' := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    rw [permute, mul_inv_rev]
    exact Set.mem_mul.mpr ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, rfl⟩

/-- For permuting subgroups, the join is the product set. -/
theorem subgroup_sup_carrier_of_permute (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  let product := subgroupProduct H K permute
  have includeH : H ≤ product := fun _ hx => Set.mem_mul.mpr ⟨_, hx, 1, K.one_mem, mul_one _⟩
  have includeK : K ≤ product := fun _ hx => Set.mem_mul.mpr ⟨1, H.one_mem, _, hx, one_mul _⟩
  have reverse : product ≤ H ⊔ K := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hz
    exact (H ⊔ K).mul_mem ((show H ≤ H ⊔ K from le_sup_left) ha)
      ((show K ≤ H ⊔ K from le_sup_right) hb)
  exact congrArg (fun Q : Subgroup G => (Q : Set G)) (le_antisymm (sup_le includeH includeK) reverse)

private theorem card_coset_sup_dvd (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    Nat.card ((H ⊔ K : Subgroup G) ⧸ K.subgroupOf (H ⊔ K)) ∣ Nat.card H := by
  let J := H ⊔ K
  let incl : H → J := fun x => ⟨x, (show H ≤ J from le_sup_left) x.property⟩
  let f : (H ⧸ K.subgroupOf H) → (J ⧸ K.subgroupOf J) :=
    Quotient.map incl (fun a b h => by
      have same := (QuotientGroup.leftRel_apply (s := K.subgroupOf H)).mp h
      apply QuotientGroup.leftRel_apply.mpr
      change (a : G)⁻¹ * (b : G) ∈ K
      exact same)
  have inj : Function.Injective f := by
    intro x y equal
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    change (QuotientGroup.mk (incl a) : J ⧸ K.subgroupOf J) = QuotientGroup.mk (incl b) at equal
    have same := (QuotientGroup.eq (s := K.subgroupOf J)).mp equal
    exact QuotientGroup.eq.mpr same
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    have live : (v : G) ∈ (H : Set G) * (K : Set G) := by
      rw [← subgroup_sup_carrier_of_permute H K permute]
      exact v.property
    obtain ⟨a, ha, b, hb, endpoints⟩ := Set.mem_mul.mp live
    refine ⟨QuotientGroup.mk (⟨a, ha⟩ : H), QuotientGroup.eq.mpr ?_⟩
    change a⁻¹ * (v : G) ∈ K
    rw [← endpoints, inv_mul_cancel_left]
    exact hb
  have eq := Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)
  rw [← eq]
  exact Subgroup.card_quotient_dvd_card _

/-- The join of permuting finite p-subgroups is a p-group. -/
theorem isPGroup_sup_of_permute [Finite G] (p : ℕ) (H K : Subgroup G)
    (permute : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))
    (hH : IsPGroup p H) (hK : IsPGroup p K) : IsPGroup p (H ⊔ K : Subgroup G) := by
  obtain ⟨a, da⟩ := hH.exists_card_dvd_pow
  obtain ⟨b, db⟩ := hK.exists_card_dvd_pow
  apply IsPGroup.of_card_dvd_pow (n := a + b)
  have cardK : Nat.card (K.subgroupOf (H ⊔ K)) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show K ≤ H ⊔ K from le_sup_right)).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (K.subgroupOf (H ⊔ K)), cardK, pow_add]
  exact Nat.mul_dvd_mul ((card_coset_sup_dvd H K permute).trans da) db

/-- Three pairwise permuting finite p-subgroups generate a p-group. -/
theorem isPGroup_sup_three_of_permute [Finite G] (p : ℕ) (H K L : Subgroup G)
    (HK : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))
    (HL : (H : Set G) * (L : Set G) = (L : Set G) * (H : Set G))
    (KL : (K : Set G) * (L : Set G) = (L : Set G) * (K : Set G))
    (hH : IsPGroup p H) (hK : IsPGroup p K) (hL : IsPGroup p L) :
    IsPGroup p ((H ⊔ K) ⊔ L : Subgroup G) := by
  refine isPGroup_sup_of_permute p _ _ ?_ (isPGroup_sup_of_permute p _ _ HK hH hK) hL
  rw [subgroup_sup_carrier_of_permute H K HK, mul_assoc, KL, ← mul_assoc, HL, mul_assoc]

end SymPlGH.TwoSorted
