module

public import Mathlib
public import SymPlGH.Core.Finite.FiniteTorusRelationTests

/-!
# Monomial parametrisation of a torus cut out by a saturated lattice

Let `L` be a sublattice of `ℤ^I` that is saturated: it contains every vector
of which it contains a nonzero multiple. The quotient `ℤ^I / L` is then free
of some finite rank `n`. Choosing a basis gives integer vectors `ε_i ∈ ℤ^n`,
the images of the unit vectors, and the monomial map
`z ↦ (∏_k z_k ^ ε_{i,k})_i` is, in every commutative group `G`, an injective
homomorphism from `G^n` onto the points `Π ∈ G^I` with `Π^γ = 1` for every
`γ ∈ L`. The exponents do not depend on `G`.

* `monomialMap`, `latticeTorus`: the map and the torus.
* `exists_monomialParametrisation`: the parametrisation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH
open scoped BigOperators

universe u

variable {I : Type*} [Fintype I]

/-- A sublattice of `ℤ^I` is saturated if it contains every vector a nonzero
multiple of which it contains. -/
def IsSaturatedLattice (L : Submodule ℤ (I → ℤ)) : Prop :=
  ∀ (k : ℤ) (γ : I → ℤ), k ≠ 0 → k • γ ∈ L → γ ∈ L

/-- The points of `G^I` at which every monomial relation of `L` holds. -/
def latticeTorus (L : Submodule ℤ (I → ℤ)) (G : Type*) [CommGroup G] : Subgroup (I → G) where
  carrier := {P | ∀ γ ∈ L, torusCharacter γ P = 1}
  one_mem' := fun γ _ => map_one (torusCharacter γ)
  mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ, mul_one]
  inv_mem' := fun {a} ha γ hγ => by rw [map_inv, ha γ hγ, inv_one]

/-- The monomial map with exponent vectors `ε i`. -/
def monomialMap {n : ℕ} (ε : I → Fin n → ℤ) (G : Type*) [CommGroup G] :
    (Fin n → G) →* (I → G) where
  toFun z i := ∏ k, z k ^ ε i k
  map_one' := by funext i; simp
  map_mul' z w := by funext i; simp [mul_zpow, Finset.prod_mul_distrib]

omit [Fintype I] in
theorem monomialMap_apply {n : ℕ} (ε : I → Fin n → ℤ) {G : Type*} [CommGroup G]
    (z : Fin n → G) (i : I) : monomialMap ε G z i = ∏ k, z k ^ ε i k := rfl

omit [Fintype I] in
private theorem prod_zpow_eq_zpow_sum {J G : Type*} [CommGroup G] (s : Finset J) (a : G) (f : J → ℤ) :
    (∏ j ∈ s, a ^ f j) = a ^ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s missing ih => rw [Finset.prod_insert missing, Finset.sum_insert missing, zpow_add, ih]

/-- The value of a character on a monomial point. -/
theorem torusCharacter_monomialMap {n : ℕ} (ε : I → Fin n → ℤ) {G : Type*} [CommGroup G]
    (γ : I → ℤ) (z : Fin n → G) :
    torusCharacter γ (monomialMap ε G z) =
      torusCharacter (fun k => ∑ i, γ i * ε i k) z := by
  change (∏ i, (∏ k, z k ^ ε i k) ^ γ i) = ∏ k, z k ^ (∑ i, γ i * ε i k)
  simp only [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [prod_zpow_eq_zpow_sum]
  exact congrArg (z k ^ ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

private theorem torusCharacter_ofMul {J G : Type*} [Fintype J] [CommGroup G]
    (c : J → ℤ) (z : J → G) :
    Additive.ofMul (torusCharacter c z) = ∑ k, c k • Additive.ofMul (z k) := by
  change Additive.ofMul (∏ k, z k ^ c k) = _
  rw [ofMul_prod]
  exact Finset.sum_congr rfl fun k _ => ofMul_zpow _ _

/-- A saturated sublattice of `ℤ^I` cuts out a torus with a monomial
parametrisation: there are `n` and exponent vectors `ε` such that, in every
commutative group, the monomial map is injective with image the torus. -/
theorem exists_monomialParametrisation (L : Submodule ℤ (I → ℤ)) (hL : IsSaturatedLattice L) :
    ∃ (n : ℕ) (ε : I → Fin n → ℤ), ∀ (G : Type u) [CommGroup G],
      Function.Injective (monomialMap ε G) ∧ (monomialMap ε G).range = latticeTorus L G := by
  classical
  have torsionFree : Module.IsTorsionFree ℤ ((I → ℤ) ⧸ L) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r m h => ?_
    induction m using Submodule.Quotient.induction_on with
    | H γ =>
      by_cases hr : r = 0
      · exact Or.inl hr
      · refine Or.inr ((Submodule.Quotient.mk_eq_zero L).mpr (hL r γ hr ?_))
        rw [← Submodule.Quotient.mk_smul] at h
        exact (Submodule.Quotient.mk_eq_zero L).mp h
  have free : Module.Free ℤ ((I → ℤ) ⧸ L) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ ((I → ℤ) ⧸ L)
  let n := Module.finrank ℤ ((I → ℤ) ⧸ L)
  let coord : (I → ℤ) →ₗ[ℤ] (Fin n → ℤ) := b.equivFun.toLinearMap.comp L.mkQ
  let ε : I → Fin n → ℤ := fun i => coord (Pi.single i 1)
  have coordSum (γ : I → ℤ) : (fun k => ∑ i, γ i * ε i k) = coord γ := by
    have expand : γ = ∑ i, γ i • Pi.single i (1 : ℤ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [expand]
    funext k
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ε]
  have kernel (γ : I → ℤ) : coord γ = 0 ↔ γ ∈ L := by
    change b.equivFun (L.mkQ γ) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have onto : Function.Surjective coord :=
    b.equivFun.surjective.comp (Submodule.mkQ_surjective L)
  refine ⟨n, ε, fun G _ => ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro z hz
    funext k
    obtain ⟨γ, hγ⟩ := onto (Pi.single k 1)
    have read := torusCharacter_monomialMap ε γ z
    rw [hz, map_one, coordSum, hγ, torusCharacter_single] at read
    exact read.symm
  · ext P
    constructor
    · rintro ⟨z, rfl⟩ γ hγ
      rw [torusCharacter_monomialMap, coordSum, (kernel γ).mpr hγ]
      change (∏ k, z k ^ (0 : ℤ)) = 1
      simp
    · intro hP
      choose pre hpre using fun k : Fin n => onto (Pi.single k 1)
      let z : Fin n → G := fun k => torusCharacter (pre k) P
      have along (γ : I → ℤ) : torusCharacter (coord γ) z = torusCharacter γ P := by
        let δ : I → ℤ := ∑ k, coord γ k • pre k
        have diff : δ - γ ∈ L := by
          apply (kernel _).mp
          rw [map_sub, map_sum]
          simp only [map_smul, hpre]
          funext j
          simp [Finset.sum_apply, Pi.single_apply]
        have same : torusCharacter δ P = torusCharacter γ P := by
          have h := hP _ diff
          rw [torusCharacter_sub, div_eq_one] at h
          exact h
        rw [← same]
        apply Additive.ofMul.injective
        rw [torusCharacter_ofMul]
        change _ = torusExponentMap P δ
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_zsmul]
        rfl
      refine ⟨z, funext fun i => ?_⟩
      have h := torusCharacter_monomialMap ε (Pi.single i 1) z
      rw [coordSum, along, torusCharacter_single, torusCharacter_single] at h
      exact h

end SymPlGH.Paper
