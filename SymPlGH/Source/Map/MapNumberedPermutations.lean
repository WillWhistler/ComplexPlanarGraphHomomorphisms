module

public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Source.GeneratedComponentEulerIsomorphism

/-!
# Number a typed plane rotation system

An explicit finite flag equivalence supplies the numeric map.
The two generators and its Euler characteristic are transported
without changing components.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Permutation

variable {A : Type} {count : ℕ} (name : A ≃ Fin count) (rotate pair : Equiv.Perm A)

/-- Transport a rotation and an edge pairing to their assigned
finite flag numbers. -/
@[reducible]
def ofNumberedPermutations : MapCode where
  dartCount := count
  rotation := name.permCongr rotate
  pairing := name.permCongr pair

abbrev MapNumberedPermutations.out := ofNumberedPermutations name rotate pair
open MapNumberedPermutations

/-- The map from numbered permutations has the transported rotation. -/
theorem ofNumberedPermutations_rotation (a : A) :
    (out name rotate pair).rotation (name a) = name (rotate a) := by
  change name (rotate (name.symm (name a))) = _
  rw [name.symm_apply_apply]

/-- The map from numbered permutations has the transported pairing. -/
theorem ofNumberedPermutations_pairing (a : A) :
    (out name rotate pair).pairing (name a) = name (pair a) := by
  change name (pair (name.symm (name a))) = _
  rw [name.symm_apply_apply]

/-- The inverse rotation of a map built from numbered permutations is the numbered inverse
    rotation. -/
theorem ofNumberedPermutations_inverse (well : (out name rotate pair).WellFormed) (a : A) :
    ((out name rotate pair).rotationPermutation well).symm (name a) = name (rotate.symm a) := by
  apply ((out name rotate pair).rotationPermutation well).injective
  rw [Equiv.apply_symm_apply,MapCode.rotationPermutation_apply,ofNumberedPermutations_rotation,rotate.apply_symm_apply]

/-- The map from numbered permutations is well formed when the pairing is a fixed-point-free
    involution. -/
theorem ofNumberedPermutations_wellFormed (involutive : Function.Involutive pair)
    (free : ∀ d, pair d ≠ d) : (out name rotate pair).WellFormed := by
  refine ⟨(name.permCongr rotate).bijective,?_,?_⟩
  · intro flag
    obtain ⟨d,rfl⟩ := name.surjective flag
    rw [ofNumberedPermutations_pairing,ofNumberedPermutations_pairing,involutive]
  · intro flag eq
    obtain ⟨d,rfl⟩ := name.surjective flag
    rw [ofNumberedPermutations_pairing] at eq
    exact free d (name.injective eq)

private def numberedIso (well : (out name rotate pair).WellFormed) :
    (eulerComponentSystem rotate pair).Isomorphism
      ((out name rotate pair).componentPermutationSystem well) where
  pointEquiv := name
  left_commutes d := (ofNumberedPermutations_rotation name rotate pair d).symm
  right_commutes d := (ofNumberedPermutations_pairing name rotate pair d).symm

variable [Fintype A] [DecidableEq A]

/-- Any plane Euler certificate on the typed flags gives the
same total genus at the numbered map, including disconnected
maps and the empty flag carrier. -/
theorem ofNumberedPermutations_isPlanar
    (involutive : Function.Involutive pair) (free : ∀ d, pair d ≠ d)
    (plane : (orbitCount rotate : ℤ) + orbitCount (rotate * pair) -
      (Fintype.card A / 2 : ℕ) = 2 * ((eulerComponentSystem rotate pair).componentCount : ℤ)) :
    (out name rotate pair).IsPlanar := by
  let code := out name rotate pair
  let valid := ofNumberedPermutations_wellFormed name rotate pair involutive free
  let geom := eulerComponentSystem rotate pair
  have potential := (numberedIso name rotate pair valid).eulerPotential_eq
  have zero : geom.eulerPotential + (Fintype.card A / 2 : ℕ) = 0 := by
    change 2 * ((eulerComponentSystem rotate pair).componentCount : ℤ) - (orbitCount rotate : ℤ) -
      orbitCount (rotate * pair) + (Fintype.card A / 2 : ℕ) = 0
    omega
  have card : Fintype.card A = code.dartCount := by
    change Fintype.card A = count
    simpa only [Fintype.card_fin] using Fintype.card_congr name
  have vertices := code.vertexCount_eq_orbitCount valid
  have faces := code.faceCount_eq_orbitCount valid
  have comp := code.componentPermutationSystem_componentCount valid
  have faceEq := code.facePermutation_eq_rotation_mul_pairing valid
  change geom.eulerPotential =
    2 * ((code.componentPermutationSystem valid).componentCount : ℤ) -
      orbitCount (code.rotationPermutation valid) -
      orbitCount (code.rotationPermutation valid * code.pairingPermutation valid) at potential
  rw [← faceEq,← faces,← vertices,comp] at potential
  rw [potential,card] at zero
  apply (code.isPlanar_iff_componentEulerMeasure_eq_zero valid).mpr
  unfold componentEulerMeasure eulerCharacteristic edgeCount
  omega

end SymPlGH.Source.MapCode
