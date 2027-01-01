module

public import SymPlGH.Source.Map.MapGeneratedComponents
public import SymPlGH.Source.PairingParity
public import SymPlGH.Source.Permutation.PermutationEulerBound
public import SymPlGH.Source.Permutation.PermutationEulerParity

/-!
# Euler nonnegativity for finite combinatorial maps

This module is the narrow adapter from the neutral finite-permutation Euler
bound to `MapCode`.  It identifies:

* rotation and face orbit counts with executable vertex and face counts;
* half the pairing support with executable edge count;
* the neutral generated-component count with executable component count.

The result is the unconditional combinatorial Euler inequality for every
well-formed map code,

`eulerCharacteristic ≤ 2 * componentCount`,

or equivalently nonnegativity of `componentEulerMeasure`.

No diagram operation, substitution theorem, source-preservation claim, or
colouring result is imported.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- A well-formed map's pairing permutation moves every dart. -/
theorem pairingPermutation_support_eq_univ
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    (code.pairingPermutation
      hwellFormed).supportFinset =
        Finset.univ := by
  ext dart
  simp only [Finset.mem_univ, iff_true]
  rw [Equiv.Perm.mem_supportFinset_iff]
  exact code.pairingPermutation_ne
    hwellFormed dart

/-- Half the support cardinality of the proof-side pairing is the
executable edge count. -/
theorem pairingPermutation_support_half_eq_edgeCount
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    (code.pairingPermutation
        hwellFormed).supportFinset.card / 2 =
      code.edgeCount := by
  rw [
    code.pairingPermutation_support_eq_univ
      hwellFormed,
    Finset.card_univ,
    Fintype.card_fin
  ]
  rfl

/-- The proof-side face permutation is literally rotation after pairing. -/
theorem facePermutation_eq_rotation_mul_pairing
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    code.facePermutation hwellFormed =
      code.rotationPermutation hwellFormed *
        code.pairingPermutation hwellFormed := by
  apply Equiv.ext
  intro dart
  rfl

/-- The neutral Euler component system is the map's proof-side
component system. -/
theorem eulerComponentSystem_eq_componentPermutationSystem
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    eulerComponentSystem
        (code.rotationPermutation hwellFormed)
        (code.pairingPermutation hwellFormed) =
      code.componentPermutationSystem
        hwellFormed :=
  rfl

/-- **Map Euler bound.**  Every well-formed finite rotation system
satisfies `V - E + F ≤ 2C`. -/
theorem eulerCharacteristic_le_two_componentCount
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    code.eulerCharacteristic ≤
      2 * (code.componentCount : ℤ) := by
  have hbound :=
    Permutation.euler_orbit_bound
      (code.rotationPermutation hwellFormed)
      (code.pairingPermutation hwellFormed)
      (code.pairingPermutation_mul_self
        hwellFormed)
  rw [
    code.pairingPermutation_support_half_eq_edgeCount
      hwellFormed,
    code.eulerComponentSystem_eq_componentPermutationSystem
      hwellFormed,
    code.componentPermutationSystem_componentCount
      hwellFormed
  ] at hbound
  rw [eulerCharacteristic,
    code.vertexCount_eq_orbitCount
      hwellFormed,
    code.faceCount_eq_orbitCount
      hwellFormed,
    code.facePermutation_eq_rotation_mul_pairing
      hwellFormed]
  exact hbound

/-- Equivalently, the component-Euler measure of every well-formed map is
nonnegative. -/
theorem componentEulerMeasure_nonnegative
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    0 ≤ code.componentEulerMeasure := by
  have hbound :=
    code.eulerCharacteristic_le_two_componentCount
      hwellFormed
  unfold componentEulerMeasure
  omega

/-- Under the separately displayed well-formedness hypothesis,
componentwise planarity is exactly zero component-Euler measure. -/
theorem isPlanar_iff_componentEulerMeasure_eq_zero
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    code.IsPlanar ↔
      code.componentEulerMeasure = 0 := by
  rw [IsPlanar,
    hasTotalGenus_iff_componentEulerMeasure]
  simp [hwellFormed]

end SymPlGH.Source.MapCode
