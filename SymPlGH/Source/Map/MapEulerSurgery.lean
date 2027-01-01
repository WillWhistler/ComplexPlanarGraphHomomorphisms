module

public import SymPlGH.Source.GeneratedComponentEulerSurgery
public import SymPlGH.Source.Map.MapGeneratedComponents
public import SymPlGH.Source.Map.MapPermutations

/-!
# Map adapter for safe rotation surgery

The neutral `PermutationSystem.eulerPotential` omits only the edge term of a
map's component-Euler measure.  This module proves the exact adapter

```text
componentEulerMeasure = eulerPotential + edgeCount
```

and packages a finite safe rotation trace as a new well-formed `MapCode`
with the same dart carrier and edge pairing.  Since the edge count is
unchanged, every certified safe trace weakly decreases the
component-Euler measure.

This is a map-level transport layer only.  It contains no shape, boundary,
gluing, substitution, genus, planarity, or colouring theorem.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- A map's component-Euler measure is its neutral rotation/face potential
plus the fixed edge contribution. -/
theorem componentEulerMeasure_eq_eulerPotential_add_edgeCount
    (code : MapCode)
    (hwellFormed : code.WellFormed) :
    code.componentEulerMeasure =
      (code.componentPermutationSystem
          hwellFormed).eulerPotential +
        code.edgeCount := by
  unfold componentEulerMeasure
    eulerCharacteristic
    PermutationSystem.eulerPotential
  rw [
    code.componentPermutationSystem_componentCount
      hwellFormed,
    code.vertexCount_eq_orbitCount
      hwellFormed,
    code.faceCount_eq_orbitCount
      hwellFormed
  ]
  change
    2 * (code.componentCount : ℤ) -
        ((Permutation.orbitCount
          (code.rotationPermutation
            hwellFormed) : ℤ) +
          (Permutation.orbitCount
            (code.facePermutation
              hwellFormed) : ℤ) -
          (code.edgeCount : ℤ)) =
      2 * (code.componentCount : ℤ) -
        (Permutation.orbitCount
          (code.rotationPermutation
            hwellFormed) : ℤ) -
        (Permutation.orbitCount
          (code.rotationPermutation hwellFormed *
            code.pairingPermutation
              hwellFormed) : ℤ) +
        (code.edgeCount : ℤ)
  have hface :
      code.facePermutation hwellFormed =
        code.rotationPermutation hwellFormed *
          code.pairingPermutation hwellFormed := by
    apply Equiv.ext
    intro dart
    rfl
  rw [hface]
  ring

end SymPlGH.Source.MapCode
