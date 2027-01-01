/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroCrossFramedFaceCheckGapbound.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroCrossFramedFaceData
public import PlanarHom.FiniteIntervalCheck

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.CrossFramed
set_option maxRecDepth 100000
private theorem gapBound_b0 : ∀ i : Fin 16, gapValue (0+i.val) < 6336 := by decide +kernel

theorem gapBound : ∀ i : Fin 16, gapValue i.val < 6336 := by
  simpa only [Nat.zero_add] using gapBound_b0

end PlanarHom.ColoringMacroFaces.CrossFramed
