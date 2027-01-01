/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroTestFramedFaceCheckGapbound.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroTestFramedFaceData
public import PlanarHom.FiniteIntervalCheck

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.TestFramed
set_option maxRecDepth 100000
private theorem gapBound_b0 : ∀ i : Fin 13, gapValue (0+i.val) < 570 := by decide +kernel

theorem gapBound : ∀ i : Fin 13, gapValue i.val < 570 := by
  simpa only [Nat.zero_add] using gapBound_b0

end PlanarHom.ColoringMacroFaces.TestFramed
