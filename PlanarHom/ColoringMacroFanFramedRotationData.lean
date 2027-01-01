/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroFanFramedRotationData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroFanFramedRotationTableHost
public import PlanarHom.ColoringMacroFanFramedRotationTableVertexroot
public import PlanarHom.ColoringMacroFanFramedRotationTableVertexrank
public import PlanarHom.ColoringMacroFanFramedRotationTableParent
public import PlanarHom.ColoringMacroFanFramedRotationTableParentedge
public import PlanarHom.ColoringMacroFanFramedRotationTableConnectrank
public import PlanarHom.ColoringMacroFanFramedFaceData

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.FanFramed
def rotateValue (i : ℕ) : ℕ := nextValue (if i%2=0 then i+1 else i-1)
end PlanarHom.ColoringMacroFaces.FanFramed
