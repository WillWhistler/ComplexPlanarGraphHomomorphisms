/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroWireFramedRotationData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroWireFramedRotationTableHost
public import PlanarHom.ColoringMacroWireFramedRotationTableVertexroot
public import PlanarHom.ColoringMacroWireFramedRotationTableVertexrank
public import PlanarHom.ColoringMacroWireFramedRotationTableParent
public import PlanarHom.ColoringMacroWireFramedRotationTableParentedge
public import PlanarHom.ColoringMacroWireFramedRotationTableConnectrank
public import PlanarHom.ColoringMacroWireFramedFaceData

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.WireFramed
def rotateValue (i : ℕ) : ℕ := nextValue (if i%2=0 then i+1 else i-1)
end PlanarHom.ColoringMacroFaces.WireFramed
