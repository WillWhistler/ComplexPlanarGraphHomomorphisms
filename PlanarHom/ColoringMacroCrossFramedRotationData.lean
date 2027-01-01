/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroCrossFramedRotationData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroCrossFramedRotationTableHost
public import PlanarHom.ColoringMacroCrossFramedRotationTableVertexroot
public import PlanarHom.ColoringMacroCrossFramedRotationTableVertexrank
public import PlanarHom.ColoringMacroCrossFramedRotationTableParent
public import PlanarHom.ColoringMacroCrossFramedRotationTableParentedge
public import PlanarHom.ColoringMacroCrossFramedRotationTableConnectrank
public import PlanarHom.ColoringMacroCrossFramedFaceData

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.CrossFramed
def rotateValue (i : ℕ) : ℕ := nextValue (if i%2=0 then i+1 else i-1)
end PlanarHom.ColoringMacroFaces.CrossFramed
