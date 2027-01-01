/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringMacroTestFramedRotationData.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringMacroTestFramedRotationTableHost
public import PlanarHom.ColoringMacroTestFramedRotationTableVertexroot
public import PlanarHom.ColoringMacroTestFramedRotationTableVertexrank
public import PlanarHom.ColoringMacroTestFramedRotationTableParent
public import PlanarHom.ColoringMacroTestFramedRotationTableParentedge
public import PlanarHom.ColoringMacroTestFramedRotationTableConnectrank
public import PlanarHom.ColoringMacroTestFramedFaceData

@[expose] public section

namespace PlanarHom.ColoringMacroFaces.TestFramed
def rotateValue (i : ℕ) : ℕ := nextValue (if i%2=0 then i+1 else i-1)
end PlanarHom.ColoringMacroFaces.TestFramed
