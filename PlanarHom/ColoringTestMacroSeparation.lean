/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringTestMacroSeparation.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringTestMacroSpatialCheck128_4

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringTestMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate
theorem edge_separated : edgeTree.selfApart (edgePairCheck graph point)=true := self128_339
theorem edge_avoids : edgeTree.apart (edgeVertexCheck graph point) vertexTree=true := apart128_ev_402
end PlanarHom.ColoringTestMacroCoordinates
