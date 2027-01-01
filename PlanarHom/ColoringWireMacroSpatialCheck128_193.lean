/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringWireMacroSpatialCheck128_193.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringWireMacroSpatialCheck128_192

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringWireMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem apart128_ev_19300 : IntegerDrawingSpatialCertificate.Tree.apart (edgeVertexCheck graph point) edgeNode_2624 vertexNode_1058=true :=
  IntegerDrawingSpatialCertificate.Tree.apart_node apart128_ev_13894 apart128_ev_19299

end PlanarHom.ColoringWireMacroCoordinates
