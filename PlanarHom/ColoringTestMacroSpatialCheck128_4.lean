/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringTestMacroSpatialCheck128_4.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringTestMacroSpatialCheck128_3

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringTestMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem apart128_ev_400 : IntegerDrawingSpatialCertificate.Tree.apart (edgeVertexCheck graph point) edgeNode_540 vertexNode_226=true :=
  IntegerDrawingSpatialCertificate.Tree.apart_node apart128_ev_392 apart128_ev_399

theorem apart128_ev_401 : IntegerDrawingSpatialCertificate.Tree.apart (edgeVertexCheck graph point) edgeNode_541 vertexNode_226=true :=
  IntegerDrawingSpatialCertificate.Tree.apart_node apart128_ev_385 apart128_ev_400

theorem apart128_ev_402 : IntegerDrawingSpatialCertificate.Tree.apart (edgeVertexCheck graph point) edgeNode_542 vertexNode_226=true :=
  IntegerDrawingSpatialCertificate.Tree.apart_node apart128_ev_370 apart128_ev_401

end PlanarHom.ColoringTestMacroCoordinates
