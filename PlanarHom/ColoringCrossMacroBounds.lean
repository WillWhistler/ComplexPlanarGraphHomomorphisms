/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroBounds.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroBoundParts9
public import PlanarHom.ColoringCrossMacroRankChunks

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate
set_option maxRecDepth 100000
 theorem endpoints_ne : ∀e,graph.src e≠graph.dst e := by decide +kernel
 theorem edge_nondegenerate (e : Edge) : point (graph.src e)≠point (graph.dst e) := by
  intro h
  have hv := congrArg coordinateRank h
  simp only [rank_point] at hv
  exact endpoints_ne e (Fin.ext hv)
 theorem edge_bounds : edgeTree.bounds (edgeBoundCheck graph point)=true := edgeNode_6302_bounds
 theorem vertex_bounds : vertexTree.bounds (vertexBoundCheck point)=true := vertexNode_2538_bounds
end PlanarHom.ColoringCrossMacroCoordinates
