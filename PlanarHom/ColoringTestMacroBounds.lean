/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringTestMacroBounds.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringTestMacroRankChunks

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringTestMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate
set_option maxRecDepth 100000
theorem edge_nondegenerate : ∀ e,point (graph.src e)≠point (graph.dst e) := by decide +kernel

theorem edge_bounds : edgeTree.bounds (edgeBoundCheck graph point)=true := by decide +kernel

theorem vertex_bounds : vertexTree.bounds (vertexBoundCheck point)=true := by decide +kernel
end PlanarHom.ColoringTestMacroCoordinates
