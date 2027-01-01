/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroLookup.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRankChunks

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate
set_option maxRecDepth 100000
theorem edge_lookup : ∀ e,edgeTree.lookup (edgePath e)=some e := by decide +kernel

theorem vertex_lookup : ∀ v,vertexTree.lookup (vertexPath v)=some v := by decide +kernel
end PlanarHom.ColoringCrossMacroCoordinates
