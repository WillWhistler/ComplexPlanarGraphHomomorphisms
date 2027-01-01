/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringCrossMacroDrawing.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringCrossMacroRankChunks
public import PlanarHom.ColoringCrossMacroLookup
public import PlanarHom.ColoringCrossMacroBounds
public import PlanarHom.ColoringCrossMacroSeparation

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringCrossMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate

theorem points_injective : Function.Injective point := by
  intro v w h
  apply Fin.ext
  simpa only [rank_point] using congrArg coordinateRank h

def spatialCertificate : IntegerDrawingSpatialCertificate.Certificate graph point where
  injective := points_injective
  nondegenerate := edge_nondegenerate
  edges := edgeTree
  vertices := vertexTree
  edgePath := edgePath
  vertexPath := vertexPath
  edgeLookup := edge_lookup
  vertexLookup := vertex_lookup
  edgeBounds := edge_bounds
  vertexBounds := vertex_bounds
  separated := edge_separated
  avoids := edge_avoids

def drawing : PlaneDrawing graph := spatialCertificate.drawing

theorem planar : graph.Planar := ⟨drawing⟩
end PlanarHom.ColoringCrossMacroCoordinates
