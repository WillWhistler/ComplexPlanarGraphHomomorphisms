/-
Copied from `planar-homomorphisms-lean/PlanarHom/ColoringWireMacroDrawing.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ColoringWireMacroRank
public import PlanarHom.ColoringWireMacroBounds
public import PlanarHom.ColoringWireMacroLookup
public import PlanarHom.ColoringWireMacroSeparation

/-! Actual fixed wire macro drawing assembled only from the bounded,
kernel-checked coordinate, coverage, and spatial separation certificates. -/

@[expose] public section

noncomputable section
namespace PlanarHom.ColoringWireMacroCoordinates
open MultiGraph IntegerStraightDrawing IntegerDrawingSpatialCertificate

theorem points_injective : Function.Injective point := by
  intro v w h
  have hh := congrArg coordinateRank h
  simpa only [rank_point] using hh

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
end PlanarHom.ColoringWireMacroCoordinates
