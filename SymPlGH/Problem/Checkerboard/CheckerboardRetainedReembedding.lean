module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteUnboundedRegion
public import PlanarHom.PolygonalFaceAccess
public import Mathlib.Topology.GDelta.Basic
public import PlanarHom.PlanarPolygonalization

/-!
# Re-embed the full doubled checkerboard

Move the pole within the named white region to a point outside the
whole wheel. Inversion then retains the physical white skeleton and
all black occurrences, with the skeleton in the common unbounded
component of the black complement.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)
  (S : SelectedSubgraph G) {pole : Plane}

end PlanarHom.MultiGraph.PlaneDrawing

namespace SymPlGH.Bridge.RotationWheel

open Classical Set PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open PlanarHom.ParallelSource (blackFaceCopyDart outerDart)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq (Dart E)] {G : MultiGraph V E}
variable (R : RotationRows G) (black : Dart E → Bool)
variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)
variable (faces : ∀ a : Dart E, black ((R.rotation * reversePerm E) a) = black a)

private abbrev W := graph (ParallelSource.rows R 2)
private abbrev curves := checkerboardBlackCurves R black contrasts faces
private abbrev skeleton := checkerboardRetainedSkeleton R black

end SymPlGH.Bridge.RotationWheel
