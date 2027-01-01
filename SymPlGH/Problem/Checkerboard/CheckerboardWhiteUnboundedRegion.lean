module

public import SymPlGH.Problem.Checkerboard.CheckerboardDoubledExteriorPlanar
public import SymPlGH.Problem.Selected.SelectedDrawingSupport
public import SymPlGH.Problem.UnboundedFaceChoice
/-!
# Realize the common white exterior at a named original face

The actual black curves are the selected part of the doubled wheel.
The original white port is a point of the retained skeleton in their
complement. Inversion there makes the common region unbounded and
keeps the exact original black ports incident to it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Classical Set PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open PlanarHom.ParallelSource (blackFaceCopyDart outerDart)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq (Dart E)] {G : MultiGraph V E}
variable (R : RotationRows G) (black : Dart E → Bool)
variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)
variable (faces : ∀ a : Dart E, black ((R.rotation * reversePerm E) a) = black a)

private abbrev selected := checkerboardBlackCurves R black contrasts faces

end SymPlGH.Bridge.RotationWheel
