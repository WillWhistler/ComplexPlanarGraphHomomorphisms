module

public import SymPlGH.Problem.Checkerboard.CheckerboardDoubledSubgraphs
public import PlanarHom.PlanarNeighborhoods
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# One complementary region reaches every black port

The white-side skeleton is connected by literal paths along the
original edges. A separate spoke from its original centre approaches
each black-side port. The entire open spoke is in the common region
of the complement of the black curves.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Classical Set unitInterval
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.ParallelSource (blackFaceCopyDart whiteFaceCopy whiteFaceCopyDart)

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)] {G : MultiGraph V E}
variable (R : RotationRows G) (black : Dart E → Bool)

abbrev CheckerboardDoubledExterior.Q := graph (ParallelSource.rows R 2)
open CheckerboardDoubledExterior
private abbrev skeleton := checkerboardRetainedSkeleton R black

variable (contrasts : ∀ a : Dart E, black (a.1,!a.2) = !black a)
variable (faces : ∀ a : Dart E, black ((R.rotation * reversePerm E) a) = black a)
variable (D : PlaneDrawing (Q R))

private abbrev curves := checkerboardBlackCurves R black contrasts faces
private abbrev complement := (D.selectedImage (curves R black contrasts faces))ᶜ

end SymPlGH.Bridge.RotationWheel
