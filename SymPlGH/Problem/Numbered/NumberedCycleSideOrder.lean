module

public import SymPlGH.Problem.Numbered.NumberedCycleArcs
public import SymPlGH.Problem.DartArcGerms
public import PlanarHom.PolygonalAttachments
public import SymPlGH.Problem.Ordinary.OrdinaryThetaRayOrder
/-!
# Follow an open side across a literal cycle edge

The selected edge and the reversed remainder of the same cycle
supply the two rim paths. The measured conclusion retains the
exact incoming and outgoing darts in the original drawing.
-/

@[expose] public section

noncomputable section

open scoped Convex

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open Kasteleyn PlanarityLRRealization CirclePoleChart RadialPottsAssemblyGeometry Set unitInterval
open SymPlGH.Source.Permutation

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G) (D : PlaneDrawing G)

/-- The full set of original edge curves in the directed cycle. -/
def rim : Set Plane := ⋃ i, range (D.curve (c.dart i).1)

variable (rays : Dart E → Plane)
variable (germs : ∀ a, StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (rays a))

end PlanarHom.MultiGraph.DirectedSimpleCycle
