module

public import SymPlGH.Problem.Ordered.OrderedRootedAttachment
public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# Install the initial portions of actual boundary legs

Each fresh leaf is the specified cut on the original arc. The
assembly keeps every original vertex and occurrence and uses the
same root point and entire retained leg.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval
open PlanarHom.MultiGraph.RibbonDrawing

/-- Keep the exact prefix from the start of an arc to its given cut. -/
def initialBoundaryLeg (arc : C(I,Plane)) (cut : I) : C(I,Plane) :=
  arc.comp (middleParameter 0 cut cut.property.1)

/-- The initial boundary leg starts at the start of the arc. -/
@[simp] theorem initialBoundaryLeg_zero (arc : C(I,Plane)) (cut : I) :
    initialBoundaryLeg arc cut 0 = arc 0 := by
  change arc (middleParameter 0 cut cut.property.1 0) = _
  rw [middleParameter_zero]

/-- The initial boundary leg ends at the cut point of the arc. -/
@[simp] theorem initialBoundaryLeg_one (arc : C(I,Plane)) (cut : I) :
    initialBoundaryLeg arc cut 1 = arc cut := by
  change arc (middleParameter 0 cut cut.property.1 1) = _
  rw [middleParameter_one]

/-- Every point strictly before the terminal comes from a parameter
strictly before the original cut. -/
theorem initialBoundaryLeg_parameter_lt {cut t : I} (positive : (0 : I) < cut) (before : t < 1) :
    middleParameter 0 cut cut.property.1 t < cut := by
  have ordered := middleParameter_strictMono 0 cut positive before
  rwa [middleParameter_one] at ordered

namespace PlaneDrawing

variable {V E J : Type} {G : MultiGraph V E} (D : PlaneDrawing G)
variable (root : J → V) (arc : J → C(I,Plane)) (cut : J → I)

end PlaneDrawing
end PlanarHom.MultiGraph
