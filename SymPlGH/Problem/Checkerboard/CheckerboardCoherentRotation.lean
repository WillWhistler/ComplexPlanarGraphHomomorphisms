module

public import SymPlGH.Problem.Checkerboard.CheckerboardThetaSigns
public import SymPlGH.Source.Checkerboard.CheckerboardTrackPlanarity

/-!
# One orientation for the original checkerboard track drawing

Rotation and pairing connect the signs of the original edge
midpoints. Wide vertices and face centres read this sign; rows
of degree at most two admit both readings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour SymPlGH.Bridge.RotationWheel

variable {code : MapCode} {well : code.WellFormed}
variable (colour : (code.componentPermutationSystem well).CheckerboardColouring)
variable (D : MeasuredPlaneDrawing (code.checkerboardTrackRows well))

private abbrev p := code.rotationPermutation well
private abbrev r := code.checkerboardTrackRows well
private abbrev vert (d : Fin code.dartCount) := code.checkerboardVertexPoint well d
private abbrev mid (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev face (d : Fin code.dartCount) := code.checkerboardFacePoint well d

end SymPlGH.Source.MapCode
