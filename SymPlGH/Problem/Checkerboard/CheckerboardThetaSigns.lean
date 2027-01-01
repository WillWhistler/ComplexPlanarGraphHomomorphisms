module

public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing
public import SymPlGH.Problem.Checkerboard.CheckerboardMidpointOrder
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoTheta
public import SymPlGH.Problem.Checkerboard.CheckerboardFaceTrackTheta

/-!
# Rotation signs across the original checkerboard tracks

The three literal theta comparisons connect midpoint rows to
wide primal and dual rows and connect the two midpoint rows
across a degree-two primal vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart SymPlGH.Bridge.RotationWheel

variable {code : MapCode} {well : code.WellFormed}
variable (colour : (code.componentPermutationSystem well).CheckerboardColouring)
variable (D : MeasuredPlaneDrawing (code.checkerboardTrackRows well))

private abbrev p := code.rotationPermutation well
private abbrev f := p (well := well) * code.pairingPermutation well
private abbrev R := code.checkerboardTrackRows well
private abbrev vert (d : Fin code.dartCount) := code.checkerboardVertexPoint well d
private abbrev mid (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev face (d : Fin code.dartCount) := code.checkerboardFacePoint well d
private abbrev fDart := checkerboardTrackFaceDart (code := code)

private theorem face_prev (d : Fin code.dartCount) :
    (R (well := well)).rotation.symm (fDart d) = fDart ((f (well := well)) d) := by
  apply (R (well := well)).rotation.injective
  rw [Equiv.apply_symm_apply,checkerboardTrackRotation_face,Equiv.symm_apply_apply]

end SymPlGH.Source.MapCode
