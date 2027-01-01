module

public import SymPlGH.Problem.Numbered.NumberedCycleArcs
public import SymPlGH.Source.Checkerboard.CheckerboardTrackFaceCorners
public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves

/-!
# The literal four occurrences of an original checkerboard corner

There are two different original midpoints in the corner.
The vertex and the face centre are on its other two sites. The
successor of each reversed incoming port is the displayed next
outgoing port in the original track rotation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {code : MapCode} {well : code.WellFormed}
variable (colour : (code.componentPermutationSystem well).CheckerboardColouring)

abbrev CheckerboardOriginalCornerCycle.r := code.rotationPermutation well
open CheckerboardOriginalCornerCycle
abbrev CheckerboardOriginalCornerCycle.f := r (well := well) * code.pairingPermutation well
abbrev CheckerboardOriginalCornerCycle.prev (d : Fin code.dartCount) := (f (well := well)).symm d
private abbrev mid (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev vert (d : Fin code.dartCount) := code.checkerboardVertexPoint well d
private abbrev face (d : Fin code.dartCount) := code.checkerboardFacePoint well d

include colour in
/-- Consecutive flags on a face use two different physical edges. -/
theorem checkerboardPredecessor_separation (d : Fin code.dartCount) :
    prev (well := well) d ≠ d ∧ prev (well := well) d ≠ code.pairing d := by
  let p := prev (well := well) d
  have next := (f (well := well)).apply_symm_apply d
  have fNext : (f (well := well)).SameCycle p d := ⟨1,by rw [zpow_one]; exact next⟩
  constructor
  · intro eq
    have flip := colour.shore_at_next_face p
    change colour.shore ((f (well := well)) p) = !(colour.shore p) at flip
    rw [show (f (well := well)) p = d from next,show p = d from eq] at flip
    cases bit : colour.shore d <;> simp [bit] at flip
  · intro eq
    have read := colour.sameColour_of_sameFace fNext
    have flip := colour.colourAcrossEdge d
    change colour.faceColour (code.pairing d) = !(colour.faceColour d) at flip
    rw [show p = code.pairing d from eq,flip] at read
    cases bit : colour.faceColour d <;> simp [bit] at read

end SymPlGH.Source.MapCode
