module

public import SymPlGH.Problem.Checkerboard.CheckerboardRimPortReads
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveTreeTurn

/-!
# One occupied angular side along the whole live corner rim

At original tree sites the contour first return gives the
kept-row turn. At a retired midpoint only the two rim tracks
are present. The retained chart joins use the original measured
midpoint turns.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (black : colour.faceColour d = true)
variable (apart : Disjoint (source.checkerboardPrimalEdges state.2) (source.checkerboardDualEdges state.2))
variable (D : MeasuredPlaneDrawing (source.checkerboardTrackRows well))
variable (coherent : (∀ v, (D.row v).Forward) ∨ (∀ v, (D.row v).Backward))

private abbrev C := routes.rimCycle read mate black apart
private abbrev P := 2*routes.primal.count+2
private abbrev Q := 2*routes.dual.count+2
private abbrev G := source.checkerboardTrackGraph well
private abbrev live (shade : (current.componentPermutationSystem valid).CheckerboardColouring) :=
  checkerboardLiveTrackGraph (well := well) origin shade state.2
private abbrev f := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (flag : Fin current.dartCount) := (f (valid := valid)).symm flag
private abbrev previousMate (flag : Fin current.dartCount) := current.pairing (previous (valid := valid) flag)
private abbrev occupied (i : Fin (C routes read mate black apart).length) (a : source.CheckerboardTrackDart) :=
  height (D.ray ((C routes read mate black apart).dart i)) (D.ray ((C routes read mate black apart).incomingPort i)) <
    height (D.ray ((C routes read mate black apart).dart i)) (D.ray a) ↔ ¬ (∀ v, (D.row v).Forward)

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
