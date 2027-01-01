module

public import SymPlGH.Problem.Checkerboard.CheckerboardLeafPetalPorts
public import SymPlGH.Problem.PrimalContourCyclePorts
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackGraph
public import SymPlGH.Source.Checkerboard.CheckerboardTrackRotation
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveTreeTurn

/-!
# The occupied side of the selected leaf's primal rim

At original tree sites the capped contour retains the exact
first-return turn. At chart midpoints the two primal tracks
on the rim exhaust the kept primal ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set
open PlanarHom.PlanarityLRRealization PlanarHom.CirclePoleChart
open SymPlGH.Bridge.RotationWheel

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

abbrev CheckerboardLeafPetalAngles.G := source.checkerboardTrackGraph well
open CheckerboardLeafPetalAngles
private abbrev p := source.rotationPermutation well
private abbrev q := current.rotationPermutation valid
private abbrev S := checkerboardLivePrimalTrackGraph (well := well) (valid := valid) origin state.2

variable (D : MeasuredPlaneDrawing (source.checkerboardTrackRows well))
variable (c : DirectedSimpleCycle (G (well := well)))

private abbrev occupied (i : Fin c.length) (a : source.CheckerboardTrackDart) :=
  height (D.ray (c.dart i)) (D.ray (c.incomingPort i)) < height (D.ray (c.dart i)) (D.ray a) ↔
    ¬ (∀ v, (D.row v).Forward)

variable (read : source.CheckerboardForestRead well state current valid origin)
variable (coherent : (∀ v, (D.row v).Forward) ∨ (∀ v, (D.row v).Backward))
abbrev vclass (a : Fin current.dartCount) := (⟦a⟧ : OrbitQuotient (current.rotationPermutation valid))

abbrev vtree (a : Fin current.dartCount) := checkerboardLiveVertexTree (well := well) origin state.2 (vclass (valid := valid) a)


namespace CheckerboardLeafPetalRoutes

variable {M : (current.componentPermutationSystem valid).LeafCut}
variable (routes : CheckerboardLeafPetalRoutes well valid origin state.2 M)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))

private abbrev C := routes.petalCycle read mate
private abbrev P := 2*routes.tip.count+2
private abbrev Q := 2*routes.base.count+2

end CheckerboardLeafPetalRoutes
end SymPlGH.Source.MapCode
