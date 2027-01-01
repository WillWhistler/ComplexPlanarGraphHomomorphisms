module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerRim
public import SymPlGH.Problem.Checkerboard.CheckerboardCornerPathTurns

/-!
# Exact incoming and outgoing ports of the directed live rim

The two path blocks contain the turns on their original trees,
with one original midpoint between successive tree sites.
The two cap joins use the retained chart ports.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

variable {V E : Type} {G : MultiGraph V E}

end PlanarHom.MultiGraph.DirectedSimpleCycle

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (black : colour.faceColour d = true)
variable (apart : Disjoint (source.checkerboardPrimalEdges state.2) (source.checkerboardDualEdges state.2))

private abbrev previous (flag : Fin current.dartCount) :=
  (current.rotationPermutation valid * current.pairingPermutation valid).symm flag
private abbrev c := routes.rimCycle read mate black apart
private abbrev p := 2*routes.primal.count+2
private abbrev q := 2*routes.dual.count+2

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
