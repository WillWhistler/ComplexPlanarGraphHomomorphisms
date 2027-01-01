module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerFrontier
public import SymPlGH.Problem.Directed.DirectedCycleSelectedRim

/-!
# Adjacent black corners at the same original chart

The preceding corner's primal arm lies on that corner's frontier.
At the shared midpoint the next corner has the other primal arm
and the common host spoke. These literal incidences distinguish
the two actual complementary regions in one measured drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Bridge.RotationWheel Set unitInterval

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (apart : Disjoint (source.checkerboardPrimalEdges state.2) (source.checkerboardDualEdges state.2))

private abbrev adjacentFace := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (adjacentFace (valid := valid)).symm d
private abbrev live := checkerboardLiveTrackGraph (well := well) origin colour state.2

end SymPlGH.Source.MapCode
