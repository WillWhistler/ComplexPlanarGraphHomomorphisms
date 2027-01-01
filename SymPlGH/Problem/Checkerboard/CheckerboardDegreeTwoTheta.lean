module

public import SymPlGH.Problem.Checkerboard.CheckerboardPrimalTrackTheta

/-!
# Compare adjacent midpoint orders through a degree-two vertex

The three original paths pass through the vertex and the centres
of its two distinct incident faces. Their reversed final germs
read the same literal midpoint triple in both local rotations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart

variable {code : MapCode} {well : code.WellFormed}
variable (colour : (code.componentPermutationSystem well).CheckerboardColouring)

private abbrev p := code.rotationPermutation well
private abbrev f := p (well := well) * code.pairingPermutation well
private abbrev G := code.checkerboardTrackGraph well
private abbrev m := code.pairing
private abbrev mid (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev vertex (d : Fin code.dartCount) := code.checkerboardVertexPoint well d
private abbrev centre (d : Fin code.dartCount) := code.checkerboardFacePoint well d

private def siteRows (d e : Fin code.dartCount) : Fin 3 → Fin 3 → code.CheckerboardTrackPoint well :=
  ![![mid (well := well) d,vertex (well := well) d,mid (well := well) e],
    ![mid (well := well) d,centre (well := well) d,mid (well := well) e],
    ![mid (well := well) d,centre (well := well) (m (code := code) d),mid (well := well) e]]

private def dartRows (d e : Fin code.dartCount) : Fin 3 → Fin 2 → code.CheckerboardTrackDart :=
  ![![checkerboardTrackPrimalDart d,checkerboardTrackVertexDart e],
    ![checkerboardTrackDualDart d,checkerboardTrackFaceDart (m (code := code) e)],
    ![checkerboardTrackDualDart (m (code := code) d),checkerboardTrackFaceDart e]]

end SymPlGH.Source.MapCode
