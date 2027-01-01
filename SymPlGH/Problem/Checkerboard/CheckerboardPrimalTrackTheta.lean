module

public import SymPlGH.Problem.Measured.MeasuredOccurrenceTheta
public import SymPlGH.Source.Checkerboard.CheckerboardTrackFaceCorners
public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves

/-!
# A primal track and its two adjacent corner paths

At a vertex with distinct predecessor and successor, the direct
track and the rest of each of its two quadrilateral corner walks
form an actual theta. The three paths retain every original dart.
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
private abbrev previous (d : Fin code.dartCount) := (p (well := well)).symm d
private abbrev following (d : Fin code.dartCount) := p (well := well) d
private abbrev middle (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev vertex (d : Fin code.dartCount) := code.checkerboardVertexPoint well d
private abbrev centre (d : Fin code.dartCount) := code.checkerboardFacePoint well d

private abbrev lengths : Fin 3 → ℕ := ![0,2,2]

end SymPlGH.Source.MapCode
