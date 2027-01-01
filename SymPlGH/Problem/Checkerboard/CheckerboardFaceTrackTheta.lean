module

public import SymPlGH.Problem.Checkerboard.CheckerboardPrimalTrackTheta

/-!
# A face track and its two adjacent corner paths

The literal rotation at an original face centre follows the
inverse face turn. A spoke and its two adjacent quadrilateral
corner paths compare that rotation with the midpoint rotation.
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
private abbrev previous (d : Fin code.dartCount) := f (well := well) d
private abbrev following (d : Fin code.dartCount) := (f (well := well)).symm d
private abbrev mid (d : Fin code.dartCount) := code.checkerboardMidpoint well d
private abbrev vertex (d : Fin code.dartCount) := code.checkerboardVertexPoint well d
private abbrev centre (d : Fin code.dartCount) := code.checkerboardFacePoint well d
private abbrev lengths : Fin 3 → ℕ := ![0,2,2]

end SymPlGH.Source.MapCode
