module

public import SymPlGH.Problem.Checkerboard.CheckerboardAdjacentBlackCorners
public import SymPlGH.Problem.Selected.SelectedRedexFaceRetention

/-!
# The two black cells whose boundaries are retained by a primal redex

The redex contains the closed removed tracks and the shared portions
of the two actual original frontiers. The open cells are the same
components as in the full old carrier, in the unchanged drawing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open SymPlGH.Bridge.RotationWheel Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}

private abbrev previous (d : Fin current.dartCount) :=
  (current.rotationPermutation valid * current.pairingPermutation valid).symm d

end SymPlGH.Source.MapCode
