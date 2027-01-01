module

public import SymPlGH.Problem.Checkerboard.CheckerboardAdjacentBlackCorners
public import SymPlGH.Problem.Numbered.NumberedForestCommonPrefix
public import SymPlGH.Problem.Numbered.NumberedOccurrencePathReversal
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Source.Checkerboard.CheckerboardDualOccurrenceForest

/-!
# The actual shared host arc of two consecutive black corners

Reverse the first capped host path at the common midpoint.
The original dual forest and its retained black spokes contain
both paths. Their common support is one nonempty original arc.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}

private abbrev previous (d : Fin current.dartCount) :=
  (current.rotationPermutation valid * current.pairingPermutation valid).symm d

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
