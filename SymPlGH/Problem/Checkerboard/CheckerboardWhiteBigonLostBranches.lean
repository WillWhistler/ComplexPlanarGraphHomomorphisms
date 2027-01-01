module

public import SymPlGH.Problem.Checkerboard.CheckerboardPrunedPrimalTracks
public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteBigonRetainedHosts
public import SymPlGH.Problem.Checkerboard.CheckerboardBigonPrimalRim
public import SymPlGH.Problem.Directed.DirectedCycleSelectedRim

/-!
# Every lost white-bigon branch attaches to its literal old rim

The old dual tracks and their original face centres survive.
Each lost primal occurrence is either one of the four chart
arms on the rim or a pruned branch leading to one of those arms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state nextState : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}

private abbrev erased (d : Fin current.dartCount) : Set (Fin current.dartCount) :=
  {d,current.faceRotation d,current.pairing d,current.pairing (current.faceRotation d)}

variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

end SymPlGH.Source.MapCode
