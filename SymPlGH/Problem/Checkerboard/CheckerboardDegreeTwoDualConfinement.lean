module

public import SymPlGH.Problem.Checkerboard.CheckerboardCappedDualNamedPath
public import SymPlGH.Problem.Checkerboard.CheckerboardDegreeTwoRimSeam
public import SymPlGH.Source.NamedSteinerForest
/-!
# Pruning the two consecutive black chart marks

Only the two capped host paths can lose old live dual tracks.
The far surviving chart supplies a marked point in that same
old host tree, including when its next live tree is a singleton.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set Relation

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state fresh : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}
variable {nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring}

private abbrev originalFace := source.rotationPermutation well * source.pairingPermutation well
private abbrev face := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (face (valid := valid)).symm d

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
