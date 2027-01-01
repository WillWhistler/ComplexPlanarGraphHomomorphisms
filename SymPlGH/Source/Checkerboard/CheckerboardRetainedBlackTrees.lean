module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents
public import SymPlGH.Source.NamedSteinerForest
/-!
# Black trees whose old centres remain in the next hosts

The original dual forest only grows. If both endpoints of a
required old terminal path are in the next host trees, they
are in the same host and cannot use a different path there.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom.MultiGraph Set

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state nextState : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}

private abbrev f := source.rotationPermutation well * source.pairingPermutation well
private abbrev g := current.rotationPermutation valid * current.pairingPermutation valid
private abbrev h := next.rotationPermutation nextValid * next.pairingPermutation nextValid
private abbrev src := source.checkerboardEdgeSource (f (well := well))
private abbrev dst := source.checkerboardEdgeTarget (f (well := well))

variable (read : source.CheckerboardForestRead well state current valid origin)
variable (nextRead : source.CheckerboardForestRead well nextState next nextValid nextOrigin)
variable (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
variable (nextColour : (next.componentPermutationSystem nextValid).CheckerboardColouring)

end SymPlGH.Source.MapCode
