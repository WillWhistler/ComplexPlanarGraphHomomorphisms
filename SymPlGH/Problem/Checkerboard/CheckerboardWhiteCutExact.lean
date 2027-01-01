module

public import SymPlGH.Problem.Checkerboard.CheckerboardWhiteFaceCutArc
public import Schoenflies.FaceCyclesProof

/-!
# Every occurrence of the white crosscut belongs to the arc

The two displayed spokes are the only occurrences at the
midpoint endpoints. Removing an inner half-edge would disconnect
the two chosen original centres in the old dual forest.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation PlanarHom PlanarHom.MultiGraph Set

variable {source : MapCode} {well : source.WellFormed}
variable (history : List NumericCheckerboardEdit)

private abbrev G := source.checkerboardTrackGraph well
private abbrev f := source.rotationPermutation well * source.pairingPermutation well
private abbrev mid := source.checkerboardMidpoint well
private abbrev name := source.checkerboardEdgeName well
private abbrev old := source.checkerboardDualEdges history
private abbrev src := source.checkerboardEdgeSource (f (well := well))
private abbrev dst := source.checkerboardEdgeTarget (f (well := well))
private abbrev centre (a : Fin source.dartCount) : OrbitQuotient (f (well := well)) := ⟦a⟧
private abbrev cut := checkerboardWhiteFaceCutGraph well history

variable {current : MapCode} {valid : current.WellFormed} {state : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
