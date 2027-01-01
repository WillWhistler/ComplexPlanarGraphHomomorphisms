module

public import SymPlGH.Source.Checkerboard.CheckerboardPrimalOccurrenceForest

/-!
# The original dual forest and its active spokes

The two dual arms subdivide each named forest edge. A single
black-side arm of an active edge attaches at a fresh midpoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Relation Set

variable {source : MapCode} (well : source.WellFormed)

private abbrev f := source.rotationPermutation well * source.pairingPermutation well
private abbrev s := source.checkerboardEdgeSource (f well)
private abbrev t := source.checkerboardEdgeTarget (f well)
private abbrev G := source.checkerboardTrackGraph well

end SymPlGH.Source.MapCode
