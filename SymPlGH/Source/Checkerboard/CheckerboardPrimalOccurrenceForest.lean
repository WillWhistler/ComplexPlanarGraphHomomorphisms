module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents

/-!
# Original half-edge subdivision of a named primal forest

The literal two-arm subdivision is an acyclic occurrence
forest. Projecting a path that avoids one half-edge also avoids
the corresponding original named edge.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Relation Set

variable {source : MapCode} (well : source.WellFormed)

private abbrev p := source.rotationPermutation well
private abbrev s := source.checkerboardEdgeSource (p well)
private abbrev t := source.checkerboardEdgeTarget (p well)
private abbrev G := source.checkerboardTrackGraph well

end SymPlGH.Source.MapCode
