module

public import SymPlGH.Source.Checkerboard.CheckerboardPrimalTerminalJoins
public import SymPlGH.Source.Checkerboard.CheckerboardMoveSourceForest

/-!
# Both degree-two connectors belong to the new primal tree

Removing either joined edge separates the new retained terminals
on the two opposite stars. These are the same original edge names
already carried by the old primal half-edge spokes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

private abbrev p := source.rotationPermutation well
private abbrev s := source.checkerboardEdgeSource (@p source well)
private abbrev t := source.checkerboardEdgeTarget (@p source well)
private abbrev q := current.rotationPermutation valid
private abbrev orbit (d : Fin current.dartCount) : OrbitQuotient (@p source well) := ⟦origin d⟧
private abbrev name (d : Fin current.dartCount) := source.checkerboardEdgeName well (origin d)
private abbrev old := source.checkerboardPrimalEdges state.2

end SymPlGH.Source.MapCode
