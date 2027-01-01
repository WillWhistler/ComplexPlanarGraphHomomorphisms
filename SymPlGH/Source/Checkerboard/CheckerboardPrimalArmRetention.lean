module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackComponents
public import SymPlGH.Source.NamedSteinerForest
/-!
# Retained primal arms preserve the live primal subtrees

The original primal flag points are read in the new forest.
An acyclic enlargement keeps every old path between those
points when its chart arms all remain in the new carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph Set Relation

variable {source current next : MapCode} {well : source.WellFormed}
variable {valid : current.WellFormed} {nextValid : next.WellFormed}
variable {state fresh : NumericCheckerboardScheduleState}
variable {origin : Fin current.dartCount → Fin source.dartCount}
variable {nextOrigin : Fin next.dartCount → Fin source.dartCount}

private abbrev p := source.rotationPermutation well
private abbrev q := current.rotationPermutation valid
private abbrev src := source.checkerboardEdgeSource (@p source well)
private abbrev dst := source.checkerboardEdgeTarget (@p source well)
private abbrev names (h : List NumericCheckerboardEdit) := source.checkerboardPrimalEdges h
private abbrev terminalNames :=
  namedSteinerEdges (@src source well) (@dst source well)

end SymPlGH.Source.MapCode
