module

public import SymPlGH.Source.Checkerboard.CheckerboardLiveContourPorts
public import SymPlGH.Source.NamedEdgeForest
/-!
# Primal joins use the old terminal paths and the two chart edges

Each joined edge was an actual retained chart before the edit.
The new primal forest paths can use the old live Steiner trees
between the old endpoints and the two newly contracted edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Relation Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)

abbrev CheckerboardPrimalTerminalJoins.p := source.rotationPermutation well
open CheckerboardPrimalTerminalJoins
abbrev CheckerboardPrimalTerminalJoins.q := current.rotationPermutation valid
private abbrev src := source.checkerboardEdgeSource (p (well := well))
private abbrev dst := source.checkerboardEdgeTarget (p (well := well))
private abbrev old := source.checkerboardPrimalEdges state.2

/-- Every old primal terminal at an original vertex has a retained
source flag naming its literal position. -/
def checkerboardOriginalPrimalTerminals (well : source.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) : Set (OrbitQuotient (p (well := well))) :=
  Set.range fun d => ⟦origin d⟧

/-- Original physical edge names whose two primal halves are used
by an old live vertex tree or an old retained chart. -/
def checkerboardLivePrimalNames (well : source.WellFormed) (valid : current.WellFormed)
    (origin : Fin current.dartCount → Fin source.dartCount) (history : List NumericCheckerboardEdit) :
    Set source.CanonicalEdgeDart :=
  checkerboardActiveOriginalEdges well origin ∪
    {e | ∃ v : OrbitQuotient (q (valid := valid)), e ∈ checkerboardLiveVertexEdges (well := well) origin history v}

private abbrev terminals := checkerboardOriginalPrimalTerminals well origin
private abbrev physical := checkerboardLivePrimalNames well valid origin state.2
private abbrev name (d : Fin current.dartCount) := source.checkerboardEdgeName well (origin d)

end SymPlGH.Source.MapCode
