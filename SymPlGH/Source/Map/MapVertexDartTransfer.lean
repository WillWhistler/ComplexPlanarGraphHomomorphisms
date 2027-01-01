module

public import SymPlGH.Source.Map.MapVertexCornerJoinSameFacePlanar
public import SymPlGH.Source.Map.MapVertexCornerJoinDifferentComponents
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient

/-!
# Move one incidence dart between variable vertices

An occurrence reassignment changes the vertex rotation, never the
edge pairing. Given the predecessor of a selected dart, one target
swap makes that dart a singleton vertex. A second target swap joins
the singleton into another vertex cycle. This is the map operation
needed for the two old clause occurrences in a crossover splice.

The first split preserves planarity by the same-cycle Euler-potential
inequality. The second join is planar under either a same-face or a
cross-component corner certificate. A later strip construction must
provide those corridor certificates at its chosen occurrence sites.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- Cut one dart out of its current vertex rotation cycle. The
equation `code.rotation predecessor = selected` identifies the
physical predecessor and is used by the fixed-point theorem below. -/
def detachVertexDart (code : MapCode)
    (predecessor selected : Fin code.dartCount) : MapCode :=
  code.joinVertexCorners predecessor selected

/-- Join the detached singleton dart into a target vertex cycle. -/
def transferVertexDart (code : MapCode)
    (predecessor selected target : Fin code.dartCount) : MapCode :=
  (code.detachVertexDart predecessor selected).joinVertexCorners
    selected target

/-- A dart transfer keeps the dart count. -/
@[simp] theorem transferVertexDart_dartCount
    (code : MapCode)
    (predecessor selected target : Fin code.dartCount) :
    (code.transferVertexDart predecessor selected target).dartCount =
      code.dartCount := rfl

/-- A dart transfer keeps the pairing. -/
@[simp] theorem transferVertexDart_pairing
    (code : MapCode)
    (predecessor selected target dart : Fin code.dartCount) :
    (code.transferVertexDart predecessor selected target).pairing dart =
      code.pairing dart := rfl

end SymPlGH.Source.MapCode
