module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverNumericJoin

/-!
# Exact raw numeric tables for a join-first crossover splice

The physical map has a fixed 72-dart cell and six rotation target
swaps. This module composes the costed disjoint-sum, join,
and transfer table operations, without a planarity premise.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source

/-- A six-join numeric updater. Old host occurrence darts and the two
stage-specific predecessors are supplied as binary numbers. The first
cell corner is a parameter; the other three contacts are 7, 25, 43. -/
def crossoverSpliceNumericTablesAtInputX
    (inputXCorner : ℕ)
    (occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (hostTables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let offset := hostTables.1.length
  let summed := disjointSumNumericTables hostTables
    (rawPottsTables oneInThreeCrossoverIncidenceCode)
  let afterInputX := joinVertexNumericTables
    occurrenceX (offset + inputXCorner) summed
  let afterInputY := joinVertexNumericTables
    occurrenceY (offset + 7) afterInputX
  let afterOutputX := transferNumericTables
    predecessorX occurrenceX (offset + 25) afterInputY
  transferNumericTables
    predecessorY occurrenceY (offset + 43) afterOutputX

/-- The corrected literal splice uses outer-face first contact 61. -/
def crossoverSpliceNumericTables
    (occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (hostTables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  crossoverSpliceNumericTablesAtInputX 61
    occurrenceX occurrenceY predecessorX predecessorY hostTables

private theorem oldDart_val {host : MapCode}
    (sites : CrossoverJoinFirstSites host)
    (dart : Fin host.dartCount) :
    (sites.oldDart dart).val = dart.val := rfl

end SymPlGH.Problem.Potts
