module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverNumericSpliceProgram

/-!
# Source-paid physical splice with a selectable first cell corner

The first cell contact can be chosen by the plane geometry. In
particular, this writer does not assume the obstructed corner 1. The
two stage predecessors are explicit binary input indices; a
face/corridor certificate justifies planarity.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Complexity.Structured

abbrev CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.N := natBitEncoding
open CountingOneInThreeCrossoverNumericFlexibleSpliceProgram
abbrev CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.Row := listBitEncoding N
abbrev CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.Rows := prodBitEncoding Row Row
abbrev CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.Pair := prodBitEncoding N N
abbrev CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.Sites := prodBitEncoding Pair Pair
abbrev OldInput := prodBitEncoding Sites Rows
abbrev CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.Input := prodBitEncoding N OldInput

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.corner :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  projectFirst N OldInput

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.payload :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ)))
      (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      Input OldInput :=
  projectSecond N OldInput

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.oldSites :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (ℕ × ℕ) Input Pair :=
  (projectFirst Pair Pair).comp
    ((projectFirst Sites Rows).comp payload)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.predecessors :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (ℕ × ℕ) Input Pair :=
  (projectSecond Pair Pair).comp
    ((projectFirst Sites Rows).comp payload)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.occurrenceX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectFirst N N).comp oldSites

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.occurrenceY :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectSecond N N).comp oldSites

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.predecessorX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectFirst N N).comp predecessors

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.predecessorY :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectSecond N N).comp predecessors

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.hostTables :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  (projectSecond Sites Rows).comp payload

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.hostCount :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (lengthFramedList N).comp
    ((projectFirst Row Row).comp hostTables)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.cellIndex (offset : ℕ) :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  add.comp (hostCount.fanout (constant Input N offset))

noncomputable def firstCellIndex :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  add.comp (hostCount.fanout corner)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.cellTables :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  constant Input Rows
    (rawPottsTables oneInThreeCrossoverIncidenceCode)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.summedTables :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  disjointSumTablesProgram.comp (hostTables.fanout cellTables)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.afterInputX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceX.fanout firstCellIndex).fanout summedTables)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.afterInputY :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceY.fanout (cellIndex 7)).fanout afterInputX)

noncomputable def CountingOneInThreeCrossoverNumericFlexibleSpliceProgram.afterOutputX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorX.fanout
      (occurrenceX.fanout (cellIndex 25))).fanout afterInputY)

/-- Standard-TM2 raw map-table writer for a supplied first contact. -/
noncomputable def crossoverSpliceTablesAtInputX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorY.fanout
      (occurrenceY.fanout (cellIndex 43))).fanout afterOutputX)

/-- The splice tables at input `x`. -/
@[simp] theorem crossoverSpliceTablesAtInputX_run
    (inputXCorner occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (tables : List ℕ × List ℕ) :
    crossoverSpliceTablesAtInputX.run
      (inputXCorner,
        (((occurrenceX, occurrenceY),
          (predecessorX, predecessorY)), tables)) =
      crossoverSpliceNumericTablesAtInputX inputXCorner
        occurrenceX occurrenceY predecessorX predecessorY tables := by
  rfl

end SymPlGH.Problem.Potts
