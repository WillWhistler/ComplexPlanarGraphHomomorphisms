module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverNumericSplice
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid six-join crossover map tables

The host's complete framed rotation/pairing rows pay for the numeric
spliced table. Four binary dart indices identify the two old
occurrences and the two stage-specific predecessors. This is a raw
table construction; plane corridors remain a separate certificate.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev CountingOneInThreeCrossoverNumericSpliceProgram.N := natBitEncoding
open CountingOneInThreeCrossoverNumericSpliceProgram
abbrev CountingOneInThreeCrossoverNumericSpliceProgram.Row := listBitEncoding N
abbrev CountingOneInThreeCrossoverNumericSpliceProgram.Rows := prodBitEncoding Row Row
abbrev CountingOneInThreeCrossoverNumericSpliceProgram.Pair := prodBitEncoding N N
abbrev CountingOneInThreeCrossoverNumericSpliceProgram.Sites := prodBitEncoding Pair Pair
abbrev CountingOneInThreeCrossoverNumericSpliceProgram.Input := prodBitEncoding Sites Rows

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.sitesField :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ((ℕ × ℕ) × (ℕ × ℕ)) Input Sites :=
  projectFirst Sites Rows

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.oldSites :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (ℕ × ℕ) Input Pair :=
  (projectFirst Pair Pair).comp sitesField

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.predecessors :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (ℕ × ℕ) Input Pair :=
  (projectSecond Pair Pair).comp sitesField

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.occurrenceX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectFirst N N).comp oldSites

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.occurrenceY :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectSecond N N).comp oldSites

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.predecessorX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectFirst N N).comp predecessors

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.predecessorY :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectSecond N N).comp predecessors

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.hostTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  projectSecond Sites Rows

noncomputable def hostRotation :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ) Input Row :=
  (projectFirst Row Row).comp hostTables

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.hostCount :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (lengthFramedList N).comp hostRotation

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.cellIndex (offset : ℕ) :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  add.comp (hostCount.fanout (constant Input N offset))

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.cellTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  constant Input Rows
    (rawPottsTables oneInThreeCrossoverIncidenceCode)

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.summedTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  disjointSumTablesProgram.comp (hostTables.fanout cellTables)

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.afterInputX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceX.fanout (cellIndex 61)).fanout summedTables)

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.afterInputY :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceY.fanout (cellIndex 7)).fanout afterInputX)

noncomputable def CountingOneInThreeCrossoverNumericSpliceProgram.afterOutputX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorX.fanout
      (occurrenceX.fanout (cellIndex 25))).fanout afterInputY)

/-- Literal standard-TM2 physical splice table writer. -/
noncomputable def crossoverSpliceTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorY.fanout
      (occurrenceY.fanout (cellIndex 43))).fanout afterOutputX)

/-- The splice tables program computes the crossover splice tables. -/
@[simp] theorem crossoverSpliceTables_run
    (occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (tables : List ℕ × List ℕ) :
    crossoverSpliceTables.run
        (((occurrenceX, occurrenceY),
          (predecessorX, predecessorY)), tables) =
      crossoverSpliceNumericTables
        occurrenceX occurrenceY predecessorX predecessorY tables := by
  rfl

end SymPlGH.Problem.Potts
