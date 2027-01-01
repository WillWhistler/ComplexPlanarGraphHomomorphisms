module

public import SymPlGH.Problem.Medial.MedialStrandPortNumericTables
public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid medial strand port tables

The input contains the two actual successor rows of a map. The program
prints the two numbered port moves of the medial strand system, using
two output entries for each physical input dart row. A predecessor in
the source rotation is found by a framed-list first-occurrence scan.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured

abbrev MedialStrandPortTableProgram.N := SymPlGH.natBitEncoding
open MedialStrandPortTableProgram
abbrev MedialStrandPortTableProgram.L := SymPlGH.listBitEncoding N
abbrev MedialStrandPortTableProgram.Tables := SymPlGH.prodBitEncoding L L
abbrev MedialStrandPortTableProgram.Entry := SymPlGH.prodBitEncoding Tables N

noncomputable def entryIndex :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  projectSecond Tables N

noncomputable def entryTables :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ × List ℕ) Entry Tables :=
  projectFirst Tables N

noncomputable def entryDart :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  divTwo.comp entryIndex

noncomputable def entrySide :
    Program ((List ℕ × List ℕ) × ℕ) Bool Entry
      SymPlGH.boolBitEncoding :=
  parity.comp entryIndex

noncomputable def entryRotation :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ) Entry L :=
  (projectFirst L L).comp entryTables

noncomputable def entryPairing :
    Program ((List ℕ × List ℕ) × ℕ) (List ℕ) Entry L :=
  (projectSecond L L).comp entryTables

noncomputable def entryRotationSuccessor :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  (selectFramedListGetD N 0).comp
    (entryDart.fanout entryRotation)

noncomputable def entryRotationPredecessor :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  (firstIndexFramedList N).comp
    (entryDart.fanout entryRotation)

noncomputable def entryPairedDart :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  (selectFramedListGetD N 0).comp
    (entryDart.fanout entryPairing)

noncomputable def MedialStrandPortTableProgram.twice
    {α : Type} {encoding : SymPlGH.BitEncoding α}
    (value : Program α ℕ encoding N) :
    Program α ℕ encoding N :=
  add.comp (value.fanout value)

/-- Polynomial-time lookup of one opposite-port successor. -/
noncomputable def numericStrandPortOppositeProgram :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  ((selectByBool N).comp
    (entrySide.fanout
      ((twoMulAddOne.comp entryPairedDart).fanout
        (twice entryPairedDart)))).transport
      (fun input => numericStrandPortOpposite input.1 input.2)
      (by
        rintro ⟨⟨rotation, pairing⟩, index⟩
        simp [numericStrandPortOpposite, arithmeticDart,
          arithmeticDartIndex, entrySide, entryDart,
          entryPairedDart, entryPairing, entryTables,
          entryIndex, twice]
        split_ifs <;> omega)

/-- Running `numericStrandPortOppositeProgram` on `(tables, index)` returns
    `numericStrandPortOpposite tables index`. -/
@[simp] theorem numericStrandPortOppositeProgram_run
    (tables : List ℕ × List ℕ) (index : ℕ) :
    numericStrandPortOppositeProgram.run (tables, index) =
      numericStrandPortOpposite tables index := rfl

/-- Polynomial-time lookup of one wire successor. -/
noncomputable def numericStrandPortWireProgram :
    Program ((List ℕ × List ℕ) × ℕ) ℕ Entry N :=
  ((selectByBool N).comp
    (entrySide.fanout
      ((twice entryRotationSuccessor).fanout
        (twoMulAddOne.comp entryRotationPredecessor)))).transport
      (fun input => numericStrandPortWire input.1 input.2)
      (by
        rintro ⟨⟨rotation, pairing⟩, index⟩
        simp [numericStrandPortWire, arithmeticDart,
          arithmeticDartIndex, entrySide, entryDart,
          entryRotationSuccessor, entryRotationPredecessor,
          entryRotation, entryTables, entryIndex, twice]
        split_ifs <;> omega)

/-- Running `numericStrandPortWireProgram` on `(tables, index)` returns `numericStrandPortWire
    tables index`. -/
@[simp] theorem numericStrandPortWireProgram_run
    (tables : List ℕ × List ℕ) (index : ℕ) :
    numericStrandPortWireProgram.run (tables, index) =
      numericStrandPortWire tables index := rfl

noncomputable def portNumbers :
    Program (List ℕ × List ℕ) (List ℕ) Tables L :=
  unaryRange.comp <|
    (framedListLengthUnary N).comp <|
      (appendFramedList N).comp <|
        (projectFirst L L).fanout (projectFirst L L)

/-- The port numbers are the numbers below twice the number of darts. -/
@[simp] theorem portNumbers_run (tables : List ℕ × List ℕ) :
    portNumbers.run tables = List.range (2 * tables.1.length) := by
  simp [portNumbers, two_mul]

/-- Both source-paid numbered port successor rows. -/
noncomputable def numericStrandPortTablesProgram :
    Program (List ℕ × List ℕ) (List ℕ × List ℕ)
      Tables Tables :=
  ((retainedWordRow numericStrandPortOppositeProgram).comp
      ((Program.identity Tables).fanout portNumbers)).fanout
    ((retainedWordRow numericStrandPortWireProgram).comp
      ((Program.identity Tables).fanout portNumbers))

/-- Running `numericStrandPortTablesProgram` on `tables` returns `numericStrandPortTables tables`. -/
@[simp] theorem numericStrandPortTablesProgram_run
    (tables : List ℕ × List ℕ) :
    numericStrandPortTablesProgram.run tables =
      numericStrandPortTables tables := by
  simp [numericStrandPortTablesProgram, numericStrandPortTables]

end SymPlGH.Medial
