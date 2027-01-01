module

public import SymPlGH.Algorithm.Pfaffian.NumericOrbitIdentifierProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Computing a numbered map's face-successor table

A map is supplied here by two framed numeric dart tables: vertex rotation
and edge pairing. The face successor at `i` is `rotation[pairing[i]]`.
The standard TM2 program enumerates the physical rotation table, keeps both
tables as read-only context, and performs two certified indexed lookups per
dart. The bridge identifies its output with `MapCode.faceRotation`.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source

abbrev NumericMapFaceTableProgram.N := natBitEncoding
open NumericMapFaceTableProgram
abbrev NumericMapFaceTableProgram.natRow := listBitEncoding N
abbrev NumericMapFaceTableProgram.numericMapEncoding := prodBitEncoding natRow natRow
abbrev NumericMapFaceTableProgram.indexedNatEncoding := prodBitEncoding N N

/-- Face successor obtained from two unchecked numeric dart tables. -/
def numericMapFaceStep
    (tables : List ℕ × List ℕ) (dart : ℕ) : ℕ :=
  tables.1[(tables.2[dart]?.getD 0)]?.getD 0

/-- Complete face successor table, with one result for each physical
rotation-table entry. -/
def numericMapFaceTable
    (tables : List ℕ × List ℕ) : List ℕ :=
  tables.1.mapIdx fun dart _ =>
    numericMapFaceStep tables dart

/-- Two framed-list lookups implement one numeric face successor. The
enumerated entry includes an unused copy of the rotation-table value. -/
noncomputable def numericMapFaceStepProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) ℕ
      (prodBitEncoding numericMapEncoding indexedNatEncoding) N := by
  let tables : Program _ _ _ numericMapEncoding :=
    projectFirst numericMapEncoding indexedNatEncoding
  let indexed : Program _ _ _ indexedNatEncoding :=
    projectSecond numericMapEncoding indexedNatEncoding
  let dart : Program _ _ _ N :=
    (projectFirst N N).comp indexed
  let rotation : Program _ _ _ natRow :=
    (projectFirst natRow natRow).comp tables
  let pairing : Program _ _ _ natRow :=
    (projectSecond natRow natRow).comp tables
  let paired : Program _ _ _ N :=
    (selectFramedListGetD N 0).comp
      (dart.fanout pairing)
  exact (selectFramedListGetD N 0).comp
    (paired.fanout rotation)

/-- The face step program computes the face step of the dart. -/
@[simp] theorem numericMapFaceStepProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericMapFaceStepProgram.run
        (tables, (dart, value)) =
      numericMapFaceStep tables dart :=
  rfl

/-- A standard polynomial-time two-tape program for the complete numeric
face-successor table. -/
noncomputable def numericMapFaceTableProgram :
    Program (List ℕ × List ℕ) (List ℕ)
      numericMapEncoding natRow := by
  let rotation : Program _ _ numericMapEncoding natRow :=
    projectFirst natRow natRow
  let indexed : Program _ _ numericMapEncoding
      (listBitEncoding indexedNatEncoding) :=
    (enumerateFramedList N).comp rotation
  exact (retainedWordRow numericMapFaceStepProgram).comp
    ((Program.identity numericMapEncoding).fanout indexed)

/-- The face table program computes the face-successor table of a numbered map. -/
theorem numericMapFaceTableProgram_run
    (tables : List ℕ × List ℕ) :
    numericMapFaceTableProgram.run tables =
      numericMapFaceTable tables := by
  simp only [numericMapFaceTableProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    enumerateFramedList_run, projectFirst_run,
    numericMapFaceTable]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- The face table of a numeric map has one entry per dart. -/
@[simp] theorem numericMapFaceTable_length
    (tables : List ℕ × List ℕ) :
    (numericMapFaceTable tables).length =
      tables.1.length := by
  simp [numericMapFaceTable]

/-- Feeding a numbered combinatorial map's two tables into the numeric
program yields precisely its proof-side face-rotation table. -/
theorem numericMapFaceTable_mapCode
    (code : MapCode) :
    numericMapFaceTable
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) =
      numericSuccessorTable code.faceRotation := by
  unfold numericMapFaceTable
  rw [List.mapIdx_eq_ofFn]
  simp only [numericSuccessorTable_length]
  unfold numericSuccessorTable
  congr 1
  funext dart
  simp [numericMapFaceStep, MapCode.faceRotation]

end SymPlGH.Algorithm.Pfaffian
