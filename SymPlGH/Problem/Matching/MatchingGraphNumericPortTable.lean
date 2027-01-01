module

public import SymPlGH.Problem.Matching.MatchingGraphPairingTableProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Polynomial-time indexed port tables for matching graph rotation

The intrinsic matching graph rotation follows left vertex ports in cyclic
order. This module turns nested numeric RawCode rows into a flat framed list
of `(edge label, row index, port index)` records. The source row order and
port order are retained exactly, so a subsequent finite lookup can locate
the unique port carrying any edge label in a well-formed code.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingGraphNumericPortTable.N := natBitEncoding
open MatchingGraphNumericPortTable
abbrev MatchingGraphNumericPortTable.natRow := listBitEncoding N
abbrev MatchingGraphNumericPortTable.pairN := prodBitEncoding N N
abbrev MatchingGraphNumericPortTable.portRecordEncoding := prodBitEncoding N pairN
abbrev MatchingGraphNumericPortTable.indexedRowEncoding :=
  prodBitEncoding N numericRowBitEncoding

/-- A physical port record stores its edge label followed by its ordered
row and port indices. -/
abbrev NumericPortRecord := ℕ × (ℕ × ℕ)

/-- The ordered numeric ports of one side of a RawCode. -/
def numericPortTable (rows : List NumericRow) :
    List NumericPortRecord :=
  (rows.mapIdx fun row position =>
    position.2.mapIdx fun port edge =>
      (edge, (row, port))).flatten

/-- Route an indexed port to its flat edge/row/port record. -/
noncomputable def numericIndexedPortRecordProgram :
    Program (ℕ × (ℕ × ℕ)) NumericPortRecord
      (prodBitEncoding N pairN) portRecordEncoding := by
  let row : Program _ _ _ N :=
    projectFirst N pairN
  let portAndEdge : Program _ _ _ pairN :=
    projectSecond N pairN
  let port : Program _ _ _ N :=
    (projectFirst N N).comp portAndEdge
  let edge : Program _ _ _ N :=
    (projectSecond N N).comp portAndEdge
  exact edge.fanout (row.fanout port)

/-- Running `numericIndexedPortRecordProgram` on `(row, (port, edge))` returns `(edge, (row,
    port))`. -/
@[simp] theorem numericIndexedPortRecordProgram_run
    (row port edge : ℕ) :
    numericIndexedPortRecordProgram.run
        (row, (port, edge)) =
      (edge, (row, port)) :=
  rfl

/-- Expand one indexed numeric row into its ordered port records. -/
noncomputable def numericPortRecordsOfRowProgram :
    Program (ℕ × NumericRow) (List NumericPortRecord)
      indexedRowEncoding
      (listBitEncoding portRecordEncoding) := by
  let row : Program _ _ indexedRowEncoding N :=
    projectFirst N numericRowBitEncoding
  let data : Program _ _ indexedRowEncoding
      numericRowBitEncoding :=
    projectSecond N numericRowBitEncoding
  let ports : Program _ _ indexedRowEncoding natRow :=
    (projectSecond N natRow).comp data
  let indexedPorts : Program _ _ indexedRowEncoding
      (listBitEncoding pairN) :=
    (enumerateFramedList N).comp ports
  exact (retainedWordRow numericIndexedPortRecordProgram).comp
    (row.fanout indexedPorts)

/-- Running `numericPortRecordsOfRowProgram` on `(row, position)` returns `position.2.mapIdx fun
    port edge => (edge, (row, port))`. -/
theorem numericPortRecordsOfRowProgram_run
    (row : ℕ) (position : NumericRow) :
    numericPortRecordsOfRowProgram.run
        (row, position) =
      position.2.mapIdx fun port edge =>
        (edge, (row, port)) := by
  simp only [numericPortRecordsOfRowProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run,
    enumerateFramedList_run,
    projectFirst_run, projectSecond_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- Expand every physical row and flatten its port records. -/
noncomputable def numericPortTableProgram :
    Program (List NumericRow) (List NumericPortRecord)
      (listBitEncoding numericRowBitEncoding)
      (listBitEncoding portRecordEncoding) :=
  (flattenFramedList portRecordEncoding).comp
    ((mapFramedList numericPortRecordsOfRowProgram).comp
      (enumerateFramedList numericRowBitEncoding))

/-- The port table program computes the numeric port table of the rows. -/
theorem numericPortTableProgram_run
    (rows : List NumericRow) :
    numericPortTableProgram.run rows =
      numericPortTable rows := by
  simp only [numericPortTableProgram,
    Program.comp_run, flattenFramedList_run,
    mapFramedList_run, enumerateFramedList_run,
    numericPortTable]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1
  congr 1
  funext row
  exact numericPortRecordsOfRowProgram_run
    row.val (rows[row.val])

/-- On a dependent statement row list, numeric records enumerate exactly
the proof-side row-port candidates and their edge labels. -/
theorem numericPortTable_rawRows
    {edges : ℕ} (rows : List (Row edges)) :
    numericPortTable (rows.map Row.toNumeric) =
      (SymPlGH.Bridge.rowPortCandidates rows).map
        (fun position =>
          ((SymPlGH.Bridge.edgeAt rows position).val,
            (position.1.val, position.2.val))) := by
  simp [numericPortTable,
    SymPlGH.Bridge.rowPortCandidates,
    SymPlGH.Bridge.edgeAt,
    Row.toNumeric,
    List.mapIdx_eq_ofFn,
    List.map_ofFn, List.map_flatten]
  congr 1
  congr 1
  funext row
  simp [List.map_ofFn]
  funext port
  rfl

end SymPlGH.Problem.Matching
