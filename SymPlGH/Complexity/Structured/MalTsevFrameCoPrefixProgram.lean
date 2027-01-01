module

public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListPrefixEqual
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Source-paid co-prefix records of an encoded frame

One physical marker drives each coordinate scan; every ordered pair
of physical frame rows is tested by the source-paid prefix
equality machine. The result is the raw co-prefix evidence used by
Dyer–Richerby frame normalization. This does not select one coherent
prefix for a whole value class or construct a witness table.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevFrameCoPrefixProgram.D (d : ℕ) := finBitEncoding d
open MalTsevFrameCoPrefixProgram
abbrev MalTsevFrameCoPrefixProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevFrameCoPrefixProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevFrameCoPrefixProgram.Pair (d : ℕ) := prodBitEncoding (Row d) (Row d)
abbrev MalTsevFrameCoPrefixProgram.Record (d : ℕ) :=
  prodBitEncoding natBitEncoding (Pair d)
abbrev MalTsevFrameCoPrefixProgram.Markers := listBitEncoding unitBitEncoding

/-- The exact ordered co-prefix records. Multiplicities of repeated
frame rows remain visible, since the source is a list. -/
def malTsevFrameCoPrefixRecords {d : ℕ}
    (n : ℕ) (rows : List (List (Fin d))) :
    List (ℕ × (List (Fin d) × List (Fin d))) :=
  ((List.range n).flatMap fun index =>
    rows.flatMap fun first =>
      rows.map fun second => (index, (first, second))).filter
        (fun record =>
          record.2.1.take record.1 == record.2.2.take record.1)

/-- Generate one index per physical coordinate marker. -/
noncomputable def malTsevFrameCoordinateIndicesProgram :
    Program (List Unit) (List ℕ)
      Markers (listBitEncoding natBitEncoding) :=
  (mapFramedList
    (projectFirst natBitEncoding unitBitEncoding)).comp
      (enumerateFramedList unitBitEncoding)

/-- The program returns the coordinate indices `0, …, n - 1` for `n` markers. -/
@[simp] theorem malTsevFrameCoordinateIndicesProgram_run
    (markers : List Unit) :
    malTsevFrameCoordinateIndicesProgram.run markers =
      List.range markers.length := by
  simp [malTsevFrameCoordinateIndicesProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp [projectFirst, Function.comp_def]

/-- Ordered physical pairs of the supplied frame rows. -/
noncomputable def malTsevFrameRowPairsProgram (d : ℕ) :
    Program (List (List (Fin d)))
      (List (List (Fin d) × List (Fin d)))
      (Rows d) (listBitEncoding (Pair d)) :=
  (cartesianFramedList (Row d) (Row d)).comp
    (duplicateValue (Rows d))

/-- The program lists all ordered pairs of frame rows. -/
@[simp] theorem malTsevFrameRowPairsProgram_run
    (d : ℕ) (rows : List (List (Fin d))) :
    (malTsevFrameRowPairsProgram d).run rows =
      rows.flatMap fun first => rows.map fun second => (first, second) := by
  simp [malTsevFrameRowPairsProgram]

/-- Test exactly the prefix condition on one physical candidate. -/
noncomputable def malTsevFrameCoPrefixPredicate (d : ℕ) :
    Program (ℕ × (List (Fin d) × List (Fin d))) Bool
      (Record d) boolBitEncoding :=
  equalFramedPrefixes (D d)

/-- The predicate decides whether the two rows agree on the given prefix length. -/
@[simp] theorem malTsevFrameCoPrefixPredicate_run
    (d : ℕ) (record : ℕ ×
      (List (Fin d) × List (Fin d))) :
    (malTsevFrameCoPrefixPredicate d).run record =
      (record.2.1.take record.1 == record.2.2.take record.1) := by
  exact equalFramedPrefixes_run (D d) record.1
    record.2.1 record.2.2

/-- Print all co-prefix records from actual marker and frame-row
lists, with standard-TM2 polynomial time on every encoded input. -/
noncomputable def malTsevFrameCoPrefixProgram (d : ℕ) :
    Program
      (List Unit × List (List (Fin d)))
      (List (ℕ × (List (Fin d) × List (Fin d))))
      (prodBitEncoding Markers (Rows d))
      (listBitEncoding (Record d)) := by
  let markers : Program _ _
      (prodBitEncoding Markers (Rows d)) Markers :=
    projectFirst Markers (Rows d)
  let rows : Program _ _
      (prodBitEncoding Markers (Rows d)) (Rows d) :=
    projectSecond Markers (Rows d)
  let indices := malTsevFrameCoordinateIndicesProgram.comp markers
  let pairs := (malTsevFrameRowPairsProgram d).comp rows
  let candidates :=
    (cartesianFramedList natBitEncoding (Pair d)).comp
      (indices.fanout pairs)
  exact (filterFramedList
    (malTsevFrameCoPrefixPredicate d)).comp candidates

/-- The program computes the co-prefix records of the frame rows. -/
@[simp] theorem malTsevFrameCoPrefixProgram_run
    (d : ℕ) (markers : List Unit)
    (rows : List (List (Fin d))) :
    (malTsevFrameCoPrefixProgram d).run (markers, rows) =
      malTsevFrameCoPrefixRecords markers.length rows := by
  have hp : (malTsevFrameCoPrefixPredicate d).run =
      fun record =>
        (record.2.1.take record.1 == record.2.2.take record.1) := by
    funext record
    exact malTsevFrameCoPrefixPredicate_run d record
  simp [malTsevFrameCoPrefixProgram,
    malTsevFrameCoPrefixRecords, List.flatMap_def,
    Function.comp_def, hp]

/-- Every output record is an actual ordered pair of supplied rows
at a physical coordinate, and the two rows share that prefix. -/
theorem mem_malTsevFrameCoPrefixRecords_iff
    {d n : ℕ} {rows : List (List (Fin d))}
    {index : ℕ} {first second : List (Fin d)} :
    (index, (first, second)) ∈
        malTsevFrameCoPrefixRecords n rows ↔
      index < n ∧ first ∈ rows ∧ second ∈ rows ∧
        first.take index = second.take index := by
  simp [malTsevFrameCoPrefixRecords,
    List.mem_flatMap, List.mem_filter, and_assoc]

end SymPlGH.Complexity.Structured
