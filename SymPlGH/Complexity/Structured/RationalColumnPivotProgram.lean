module

public import SymPlGH.Complexity.Structured.RationalFirstNonzeroProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Source-paid pivot search in one rational matrix column

The physical matrix row frames pay for a column scan. A supplied
start row discards a prefix by scanning those same frames; the
first nonzero rational entry in the suffix gives a pivot row.
When no entry is found, the output is the matrix row count for a
valid start index.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalColumnPivotProgram.Q := ratBitEncoding
open RationalColumnPivotProgram
abbrev RationalColumnPivotProgram.QL := listBitEncoding Q
abbrev RationalColumnPivotProgram.QLL := listBitEncoding QL
abbrev RationalColumnPivotProgram.N := natBitEncoding
abbrev RationalColumnPivotProgram.Control := prodBitEncoding N N
abbrev RationalColumnPivotProgram.Input := prodBitEncoding Control QLL

/-- Read a fixed numeric column from every physical row; missing
coordinates contribute zero. -/
noncomputable def rationalMatrixColumnProgram :
    Program (ℕ × List (List ℚ)) (List ℚ)
      (prodBitEncoding N QLL) QL :=
  retainedWordRow (selectFramedListGetD Q 0)

/-- The program extracts a column of the matrix, reading missing entries as zero. -/
@[simp] theorem rationalMatrixColumnProgram_run
    (column : ℕ) (rows : List (List ℚ)) :
    rationalMatrixColumnProgram.run (column, rows) =
      rows.map fun row => row[column]?.getD 0 := rfl

/-- Return the first nonzero row at or after `start`. For a valid
start, absence is represented by `rows.length`. -/
noncomputable def rationalColumnPivotProgram :
    Program ((ℕ × ℕ) × List (List ℚ)) ℕ Input N := by
  let control := projectFirst Control QLL
  let rows := projectSecond Control QLL
  let column := (projectFirst N N).comp control
  let start := (projectSecond N N).comp control
  let values := rationalMatrixColumnProgram.comp
    (column.fanout rows)
  let suffix := (dropVariableFramedList Q).comp
    (start.fanout values)
  let relative := rationalFirstNonzeroProgram.comp suffix
  exact add.comp (start.fanout relative)

/-- The program returns the first row at or after the start whose entry in the column is nonzero,
    or the row count if there is none. -/
@[simp] theorem rationalColumnPivotProgram_run
    (column start : ℕ) (rows : List (List ℚ)) :
    rationalColumnPivotProgram.run
        ((column, start), rows) =
      start +
        (((rows.map fun row => row[column]?.getD 0).drop start).map
          (fun value => decide (value ≠ 0))).idxOf true := by
  simp [rationalColumnPivotProgram]

/-- For a start within the matrix, the pivot search returns at most the row count. -/
theorem rationalColumnPivotProgram_le_rowCount
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start ≤ rows.length) :
    rationalColumnPivotProgram.run
        ((column, start), rows) ≤ rows.length := by
  rw [rationalColumnPivotProgram_run]
  have hindex :
      List.idxOf true
        (((rows.map fun row => row[column]?.getD 0).drop start).map
          (fun value => decide (value ≠ 0))) ≤
      (((rows.map fun row => row[column]?.getD 0).drop start).map
          (fun value => decide (value ≠ 0))).length :=
    List.idxOf_le_length
  simp only [List.length_map, List.length_drop] at hindex
  omega

/-- For a valid start, the row-count sentinel occurs exactly when
every scanned column entry is zero. -/
theorem rationalColumnPivotProgram_eq_rowCount_iff
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start ≤ rows.length) :
    rationalColumnPivotProgram.run
        ((column, start), rows) = rows.length ↔
      ∀ value ∈
        (rows.map fun row => row[column]?.getD 0).drop start,
        value = 0 := by
  have hlength :
      ((rows.map fun row => row[column]?.getD 0).drop start).length =
        rows.length - start := by simp
  rw [rationalColumnPivotProgram_run]
  have hnone := rationalFirstNonzeroProgram_eq_length_iff
    ((rows.map fun row => row[column]?.getD 0).drop start)
  rw [rationalFirstNonzeroProgram_run] at hnone
  constructor
  · intro h
    apply hnone.mp
    rw [hlength]
    omega
  · intro h
    have hidx := hnone.mpr h
    rw [hlength] at hidx
    omega

/-- A pivot below the row-count sentinel points to a nonzero entry
in the physically scanned column suffix. -/
theorem rationalColumnPivotProgram_found_nonzero
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start ≤ rows.length)
    (hfound : rationalColumnPivotProgram.run
      ((column, start), rows) < rows.length) :
    rationalRowCoordinate
        ((rows.map fun row => row[column]?.getD 0).drop start)
        (rationalColumnPivotProgram.run
          ((column, start), rows) - start) ≠ 0 := by
  let suffix := (rows.map fun row => row[column]?.getD 0).drop start
  have hrelative :
      rationalFirstNonzeroProgram.run suffix < suffix.length := by
    rw [rationalColumnPivotProgram_run] at hfound
    simp only [suffix, rationalFirstNonzeroProgram_run,
      List.length_drop, List.length_map]
    omega
  have hnonzero :=
    rationalFirstNonzeroProgram_get_nonzero suffix hrelative
  simpa only [rationalColumnPivotProgram_run,
    Nat.add_sub_cancel_left, rationalFirstNonzeroProgram_run,
    rationalRowCoordinate, suffix] using
    hnonzero

end SymPlGH.Complexity.Structured
