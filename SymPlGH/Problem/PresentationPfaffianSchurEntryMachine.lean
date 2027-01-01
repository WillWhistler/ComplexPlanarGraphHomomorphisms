module

public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Algorithm.Pfaffian.PivotClearClosedForm
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# A certified fixed-field Pfaffian Schur entry

One skew pivot removes the first two matrix indices. The residual entry
at tail indices `i,j` is a six-entry rational expression in the current
matrix. This module compiles that expression from the certified
fixed-presentation field programs and relates it to the mathematical
`pivotClear` recurrence. It is one pivot-entry machine; a variable-size
matrix update and a uniform intermediate-size invariant are separate.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PresentationPfaffianSchurEntryMachine.N := natBitEncoding
open PresentationPfaffianSchurEntryMachine
abbrev PresentationPfaffianSchurEntryMachine.pairN := prodBitEncoding N N

/-- A physically framed list of physically framed field rows. -/
noncomputable abbrev presentationNumericMatrixEncoding
    {d : ℕ} (P : Presentation d) :
    BitEncoding (List (List P.K)) :=
  listBitEncoding (listBitEncoding P.bitEncoding)

/-- Total row/column lookup, with zero for a missing field entry. -/
def presentationNumericMatrixEntry
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K))
    (row column : ℕ) : P.K :=
  ((matrix[row]?.getD [])[column]?).getD 0

/-- Certified standard TM2 lookup of one field entry from nested framed
matrix rows. -/
noncomputable def presentationNumericMatrixEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (List P.K) × (ℕ × ℕ)) P.K
      (prodBitEncoding
        (presentationNumericMatrixEncoding P) pairN)
      P.bitEncoding := by
  let matrix : Program _ _ _
      (presentationNumericMatrixEncoding P) :=
    projectFirst (presentationNumericMatrixEncoding P) pairN
  let indices : Program _ _ _ pairN :=
    projectSecond (presentationNumericMatrixEncoding P) pairN
  let row : Program _ _ _ N :=
    (projectFirst N N).comp indices
  let column : Program _ _ _ N :=
    (projectSecond N N).comp indices
  let rowValues : Program _ _ _
      (listBitEncoding P.bitEncoding) :=
    (selectFramedListGetD
      (listBitEncoding P.bitEncoding) []).comp
      (row.fanout matrix)
  exact (selectFramedListGetD P.bitEncoding 0).comp
    (column.fanout rowValues)

/-- Running `presentationNumericMatrixEntryProgram` on `(matrix, (row, column))` returns
    `presentationNumericMatrixEntry P matrix row column`. -/
@[simp] theorem presentationNumericMatrixEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K))
    (row column : ℕ) :
    (presentationNumericMatrixEntryProgram P).run
        (matrix, (row, column)) =
      presentationNumericMatrixEntry P matrix row column := by
  simp [presentationNumericMatrixEntryProgram,
    presentationNumericMatrixEntry,
    presentationNumericMatrixEncoding]

/-- The exact total skew Schur entry at tail indices `(i,j)` after
removing pivot indices `0,1`. Division by zero has Lean's field meaning;
the Pfaffian evaluator invokes the update only after a nonzero pivot. -/
def presentationNumericPfaffianSchurEntry
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K))
    (row column : ℕ) : P.K :=
  let entry := presentationNumericMatrixEntry P matrix
  entry (row + 2) (column + 2) -
    (entry 0 (row + 2) * entry 1 (column + 2) -
      entry 0 (column + 2) * entry 1 (row + 2)) /
      entry 0 1

/-- Standard TM2 client for one residual skew Schur entry over any
fixed algebraic-number presentation. -/
noncomputable def presentationNumericPfaffianSchurEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (List P.K) × (ℕ × ℕ)) P.K
      (prodBitEncoding
        (presentationNumericMatrixEncoding P) pairN)
      P.bitEncoding := by
  let inputEncoding :=
    prodBitEncoding
      (presentationNumericMatrixEncoding P) pairN
  let matrix : Program _ _ inputEncoding
      (presentationNumericMatrixEncoding P) :=
    projectFirst (presentationNumericMatrixEncoding P) pairN
  let indices : Program _ _ inputEncoding pairN :=
    projectSecond (presentationNumericMatrixEncoding P) pairN
  let row : Program _ _ inputEncoding N :=
    (projectFirst N N).comp indices
  let column : Program _ _ inputEncoding N :=
    (projectSecond N N).comp indices
  let two : Program _ _ inputEncoding N :=
    constant inputEncoding N 2
  let rowTail : Program _ _ inputEncoding N :=
    add.comp (row.fanout two)
  let columnTail : Program _ _ inputEncoding N :=
    add.comp (column.fanout two)
  let zero : Program _ _ inputEncoding N :=
    constant inputEncoding N 0
  let one : Program _ _ inputEncoding N :=
    constant inputEncoding N 1
  let entry (i j : Program _ _ inputEncoding N) :
      Program _ _ inputEncoding P.bitEncoding :=
    (presentationNumericMatrixEntryProgram P).comp
      (matrix.fanout (i.fanout j))
  let residual := entry rowTail columnTail
  let firstLeft := entry zero rowTail
  let firstRight := entry one columnTail
  let secondLeft := entry zero columnTail
  let secondRight := entry one rowTail
  let pivot := entry zero one
  let firstTerm := P.multiplicationProgram.comp
    (firstLeft.fanout firstRight)
  let secondTerm := P.multiplicationProgram.comp
    (secondLeft.fanout secondRight)
  let numerator := P.subtractionProgram.comp
    (firstTerm.fanout secondTerm)
  let correction := P.divisionProgram.comp
    (numerator.fanout pivot)
  exact P.subtractionProgram.comp
    (residual.fanout correction)

/-- Running `presentationNumericPfaffianSchurEntryProgram` on `(matrix, (row, column))` returns
    `presentationNumericPfaffianSchurEntry P matrix row column`. -/
@[simp] theorem presentationNumericPfaffianSchurEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K))
    (row column : ℕ) :
    (presentationNumericPfaffianSchurEntryProgram P).run
        (matrix, (row, column)) =
      presentationNumericPfaffianSchurEntry P
        matrix row column := by
  simp [presentationNumericPfaffianSchurEntryProgram,
    presentationNumericPfaffianSchurEntry,
    presentationNumericMatrixEntryProgram_run]

/-- Enumerate a finite square matrix in its ordinary row/column order. -/
def presentationMatrixRows
    {K : Type} {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) K) :
    List (List K) :=
  List.ofFn (fun row : Fin n =>
    List.ofFn (fun column : Fin n =>
      matrix row column))

/-- Reading entry `(i, j)` from the row list of a matrix gives the matrix entry. -/
@[simp] theorem presentationNumericMatrixEntry_matrixRows
    {d : ℕ} (P : Presentation d)
    {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) P.K)
    (row column : Fin n) :
    presentationNumericMatrixEntry P
      (presentationMatrixRows matrix)
      row.val column.val = matrix row column := by
  simp [presentationNumericMatrixEntry,
    presentationMatrixRows]

/-- On a skew matrix, the numeric field expression printed by the TM2
client is precisely the entry produced by the canonical Pfaffian pivot
clear. -/
theorem presentationNumericPfaffianSchurEntry_eq_pivotClear
    {d : ℕ} (P : Presentation d)
    {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (row column : Fin (2 * m)) :
    presentationNumericPfaffianSchurEntry P
        (presentationMatrixRows matrix)
        row.val column.val =
      (pivotClear matrix)
        (tailIndex m row) (tailIndex m column) := by
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  rw [pivotClear_tail_entry_eq matrix hskew row column]
  have hrow : row.val + 2 = (tailIndex m row).val := rfl
  have hcolumn : column.val + 2 =
      (tailIndex m column).val := rfl
  simp only [presentationNumericPfaffianSchurEntry,
    hrow, hcolumn,
    presentationNumericMatrixEntry_matrixRows]
  have hzero (j : Fin (2 * (m + 1))) :
      presentationNumericMatrixEntry P
        (presentationMatrixRows matrix) 0 j.val =
      matrix 0 j := by
    simpa using presentationNumericMatrixEntry_matrixRows
      P matrix (0 : Fin (2 * (m + 1))) j
  have hone (j : Fin (2 * (m + 1))) :
      presentationNumericMatrixEntry P
        (presentationMatrixRows matrix) 1 j.val =
      matrix 1 j := by
    have hn : 1 < 2 * (m + 1) := by omega
    simpa [Fin.val_one, Nat.mod_eq_of_lt hn] using
      presentationNumericMatrixEntry_matrixRows
      P matrix (1 : Fin (2 * (m + 1))) j
  have h01 :
      presentationNumericMatrixEntry P
        (presentationMatrixRows matrix) 0 1 =
      matrix 0 1 := by
    have hn : 1 < 2 * (m + 1) := by omega
    simpa [Fin.val_one, Nat.mod_eq_of_lt hn] using
      presentationNumericMatrixEntry_matrixRows
      P matrix (0 : Fin (2 * (m + 1)))
        (1 : Fin (2 * (m + 1)))
  rw [hzero (tailIndex m row),
    hzero (tailIndex m column),
    hone (tailIndex m row),
    hone (tailIndex m column), h01]

end SymPlGH.Problem
