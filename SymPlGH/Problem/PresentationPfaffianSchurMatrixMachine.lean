module

public import SymPlGH.Problem.PresentationPfaffianSchurEntryMachine
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Algorithm.Pfaffian.PivotClearClosedForm

/-!
# One complete fixed-field Pfaffian Schur matrix update

The first two matrix indices are the current pivot block. The program
discards those physical row and column frames and fills every remaining
entry using the certified skew Schur-entry client. It is total on
malformed nested lists; the map's row and column lengths follow the
physical input frames. A later elimination fold needs a uniform bound on
the bit size of these repeated Schur matrices.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PresentationPfaffianSchurMatrixMachine.N := natBitEncoding
open PresentationPfaffianSchurMatrixMachine
private abbrev pairN := prodBitEncoding N N

/-- One total Schur update of a nested numeric field matrix. -/
def presentationNumericPfaffianSchurMatrix
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) : List (List P.K) :=
  (matrix.drop 2).mapIdx fun row rowValues =>
    (rowValues.drop 2).mapIdx fun column _ =>
      presentationNumericPfaffianSchurEntry P matrix
        row column

/-- Route a retained matrix and row index, together with an indexed
column entry, to the Schur-entry client. -/
noncomputable def presentationNumericSchurIndexedEntryProgram
    {d : ℕ} (P : Presentation d) :
    Program ((List (List P.K) × ℕ) × (ℕ × P.K)) P.K
      (prodBitEncoding
        (prodBitEncoding
          (presentationNumericMatrixEncoding P) N)
        (prodBitEncoding N P.bitEncoding))
      P.bitEncoding := by
  let contextEncoding :=
    prodBitEncoding (presentationNumericMatrixEncoding P) N
  let indexedEncoding := prodBitEncoding N P.bitEncoding
  let inputEncoding :=
    prodBitEncoding contextEncoding indexedEncoding
  let context : Program _ _ inputEncoding contextEncoding :=
    projectFirst contextEncoding indexedEncoding
  let indexed : Program _ _ inputEncoding indexedEncoding :=
    projectSecond contextEncoding indexedEncoding
  let matrix : Program _ _ inputEncoding
      (presentationNumericMatrixEncoding P) :=
    (projectFirst (presentationNumericMatrixEncoding P) N).comp
      context
  let row : Program _ _ inputEncoding N :=
    (projectSecond (presentationNumericMatrixEncoding P) N).comp
      context
  let column : Program _ _ inputEncoding N :=
    (projectFirst N P.bitEncoding).comp indexed
  exact (presentationNumericPfaffianSchurEntryProgram P).comp
    (matrix.fanout (row.fanout column))

/-- Running `presentationNumericSchurIndexedEntryProgram` on `((matrix, row), (column, value))`
    returns `presentationNumericPfaffianSchurEntry P matrix row column`. -/
@[simp] theorem presentationNumericSchurIndexedEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K))
    (row column : ℕ) (value : P.K) :
    (presentationNumericSchurIndexedEntryProgram P).run
      ((matrix, row), (column, value)) =
      presentationNumericPfaffianSchurEntry P matrix
        row column := by
  simp [presentationNumericSchurIndexedEntryProgram]

/-- Fill a retained current row, using its physical tail columns to
control the output width. -/
noncomputable def presentationNumericSchurIndexedRowProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (List P.K) × (ℕ × List P.K))
      (List P.K)
      (prodBitEncoding
        (presentationNumericMatrixEncoding P)
        (prodBitEncoding N
          (listBitEncoding P.bitEncoding)))
      (listBitEncoding P.bitEncoding) := by
  let rowEncoding := listBitEncoding P.bitEncoding
  let indexedEncoding := prodBitEncoding N rowEncoding
  let inputEncoding :=
    prodBitEncoding
      (presentationNumericMatrixEncoding P)
      indexedEncoding
  let matrix : Program _ _ inputEncoding
      (presentationNumericMatrixEncoding P) :=
    projectFirst (presentationNumericMatrixEncoding P)
      indexedEncoding
  let indexed : Program _ _ inputEncoding indexedEncoding :=
    projectSecond (presentationNumericMatrixEncoding P)
      indexedEncoding
  let row : Program _ _ inputEncoding N :=
    (projectFirst N rowEncoding).comp indexed
  let rowValues : Program _ _ inputEncoding rowEncoding :=
    (projectSecond N rowEncoding).comp indexed
  let tailColumns : Program _ _ inputEncoding rowEncoding :=
    (dropPrefixFramedList P.bitEncoding 2).comp
      rowValues
  let indexedColumns : Program _ _ inputEncoding
      (listBitEncoding
        (prodBitEncoding N P.bitEncoding)) :=
    (enumerateFramedList P.bitEncoding).comp
      tailColumns
  exact (retainedWordRow
    (presentationNumericSchurIndexedEntryProgram P)).comp
      ((matrix.fanout row).fanout indexedColumns)

/-- Running `presentationNumericSchurIndexedRowProgram` on `(matrix, (row, rowValues))` returns
    `(rowValues.drop 2).mapIdx fun column _ => presentationNumericPfaffianSchurEntry P matrix row
    column`. -/
theorem presentationNumericSchurIndexedRowProgram_run
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K))
    (row : ℕ) (rowValues : List P.K) :
    (presentationNumericSchurIndexedRowProgram P).run
        (matrix, (row, rowValues)) =
      (rowValues.drop 2).mapIdx fun column _ =>
        presentationNumericPfaffianSchurEntry P matrix
          row column := by
  simp only [presentationNumericSchurIndexedRowProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run,
    enumerateFramedList_run,
    dropPrefixFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  apply congrArg List.ofFn
  funext column
  exact presentationNumericSchurIndexedEntryProgram_run
    P matrix row column.val _

/-- Standard TM2 program for one whole skew Schur-matrix update. -/
noncomputable def presentationNumericPfaffianSchurMatrixProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (List P.K)) (List (List P.K))
      (presentationNumericMatrixEncoding P)
      (presentationNumericMatrixEncoding P) := by
  let rowEncoding := listBitEncoding P.bitEncoding
  let tailRows :=
    dropPrefixFramedList rowEncoding 2
  let indexedRows :=
    (enumerateFramedList rowEncoding).comp tailRows
  exact (retainedWordRow
    (presentationNumericSchurIndexedRowProgram P)).comp
      ((Program.identity
        (presentationNumericMatrixEncoding P)).fanout
          indexedRows)

/-- Running `presentationNumericPfaffianSchurMatrixProgram` on `matrix` returns
    `presentationNumericPfaffianSchurMatrix P matrix`. -/
@[simp] theorem presentationNumericPfaffianSchurMatrixProgram_run
    {d : ℕ} (P : Presentation d)
    (matrix : List (List P.K)) :
    (presentationNumericPfaffianSchurMatrixProgram P).run
        matrix =
      presentationNumericPfaffianSchurMatrix P matrix := by
  simp only [presentationNumericPfaffianSchurMatrixProgram,
    presentationNumericPfaffianSchurMatrix,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    enumerateFramedList_run,
    dropPrefixFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  apply congrArg List.ofFn
  funext row
  exact presentationNumericSchurIndexedRowProgram_run
    P matrix row.val _

/-- On an even-order skew matrix, the complete numeric Schur update is
the row/column enumeration of the exact `pivotClear` tail matrix. -/
theorem presentationNumericPfaffianSchurMatrix_eq_pivotClear
    {d : ℕ} (P : Presentation d)
    {m : ℕ}
    (matrix : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    presentationNumericPfaffianSchurMatrix P
        (presentationMatrixRows matrix) =
      presentationMatrixRows
        (fun i j : Fin (2 * m) =>
          (pivotClear matrix)
            (tailIndex m i) (tailIndex m j)) := by
  apply List.ext_getElem
  · simp [presentationNumericPfaffianSchurMatrix,
      presentationMatrixRows]
  · intro row hleft hright
    apply List.ext_getElem
    · simp [presentationNumericPfaffianSchurMatrix,
        presentationMatrixRows]
    · intro column hleftColumn hrightColumn
      simp [presentationNumericPfaffianSchurMatrix,
        presentationMatrixRows,
        List.getElem_mapIdx]
      have hr : row < 2 * m := by
        simpa [presentationMatrixRows] using hright
      have hc : column < 2 * m := by
        simpa [presentationMatrixRows] using hrightColumn
      let i : Fin (2 * m) := ⟨row, hr⟩
      let j : Fin (2 * m) := ⟨column, hc⟩
      convert presentationNumericPfaffianSchurEntry_eq_pivotClear
          P matrix hskew i j using 1
      simp only [i, j, presentationMatrixRows, List.ofFn_succ,
        Fin.succ_zero_eq_one]
      rfl

end SymPlGH.Problem
