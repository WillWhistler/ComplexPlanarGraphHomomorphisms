module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurEntry
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.IndexRemovalTwo

/-!
# Physical cyclic Schur row at a fixed prime power

Given a selected pivot position, its canonical residue and physical
row, and one target row, this standard-TM2 program reads exactly the
source entries needed by the cyclic Schur formula. It removes the
pivot column and prints the orthogonal remainder row in order.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_presentedQuadraticPrimePowerSchurRow := natBitEncoding
abbrev PresentedQuadraticPrimePowerSchurRow.NL := listBitEncoding N_presentedQuadraticPrimePowerSchurRow
open PresentedQuadraticPrimePowerSchurRow
abbrev PresentedQuadraticPrimePowerSchurRow.Indexed := prodBitEncoding N_presentedQuadraticPrimePowerSchurRow N_presentedQuadraticPrimePowerSchurRow
abbrev PresentedQuadraticPrimePowerSchurRow.IndexedList := listBitEncoding Indexed
abbrev PresentedQuadraticPrimePowerSchurRow.Control := prodBitEncoding N_presentedQuadraticPrimePowerSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL)
abbrev PresentedQuadraticPrimePowerSchurRow.RowInput := prodBitEncoding Control NL
abbrev ColumnControl := prodBitEncoding N_presentedQuadraticPrimePowerSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL)
abbrev ColumnInput := prodBitEncoding ColumnControl Indexed
abbrev PresentedQuadraticPrimePowerSchurRow.MatrixWord := List (List ℕ)
abbrev PresentedQuadraticPrimePowerSchurRow.MatrixEncoding := listBitEncoding NL
abbrev PresentedQuadraticPrimePowerSchurRow.MatrixInput := prodBitEncoding N_presentedQuadraticPrimePowerSchurRow MatrixEncoding
abbrev PresentedQuadraticPrimePowerSchurRow.IndexedRow := prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL
abbrev IndexedRows := listBitEncoding IndexedRow
abbrev MatrixRowInput := prodBitEncoding Control IndexedRow
abbrev DenseRowEncoding := prodBitEncoding NL N_presentedQuadraticPrimePowerSchurRow
abbrev DenseRowsEncoding := listBitEncoding DenseRowEncoding
abbrev PresentedQuadraticPrimePowerSchurRow.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding DenseRowsEncoding
abbrev DenseInput := prodBitEncoding N_presentedQuadraticPrimePowerSchurRow DenseEncoding

/-- Canonical square raw Gram rows at a fixed modulus. -/
def PrimePowerSquareGramWord
    (modulus width : ℕ) (rows : MatrixWord) : Prop :=
  rows.length = width ∧
    ∀ row ∈ rows,
      row.length = width ∧ ∀ entry ∈ row, entry < modulus

/-- Every entry in a physical indexed enumeration comes from its
actual zero-based source position. -/
private theorem mem_indexed_list
    {α : Type*} (entries : List α) (position : ℕ × α)
    (hmem : position ∈
      entries.mapIdx (fun index entry => (index, entry))) :
    ∃ (index : ℕ) (hindex : index < entries.length),
      position = (index, entries[index]) := by
  rw [List.mapIdx_eq_ofFn, List.mem_ofFn] at hmem
  obtain ⟨index, hindex⟩ := hmem
  exact ⟨index.val, index.isLt, hindex.symm⟩

private theorem canonical_row_getD_lt
    (modulus : ℕ) (row : List ℕ)
    (hentries : ∀ entry ∈ row, entry < modulus)
    (index : ℕ) (hindex : index < row.length) :
    row[index]?.getD 0 < modulus := by
  rw [List.getElem?_eq_getElem hindex]
  exact hentries row[index] (List.getElem_mem hindex)

/-- One indexed column input is changed by the
fixed-modulus entry lookup. -/
noncomputable def primePowerSchurColumnProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × (ℕ × List ℕ)) × (ℕ × ℕ))
      ℕ ColumnInput N_presentedQuadraticPrimePowerSchurRow := by
  let control : Program _ (ℕ × (ℕ × List ℕ))
      ColumnInput ColumnControl :=
    projectFirst ColumnControl Indexed
  let b : Program _ ℕ ColumnInput N_presentedQuadraticPrimePowerSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL)).comp control
  let remainder : Program _ (ℕ × List ℕ)
      ColumnInput (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL) :=
    (projectSecond N_presentedQuadraticPrimePowerSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL)).comp control
  let c : Program _ ℕ ColumnInput N_presentedQuadraticPrimePowerSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerSchurRow NL).comp remainder
  let pivotRow : Program _ (List ℕ) ColumnInput NL :=
    (projectSecond N_presentedQuadraticPrimePowerSchurRow NL).comp remainder
  let entry : Program _ (ℕ × ℕ) ColumnInput Indexed :=
    projectSecond ColumnControl Indexed
  let column : Program _ ℕ ColumnInput N_presentedQuadraticPrimePowerSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerSchurRow N_presentedQuadraticPrimePowerSchurRow).comp entry
  let d : Program _ ℕ ColumnInput N_presentedQuadraticPrimePowerSchurRow :=
    (projectSecond N_presentedQuadraticPrimePowerSchurRow N_presentedQuadraticPrimePowerSchurRow).comp entry
  let e : Program _ ℕ ColumnInput N_presentedQuadraticPrimePowerSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerSchurRow 0).comp
      (column.fanout pivotRow)
  exact (primePowerSchurEntryProgram p a hp ha).comp
    (b.fanout (c.fanout (e.fanout d)))

/-- The Schur column program computes one entry of the Schur complement. -/
@[simp] theorem primePowerSchurColumnProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c : ℕ) (pivotRow : List ℕ)
    (column d : ℕ) :
    (primePowerSchurColumnProgram p a hp ha).run
        ((b, (c, pivotRow)), (column, d)) =
      (primePowerSchurEntryProgram p a hp ha).run
        (b, (c, (pivotRow[column]?.getD 0, d))) := by
  simp [primePowerSchurColumnProgram]

/-- Paid cyclic Schur update of one complete target row. The input
control carries the selected physical pivot position, pivot residue,
and pivot row; the target row pays for the scan and output. -/
noncomputable def primePowerSchurRowProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × (ℕ × List ℕ)) × List ℕ)
      (List ℕ) RowInput NL := by
  let control : Program _ (ℕ × (ℕ × List ℕ))
      RowInput Control :=
    projectFirst Control NL
  let pivot : Program _ ℕ RowInput N_presentedQuadraticPrimePowerSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL)).comp control
  let bAndPivotRow : Program _ (ℕ × List ℕ)
      RowInput (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL) :=
    (projectSecond N_presentedQuadraticPrimePowerSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerSchurRow NL)).comp control
  let b : Program _ ℕ RowInput N_presentedQuadraticPrimePowerSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerSchurRow NL).comp bAndPivotRow
  let pivotRow : Program _ (List ℕ) RowInput NL :=
    (projectSecond N_presentedQuadraticPrimePowerSchurRow NL).comp bAndPivotRow
  let targetRow : Program _ (List ℕ) RowInput NL :=
    projectSecond Control NL
  let c : Program _ ℕ RowInput N_presentedQuadraticPrimePowerSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerSchurRow 0).comp
      (pivot.fanout targetRow)
  let indexed : Program _ (List (ℕ × ℕ))
      RowInput IndexedList :=
    (enumerateFramedList N_presentedQuadraticPrimePowerSchurRow).comp targetRow
  let columnControl : Program _ (ℕ × (ℕ × List ℕ))
      RowInput ColumnControl :=
    b.fanout (c.fanout pivotRow)
  let changed : Program _ (List ℕ) RowInput NL :=
    (retainedWordRow
      (primePowerSchurColumnProgram p a hp ha)).comp
        (columnControl.fanout indexed)
  exact (eraseFramedList N_presentedQuadraticPrimePowerSchurRow).comp (pivot.fanout changed)

/-- The Schur row program computes one row of the Schur complement. -/
@[simp] theorem primePowerSchurRowProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot b : ℕ) (pivotRow targetRow : List ℕ) :
    (primePowerSchurRowProgram p a hp ha).run
        ((pivot, (b, pivotRow)), targetRow) =
      ((targetRow.mapIdx fun column d => (column, d)).map fun entry =>
            (primePowerSchurEntryProgram p a hp ha).run
              (b, (targetRow[pivot]?.getD 0,
                (pivotRow[entry.1]?.getD 0, entry.2)))).eraseIdx pivot := by
  simp [primePowerSchurRowProgram]
  have hvalue (entry : ℕ × ℕ) :
      (primePowerSchurColumnProgram p a hp ha).run
          ((b, (targetRow[pivot]?.getD 0, pivotRow)), entry) =
        (primePowerSchurEntryProgram p a hp ha).run
          (b, (targetRow[pivot]?.getD 0,
            (pivotRow[entry.1]?.getD 0, entry.2))) := by
    rcases entry with ⟨column, d⟩
    exact primePowerSchurColumnProgram_run
      p a hp ha b (targetRow[pivot]?.getD 0)
      pivotRow column d
  simp only [hvalue]

/-- One physically present pivot column is deleted from the printed
row, independently of the modular arithmetic values. -/
theorem primePowerSchurRowProgram_length
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot b : ℕ) (pivotRow targetRow : List ℕ)
    (hpivot : pivot < targetRow.length) :
    ((primePowerSchurRowProgram p a hp ha).run
        ((pivot, (b, pivotRow)), targetRow)).length =
      targetRow.length - 1 := by
  rw [primePowerSchurRowProgram_run,
    List.length_eraseIdx_of_lt]
  · simp
  · simpa using hpivot

/-- Apply the paid single-row update to an enumerated target row. -/
noncomputable def primePowerSchurIndexedRowProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × (ℕ × List ℕ)) × (ℕ × List ℕ))
      (List ℕ) MatrixRowInput NL := by
  let control : Program _ (ℕ × (ℕ × List ℕ))
      MatrixRowInput Control :=
    projectFirst Control IndexedRow
  let entry : Program _ (ℕ × List ℕ)
      MatrixRowInput IndexedRow :=
    projectSecond Control IndexedRow
  let row : Program _ (List ℕ) MatrixRowInput NL :=
    (projectSecond N_presentedQuadraticPrimePowerSchurRow NL).comp entry
  exact (primePowerSchurRowProgram p a hp ha).comp
    (control.fanout row)

/-- The indexed Schur row program computes the Schur row of an indexed row. -/
@[simp] theorem primePowerSchurIndexedRowProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot b : ℕ) (pivotRow : List ℕ)
    (row : ℕ) (entries : List ℕ) :
    (primePowerSchurIndexedRowProgram p a hp ha).run
        ((pivot, (b, pivotRow)), (row, entries)) =
      (primePowerSchurRowProgram p a hp ha).run
        ((pivot, (b, pivotRow)), entries) := by
  simp [primePowerSchurIndexedRowProgram]

/-- Complete cyclic-pivot Schur update of a physically framed square
numeric Gram word. The program reads the selected pivot row and
coefficient, removes that row and column, and prints every remaining
row by the checked fixed-modulus entry client. It is total on malformed
words; exact Gram interpretation assumes canonical square input. -/
noncomputable def primePowerSchurMatrixProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (ℕ × MatrixWord) MatrixWord
      MatrixInput MatrixEncoding := by
  let pivot : Program _ ℕ MatrixInput N_presentedQuadraticPrimePowerSchurRow :=
    projectFirst N_presentedQuadraticPrimePowerSchurRow MatrixEncoding
  let rows : Program _ MatrixWord MatrixInput MatrixEncoding :=
    projectSecond N_presentedQuadraticPrimePowerSchurRow MatrixEncoding
  let pivotRow : Program _ (List ℕ) MatrixInput NL :=
    (selectFramedListGetD NL []).comp
      (pivot.fanout rows)
  let b : Program _ ℕ MatrixInput N_presentedQuadraticPrimePowerSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerSchurRow 0).comp
      (pivot.fanout pivotRow)
  let indexed : Program _ (List (ℕ × List ℕ))
      MatrixInput IndexedRows :=
    (enumerateFramedList NL).comp rows
  let control : Program _ (ℕ × (ℕ × List ℕ))
      MatrixInput Control :=
    pivot.fanout (b.fanout pivotRow)
  let changed : Program _ MatrixWord MatrixInput MatrixEncoding :=
    (retainedWordRow
      (primePowerSchurIndexedRowProgram p a hp ha)).comp
        (control.fanout indexed)
  exact (eraseFramedList NL).comp (pivot.fanout changed)

/-- The Schur matrix program computes the Schur complement of the rows. -/
@[simp] theorem primePowerSchurMatrixProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : ℕ) (rows : MatrixWord) :
    (primePowerSchurMatrixProgram p a hp ha).run
        (pivot, rows) =
      ((rows.mapIdx fun row entries => (row, entries)).map fun entry =>
            (primePowerSchurRowProgram p a hp ha).run
              ((pivot,
                (rows[pivot]?.getD [])[pivot]?.getD 0,
                rows[pivot]?.getD []), entry.2)).eraseIdx pivot := by
  simp [primePowerSchurMatrixProgram]
  have hrow (entry : ℕ × List ℕ) :
      (primePowerSchurIndexedRowProgram p a hp ha).run
          ((pivot,
            ((rows[pivot]?.getD [])[pivot]?.getD 0,
              rows[pivot]?.getD [])), entry) =
        (primePowerSchurRowProgram p a hp ha).run
          ((pivot,
            ((rows[pivot]?.getD [])[pivot]?.getD 0,
              rows[pivot]?.getD [])), entry.2) := by
    rcases entry with ⟨row, entries⟩
    exact primePowerSchurIndexedRowProgram_run
      p a hp ha pivot
      ((rows[pivot]?.getD [])[pivot]?.getD 0)
      (rows[pivot]?.getD []) row entries
  simp only [hrow]
  simp

/-- The paid matrix writer deletes exactly one physical row. -/
theorem primePowerSchurMatrixProgram_length
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : ℕ) (rows : MatrixWord)
    (hpivot : pivot < rows.length) :
    ((primePowerSchurMatrixProgram p a hp ha).run
        (pivot, rows)).length = rows.length - 1 := by
  rw [primePowerSchurMatrixProgram_run,
    List.length_eraseIdx_of_lt]
  · simp
  · simpa using hpivot

/-- On canonical square rows, the full paid program applies the
exact `ZMod (p^a)` Schur entry to each surviving physical row and
column. The source-paid erases delete precisely the selected positions. -/
theorem primePowerSchurMatrixProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width pivot : ℕ) (rows : MatrixWord)
    (hcanonical : PrimePowerSquareGramWord (p ^ a) width rows)
    (hpivot : pivot < width) :
    (primePowerSchurMatrixProgram p a hp ha).run
        (pivot, rows) =
      ((rows.mapIdx fun row entries => (row, entries)).map
          fun rowEntry =>
            ((rowEntry.2.mapIdx fun column value =>
                (column, value)).map fun entry =>
                  primePowerSchurEntryValue p a hp ha
                    ((rows[pivot]?.getD [])[pivot]?.getD 0)
                    (rowEntry.2[pivot]?.getD 0)
                    ((rows[pivot]?.getD [])[entry.1]?.getD 0)
                    entry.2).eraseIdx pivot).eraseIdx pivot := by
  rw [primePowerSchurMatrixProgram_run]
  apply congrArg (fun output : MatrixWord => output.eraseIdx pivot)
  apply List.map_congr_left
  intro rowEntry hrowEntry
  obtain ⟨rowIndex, hrowIndex, hrowEq⟩ :=
    mem_indexed_list rows rowEntry hrowEntry
  subst rowEntry
  have hrowData := hcanonical.2 rows[rowIndex]
    (List.getElem_mem hrowIndex)
  have hrowWidth : rows[rowIndex].length = width := hrowData.1
  have hrowBounds := hrowData.2
  have hpivotRows : pivot < rows.length := by
    rw [hcanonical.1]
    exact hpivot
  have hpivotData := hcanonical.2 rows[pivot]
    (List.getElem_mem hpivotRows)
  have hpivotWidth : rows[pivot].length = width := hpivotData.1
  have hpivotBounds := hpivotData.2
  rw [primePowerSchurRowProgram_run]
  apply congrArg (fun output : List ℕ => output.eraseIdx pivot)
  apply List.map_congr_left
  intro entry hentry
  obtain ⟨column, hcolumn, hentryEq⟩ :=
    mem_indexed_list rows[rowIndex] entry hentry
  subst entry
  have hcolumnWidth : column < width := by
    rw [← hrowWidth]
    exact hcolumn
  have hcolumnPivot : column < rows[pivot].length := by
    rw [hpivotWidth]
    exact hcolumnWidth
  have hpivotRow :
      rows[pivot]?.getD [] = rows[pivot] := by
    rw [List.getElem?_eq_getElem hpivotRows]
    rfl
  have hb : ((rows[pivot]?.getD [])[pivot]?.getD 0) <
      p ^ a := by
    rw [hpivotRow]
    exact canonical_row_getD_lt (p ^ a) rows[pivot]
      hpivotBounds pivot (by omega)
  have hc : (rows[rowIndex][pivot]?.getD 0) < p ^ a :=
    canonical_row_getD_lt (p ^ a) rows[rowIndex]
      hrowBounds pivot (by omega)
  have he : ((rows[pivot]?.getD [])[column]?.getD 0) <
      p ^ a := by
    rw [hpivotRow]
    exact canonical_row_getD_lt (p ^ a) rows[pivot]
      hpivotBounds column hcolumnPivot
  have hd : rows[rowIndex][column] < p ^ a :=
    hrowBounds rows[rowIndex][column]
      (List.getElem_mem hcolumn)
  simpa [hpivotRow, List.getElem?_eq_getElem hcolumn] using
    primePowerSchurEntryProgram_canonical
      p a hp ha
      ((rows[pivot]?.getD [])[pivot]?.getD 0)
      (rows[rowIndex][pivot]?.getD 0)
      ((rows[pivot]?.getD [])[column]?.getD 0)
      rows[rowIndex][column]
      hb hc he hd

/-- A successful cyclic update of a canonical square Gram word prints
another canonical square word with one fewer coordinate. This is the
physical shape and residue invariant for a capped pivot fold. -/
theorem primePowerSchurMatrixProgram_square
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width pivot : ℕ) (rows : MatrixWord)
    (hcanonical : PrimePowerSquareGramWord (p ^ a) width rows)
    (hpivot : pivot < width) :
    PrimePowerSquareGramWord (p ^ a) (width - 1)
      ((primePowerSchurMatrixProgram p a hp ha).run
        (pivot, rows)) := by
  constructor
  · rw [primePowerSchurMatrixProgram_length p a hp ha]
    · exact hcanonical.1 ▸ rfl
    · simpa [hcanonical.1] using hpivot
  · intro outputRow houtputRow
    constructor
    · rw [primePowerSchurMatrixProgram_run] at houtputRow
      have hsource := List.eraseIdx_subset houtputRow
      obtain ⟨rowEntry, hrowEntry, hrowEq⟩ :=
        List.mem_map.mp hsource
      subst outputRow
      obtain ⟨rowIndex, hrowIndex, hentry⟩ :=
        mem_indexed_list rows rowEntry hrowEntry
      subst rowEntry
      have hrowWidth := (hcanonical.2 rows[rowIndex]
        (List.getElem_mem hrowIndex)).1
      rw [primePowerSchurRowProgram_length]
      · exact hrowWidth ▸ rfl
      · simpa [hrowWidth] using hpivot
    · intro value hvalue
      rw [primePowerSchurMatrixProgram_canonical
        p a hp ha width pivot rows hcanonical hpivot] at houtputRow
      have hsource := List.eraseIdx_subset houtputRow
      obtain ⟨rowEntry, _, hrowEq⟩ :=
        List.mem_map.mp hsource
      subst outputRow
      have hentry := List.eraseIdx_subset hvalue
      obtain ⟨entry, _, hvalueEq⟩ :=
        List.mem_map.mp hentry
      subst value
      exact primePowerSchurEntryValue_lt p a hp ha
        ((rows[pivot]?.getD [])[pivot]?.getD 0)
        (rowEntry.2[pivot]?.getD 0)
        ((rows[pivot]?.getD [])[entry.1]?.getD 0)
        entry.2

/-- Read the coefficient matrix from the official dense Smith-style
Gram word and run the complete paid cyclic Schur update. The retained
right-hand sides do not enter a quadratic Gram calculation. -/
noncomputable def primePowerSchurDenseGramProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program (ℕ × DenseSystemWord) MatrixWord
      DenseInput MatrixEncoding := by
  let pivot : Program _ ℕ DenseInput N_presentedQuadraticPrimePowerSchurRow :=
    projectFirst N_presentedQuadraticPrimePowerSchurRow DenseEncoding
  let system : Program _ DenseSystemWord DenseInput
      DenseEncoding :=
    projectSecond N_presentedQuadraticPrimePowerSchurRow DenseEncoding
  let physicalRows : Program _ (List (List ℕ × ℕ))
      DenseInput DenseRowsEncoding :=
    (projectSecond unaryNatBitEncoding DenseRowsEncoding).comp
      system
  let gramRows : Program _ MatrixWord
      DenseInput MatrixEncoding :=
    (mapFramedList (projectFirst NL N_presentedQuadraticPrimePowerSchurRow)).comp physicalRows
  exact (primePowerSchurMatrixProgram p a hp ha).comp
    (pivot.fanout gramRows)

/-- The dense Gram Schur program computes the Schur complement of a dense Gram system. -/
@[simp] theorem primePowerSchurDenseGramProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (pivot : ℕ) (system : DenseSystemWord) :
    (primePowerSchurDenseGramProgram p a hp ha).run
        (pivot, system) =
      (primePowerSchurMatrixProgram p a hp ha).run
        (pivot, system.2.map Prod.fst) := by
  have hproj : (projectFirst NL N_presentedQuadraticPrimePowerSchurRow).run =
      (Prod.fst : List ℕ × ℕ → List ℕ) := rfl
  simp [primePowerSchurDenseGramProgram, hproj]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
