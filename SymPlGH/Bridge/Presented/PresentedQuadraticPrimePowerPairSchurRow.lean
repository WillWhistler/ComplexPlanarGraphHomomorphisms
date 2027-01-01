module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairSchurEntry
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurRow

/-!
# Physical two-generator Schur Gram row

The selected pair positions and the printed Gram word determine the
eight residues of every two-generator Schur entry. The standard-TM2
programs below read those residues directly, update each surviving
row, then erase the two selected rows and columns in their original
coordinate order. A unit pivot-block determinant is needed for the
orthogonal interpretation, but not for the total word program.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Encoding.IndexRemoval

abbrev N_presentedQuadraticPrimePowerPairSchurRow := natBitEncoding
abbrev PresentedQuadraticPrimePowerPairSchurRow.NL := listBitEncoding N_presentedQuadraticPrimePowerPairSchurRow
open PresentedQuadraticPrimePowerPairSchurRow
abbrev PresentedQuadraticPrimePowerPairSchurRow.MatrixWord := List (List ℕ)
abbrev PresentedQuadraticPrimePowerPairSchurRow.MatrixEncoding := listBitEncoding NL
abbrev PresentedQuadraticPrimePowerPairSchurRow.PairEncoding := prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow
abbrev BlockEncoding :=
  prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow)
abbrev PivotRowsEncoding := prodBitEncoding NL NL
abbrev PairControlEncoding :=
  prodBitEncoding PairEncoding
    (prodBitEncoding BlockEncoding PivotRowsEncoding)
abbrev ColumnControlEncoding :=
  prodBitEncoding BlockEncoding
    (prodBitEncoding PairEncoding PivotRowsEncoding)
abbrev IndexedEncoding := prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow
abbrev IndexedListEncoding := listBitEncoding IndexedEncoding
abbrev PresentedQuadraticPrimePowerPairSchurRow.ColumnInputEncoding :=
  prodBitEncoding ColumnControlEncoding IndexedEncoding
abbrev PresentedQuadraticPrimePowerPairSchurRow.RowInputEncoding :=
  prodBitEncoding PairControlEncoding NL
abbrev IndexedRowEncoding := prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow NL
abbrev IndexedRowsEncoding :=
  listBitEncoding IndexedRowEncoding
abbrev MatrixRowInputEncoding :=
  prodBitEncoding PairControlEncoding IndexedRowEncoding
abbrev MatrixInputEncoding :=
  prodBitEncoding PairEncoding MatrixEncoding

/-- Read the two pivot-row entries needed for one target column and
apply the fixed pair Schur table. -/
noncomputable def primePowerPairSchurColumnProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program
      (((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) ×
          (List ℕ × List ℕ))) × (ℕ × ℕ))
      ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow := by
  let control : Program _
      ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) ×
        (List ℕ × List ℕ)))
      ColumnInputEncoding ColumnControlEncoding :=
    projectFirst ColumnControlEncoding IndexedEncoding
  let block : Program _ (ℕ × (ℕ × ℕ))
      ColumnInputEncoding BlockEncoding :=
    (projectFirst BlockEncoding
      (prodBitEncoding PairEncoding PivotRowsEncoding)).comp
        control
  let b : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow)).comp block
  let cd : Program _ (ℕ × ℕ)
      ColumnInputEncoding PairEncoding :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow (prodBitEncoding N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow)).comp block
  let c : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp cd
  let d : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp cd
  let remainder : Program _ ((ℕ × ℕ) ×
      (List ℕ × List ℕ))
      ColumnInputEncoding
      (prodBitEncoding PairEncoding PivotRowsEncoding) :=
    (projectSecond BlockEncoding
      (prodBitEncoding PairEncoding PivotRowsEncoding)).comp
        control
  let uv : Program _ (ℕ × ℕ)
      ColumnInputEncoding PairEncoding :=
    (projectFirst PairEncoding PivotRowsEncoding).comp
      remainder
  let u : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp uv
  let v : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp uv
  let pivotRows : Program _ (List ℕ × List ℕ)
      ColumnInputEncoding PivotRowsEncoding :=
    (projectSecond PairEncoding PivotRowsEncoding).comp
      remainder
  let firstRow : Program _ (List ℕ)
      ColumnInputEncoding NL :=
    (projectFirst NL NL).comp pivotRows
  let secondRow : Program _ (List ℕ)
      ColumnInputEncoding NL :=
    (projectSecond NL NL).comp pivotRows
  let entry : Program _ (ℕ × ℕ)
      ColumnInputEncoding IndexedEncoding :=
    projectSecond ColumnControlEncoding IndexedEncoding
  let column : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp entry
  let e : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp entry
  let w : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (column.fanout firstRow)
  let z : Program _ ℕ ColumnInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (column.fanout secondRow)
  exact (primePowerPairSchurEntryProgram p a hp ha).comp
    ((b.fanout (c.fanout (d.fanout u))).fanout
      (v.fanout (w.fanout (z.fanout e))))

/-- The pair Schur column program computes one entry of the pair Schur complement. -/
@[simp] theorem primePowerPairSchurColumnProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (b c d u v : ℕ)
    (firstRow secondRow : List ℕ)
    (column e : ℕ) :
    (primePowerPairSchurColumnProgram p a hp ha).run
        (((b, (c, d)), ((u, v),
          (firstRow, secondRow))), (column, e)) =
      (primePowerPairSchurEntryProgram p a hp ha).run
        ((b, (c, (d, u))),
          (v, (firstRow[column]?.getD 0,
            (secondRow[column]?.getD 0, e)))) := by
  simp [primePowerPairSchurColumnProgram]

/-- Update one physical target row and erase both pair columns. -/
noncomputable def primePowerPairSchurRowProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program
      ((((ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) ×
          (List ℕ × List ℕ))) × List ℕ))
      (List ℕ) RowInputEncoding NL := by
  let control : Program _
      ((ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) ×
        (List ℕ × List ℕ)))
      RowInputEncoding PairControlEncoding :=
    projectFirst PairControlEncoding NL
  let indices : Program _ (ℕ × ℕ)
      RowInputEncoding PairEncoding :=
    (projectFirst PairEncoding
      (prodBitEncoding BlockEncoding PivotRowsEncoding)).comp
        control
  let first : Program _ ℕ RowInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp indices
  let second : Program _ ℕ RowInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp indices
  let blockRows : Program _ ((ℕ × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))
      RowInputEncoding
      (prodBitEncoding BlockEncoding PivotRowsEncoding) :=
    (projectSecond PairEncoding
      (prodBitEncoding BlockEncoding PivotRowsEncoding)).comp
        control
  let block : Program _ (ℕ × (ℕ × ℕ))
      RowInputEncoding BlockEncoding :=
    (projectFirst BlockEncoding PivotRowsEncoding).comp
      blockRows
  let pivotRows : Program _ (List ℕ × List ℕ)
      RowInputEncoding PivotRowsEncoding :=
    (projectSecond BlockEncoding PivotRowsEncoding).comp
      blockRows
  let targetRow : Program _ (List ℕ)
      RowInputEncoding NL :=
    projectSecond PairControlEncoding NL
  let u : Program _ ℕ RowInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (first.fanout targetRow)
  let v : Program _ ℕ RowInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (second.fanout targetRow)
  let indexed : Program _ (List (ℕ × ℕ))
      RowInputEncoding IndexedListEncoding :=
    (enumerateFramedList N_presentedQuadraticPrimePowerPairSchurRow).comp targetRow
  let columnControl : Program _
      ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) ×
        (List ℕ × List ℕ)))
      RowInputEncoding ColumnControlEncoding :=
    block.fanout ((u.fanout v).fanout pivotRows)
  let changed : Program _ (List ℕ)
      RowInputEncoding NL :=
    (retainedWordRow
      (primePowerPairSchurColumnProgram p a hp ha)).comp
        (columnControl.fanout indexed)
  exact (eraseTwoFramedList N_presentedQuadraticPrimePowerPairSchurRow).comp
    (indices.fanout changed)

/-- The pair Schur row program computes one row of the pair Schur complement. -/
@[simp] theorem primePowerPairSchurRowProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second b c d : ℕ)
    (firstRow secondRow targetRow : List ℕ) :
    (primePowerPairSchurRowProgram p a hp ha).run
        (((first, second),
          ((b, (c, d)), (firstRow, secondRow))), targetRow) =
      eraseTwo
        ((targetRow.mapIdx fun column value =>
            (column, value)).map fun entry =>
              (primePowerPairSchurEntryProgram p a hp ha).run
                ((b, (c, (d,
                  targetRow[first]?.getD 0))),
                  (targetRow[second]?.getD 0,
                    (firstRow[entry.1]?.getD 0,
                      (secondRow[entry.1]?.getD 0,
                        entry.2))))) first second := by
  simp [primePowerPairSchurRowProgram]
  have hvalue (entry : ℕ × ℕ) :
      (primePowerPairSchurColumnProgram p a hp ha).run
        (((b, (c, d)),
          ((targetRow[first]?.getD 0,
            targetRow[second]?.getD 0),
           (firstRow, secondRow))), entry) =
      (primePowerPairSchurEntryProgram p a hp ha).run
        ((b, (c, (d,
          targetRow[first]?.getD 0))),
          (targetRow[second]?.getD 0,
            (firstRow[entry.1]?.getD 0,
              (secondRow[entry.1]?.getD 0,
                entry.2)))) := by
    rcases entry with ⟨column, value⟩
    exact primePowerPairSchurColumnProgram_run
      p a hp ha b c d
      (targetRow[first]?.getD 0)
      (targetRow[second]?.getD 0)
      firstRow secondRow column value
  simp only [hvalue]

/-- The physical row loses exactly the two distinct selected columns. -/
theorem primePowerPairSchurRowProgram_length
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second b c d : ℕ)
    (firstRow secondRow targetRow : List ℕ)
    (hfirst : first < targetRow.length)
    (hsecond : second < targetRow.length)
    (hdistinct : first ≠ second) :
    ((primePowerPairSchurRowProgram p a hp ha).run
      (((first, second),
        ((b, (c, d)), (firstRow, secondRow))),
        targetRow)).length = targetRow.length - 2 := by
  rw [primePowerPairSchurRowProgram_run]
  rw [length_eraseTwo]
  · simp
  · simpa using hfirst
  · simpa using hsecond
  · exact hdistinct

private theorem pair_mem_indexed_list
    {α : Type*} (entries : List α) (position : ℕ × α)
    (hmem : position ∈
      entries.mapIdx (fun index entry => (index, entry))) :
    ∃ (index : ℕ) (hindex : index < entries.length),
      position = (index, entries[index]) := by
  rw [List.mapIdx_eq_ofFn, List.mem_ofFn] at hmem
  obtain ⟨index, hindex⟩ := hmem
  exact ⟨index.val, index.isLt, hindex.symm⟩

private theorem pair_row_getD_lt
    (modulus : ℕ) (row : List ℕ)
    (hentries : ∀ entry ∈ row, entry < modulus)
    (index : ℕ) (hindex : index < row.length) :
    row[index]?.getD 0 < modulus := by
  rw [List.getElem?_eq_getElem hindex]
  exact hentries row[index] (List.getElem_mem hindex)

/-- Every pair-row output coefficient is canonical when its block,
two pivot rows, and target row are canonical. -/
theorem primePowerPairSchurRowProgram_residue_bound
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width first second b c d : ℕ)
    (firstRow secondRow targetRow : List ℕ)
    (hfirst : first < width) (hsecond : second < width)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d < p ^ a)
    (hfirstRow : firstRow.length = width ∧
      ∀ value ∈ firstRow, value < p ^ a)
    (hsecondRow : secondRow.length = width ∧
      ∀ value ∈ secondRow, value < p ^ a)
    (htarget : targetRow.length = width ∧
      ∀ value ∈ targetRow, value < p ^ a) :
    ∀ value ∈
      (primePowerPairSchurRowProgram p a hp ha).run
        (((first, second),
          ((b, (c, d)), (firstRow, secondRow))),
          targetRow),
      value < p ^ a := by
  rw [primePowerPairSchurRowProgram_run]
  intro value hvalue
  have hsource := eraseTwo_subset _ first second hvalue
  obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hsource
  obtain ⟨column, hcolumn, hentryEq⟩ :=
    pair_mem_indexed_list targetRow entry hentry
  subst entry
  have hcolumnWidth : column < width := by
    rw [← htarget.1]
    exact hcolumn
  have hu := pair_row_getD_lt (p ^ a) targetRow
    htarget.2 first (by omega)
  have hv := pair_row_getD_lt (p ^ a) targetRow
    htarget.2 second (by omega)
  have hw := pair_row_getD_lt (p ^ a) firstRow
    hfirstRow.2 column (by omega)
  have hz := pair_row_getD_lt (p ^ a) secondRow
    hsecondRow.2 column (by omega)
  have he := htarget.2 targetRow[column]
    (List.getElem_mem hcolumn)
  rw [primePowerPairSchurEntryProgram_canonical
    p a hp ha b c d
      (targetRow[first]?.getD 0)
      (targetRow[second]?.getD 0)
      (firstRow[column]?.getD 0)
      (secondRow[column]?.getD 0)
      targetRow[column]
      hb hc hd hu hv hw hz he]
  exact primePowerPairSchurEntryValue_lt p a hp ha
    b c d (targetRow[first]?.getD 0)
      (targetRow[second]?.getD 0)
      (firstRow[column]?.getD 0)
      (secondRow[column]?.getD 0)
      targetRow[column]

/-- On canonical source rows, every surviving printed coefficient is
the exact fixed-modulus two-generator Schur residue. -/
theorem primePowerPairSchurRowProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width first second b c d : ℕ)
    (firstRow secondRow targetRow : List ℕ)
    (hfirst : first < width) (hsecond : second < width)
    (hb : b < p ^ a) (hc : c < p ^ a)
    (hd : d < p ^ a)
    (hfirstRow : firstRow.length = width ∧
      ∀ value ∈ firstRow, value < p ^ a)
    (hsecondRow : secondRow.length = width ∧
      ∀ value ∈ secondRow, value < p ^ a)
    (htarget : targetRow.length = width ∧
      ∀ value ∈ targetRow, value < p ^ a) :
    (primePowerPairSchurRowProgram p a hp ha).run
        (((first, second),
          ((b, (c, d)), (firstRow, secondRow))),
          targetRow) =
      eraseTwo
        ((targetRow.mapIdx fun column value =>
            (column, value)).map fun entry =>
              primePowerPairSchurEntryValue p a hp ha
                b c d
                (targetRow[first]?.getD 0)
                (targetRow[second]?.getD 0)
                (firstRow[entry.1]?.getD 0)
                (secondRow[entry.1]?.getD 0)
                entry.2) first second := by
  rw [primePowerPairSchurRowProgram_run]
  apply congrArg (fun output : List ℕ =>
    eraseTwo output first second)
  apply List.map_congr_left
  intro entry hentry
  obtain ⟨column, hcolumn, hentryEq⟩ :=
    pair_mem_indexed_list targetRow entry hentry
  subst entry
  have hcolumnWidth : column < width := by
    rw [← htarget.1]
    exact hcolumn
  have hu := pair_row_getD_lt (p ^ a) targetRow
    htarget.2 first (by omega)
  have hv := pair_row_getD_lt (p ^ a) targetRow
    htarget.2 second (by omega)
  have hw := pair_row_getD_lt (p ^ a) firstRow
    hfirstRow.2 column (by omega)
  have hz := pair_row_getD_lt (p ^ a) secondRow
    hsecondRow.2 column (by omega)
  have he := htarget.2 targetRow[column]
    (List.getElem_mem hcolumn)
  simpa [List.getElem?_eq_getElem hcolumn] using
    primePowerPairSchurEntryProgram_canonical
      p a hp ha b c d
        (targetRow[first]?.getD 0)
        (targetRow[second]?.getD 0)
        (firstRow[column]?.getD 0)
        (secondRow[column]?.getD 0)
        targetRow[column]
        hb hc hd hu hv hw hz he

/-- Discard the enumeration index after updating one target row. -/
noncomputable def primePowerPairSchurIndexedRowProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program
      ((((ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) ×
          (List ℕ × List ℕ))) × (ℕ × List ℕ)))
      (List ℕ) MatrixRowInputEncoding NL := by
  let control : Program _
      ((ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) ×
        (List ℕ × List ℕ)))
      MatrixRowInputEncoding PairControlEncoding :=
    projectFirst PairControlEncoding IndexedRowEncoding
  let entry : Program _ (ℕ × List ℕ)
      MatrixRowInputEncoding IndexedRowEncoding :=
    projectSecond PairControlEncoding IndexedRowEncoding
  let row : Program _ (List ℕ)
      MatrixRowInputEncoding NL :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow NL).comp entry
  exact (primePowerPairSchurRowProgram p a hp ha).comp
    (control.fanout row)

/-- The indexed pair Schur row program computes the pair Schur row of an indexed row. -/
@[simp] theorem primePowerPairSchurIndexedRowProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second b c d : ℕ)
    (firstRow secondRow : List ℕ)
    (row : ℕ) (entries : List ℕ) :
    (primePowerPairSchurIndexedRowProgram p a hp ha).run
      (((first, second),
        ((b, (c, d)), (firstRow, secondRow))),
        (row, entries)) =
      (primePowerPairSchurRowProgram p a hp ha).run
        (((first, second),
          ((b, (c, d)), (firstRow, secondRow))),
          entries) := by
  simp [primePowerPairSchurIndexedRowProgram]

/-- Paid two-generator Gram update on a raw square numeric matrix.
The pair positions refer to the input coordinates. -/
noncomputable def primePowerPairSchurMatrixProgram
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    Program ((ℕ × ℕ) × MatrixWord) MatrixWord
      MatrixInputEncoding MatrixEncoding := by
  let indices : Program _ (ℕ × ℕ)
      MatrixInputEncoding PairEncoding :=
    projectFirst PairEncoding MatrixEncoding
  let first : Program _ ℕ MatrixInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectFirst N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp indices
  let second : Program _ ℕ MatrixInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (projectSecond N_presentedQuadraticPrimePowerPairSchurRow N_presentedQuadraticPrimePowerPairSchurRow).comp indices
  let rows : Program _ MatrixWord
      MatrixInputEncoding MatrixEncoding :=
    projectSecond PairEncoding MatrixEncoding
  let firstRow : Program _ (List ℕ)
      MatrixInputEncoding NL :=
    (selectFramedListGetD NL []).comp
      (first.fanout rows)
  let secondRow : Program _ (List ℕ)
      MatrixInputEncoding NL :=
    (selectFramedListGetD NL []).comp
      (second.fanout rows)
  let b : Program _ ℕ MatrixInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (first.fanout firstRow)
  let c : Program _ ℕ MatrixInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (second.fanout firstRow)
  let d : Program _ ℕ MatrixInputEncoding N_presentedQuadraticPrimePowerPairSchurRow :=
    (selectFramedListGetD N_presentedQuadraticPrimePowerPairSchurRow 0).comp
      (second.fanout secondRow)
  let block : Program _ (ℕ × (ℕ × ℕ))
      MatrixInputEncoding BlockEncoding :=
    b.fanout (c.fanout d)
  let pivotRows : Program _ (List ℕ × List ℕ)
      MatrixInputEncoding PivotRowsEncoding :=
    firstRow.fanout secondRow
  let indexed : Program _ (List (ℕ × List ℕ))
      MatrixInputEncoding IndexedRowsEncoding :=
    (enumerateFramedList NL).comp rows
  let control : Program _
      ((ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) ×
        (List ℕ × List ℕ)))
      MatrixInputEncoding PairControlEncoding :=
    indices.fanout (block.fanout pivotRows)
  let changed : Program _ MatrixWord
      MatrixInputEncoding MatrixEncoding :=
    (retainedWordRow
      (primePowerPairSchurIndexedRowProgram p a hp ha)).comp
        (control.fanout indexed)
  exact (eraseTwoFramedList NL).comp
    (indices.fanout changed)

/-- The pure control tuple physically reconstructed by the pair row
program. It is also convenient for stating exact scan behavior. -/
def primePowerPairSchurRowControl
    (first second : ℕ) (rows : MatrixWord) :
    (ℕ × ℕ) × ((ℕ × (ℕ × ℕ)) ×
      (List ℕ × List ℕ)) :=
  ((first, second),
    (((rows[first]?.getD [])[first]?.getD 0,
      ((rows[first]?.getD [])[second]?.getD 0,
        (rows[second]?.getD [])[second]?.getD 0)),
      (rows[first]?.getD [], rows[second]?.getD [])))

/-- The pair Schur matrix program computes the pair Schur row of every row and then erases the rows
    at the two pivots. -/
@[simp] theorem primePowerPairSchurMatrixProgram_run
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second : ℕ) (rows : MatrixWord) :
    (primePowerPairSchurMatrixProgram p a hp ha).run
        ((first, second), rows) =
      eraseTwo
        ((rows.mapIdx fun row entries => (row, entries)).map
          fun entry =>
            (primePowerPairSchurRowProgram p a hp ha).run
              (primePowerPairSchurRowControl
                first second rows, entry.2)) first second := by
  simp [primePowerPairSchurMatrixProgram]
  have hrow (entry : ℕ × List ℕ) :
      (primePowerPairSchurIndexedRowProgram p a hp ha).run
        (primePowerPairSchurRowControl first second rows,
          entry) =
      (primePowerPairSchurRowProgram p a hp ha).run
        (primePowerPairSchurRowControl first second rows,
          entry.2) := by
    rcases entry with ⟨row, entries⟩
    exact primePowerPairSchurIndexedRowProgram_run
      p a hp ha first second
      ((rows[first]?.getD [])[first]?.getD 0)
      ((rows[first]?.getD [])[second]?.getD 0)
      ((rows[second]?.getD [])[second]?.getD 0)
      (rows[first]?.getD [])
      (rows[second]?.getD []) row entries
  dsimp [primePowerPairSchurRowControl] at hrow ⊢
  simp only [hrow]

/-- Both distinct selected rows are physically erased. -/
theorem primePowerPairSchurMatrixProgram_length
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (first second : ℕ) (rows : MatrixWord)
    (hfirst : first < rows.length)
    (hsecond : second < rows.length)
    (hdistinct : first ≠ second) :
    ((primePowerPairSchurMatrixProgram p a hp ha).run
      ((first, second), rows)).length =
        rows.length - 2 := by
  rw [primePowerPairSchurMatrixProgram_run]
  rw [length_eraseTwo]
  · simp
  · simpa using hfirst
  · simpa using hsecond
  · exact hdistinct

/-- A pair update of canonical square Gram rows prints canonical
square rows of width two less. The theorem only assumes distinct
in-bounds pair positions; the unit determinant is needed later to
interpret this update as orthogonal elimination. -/
theorem primePowerPairSchurMatrixProgram_square
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width first second : ℕ) (rows : MatrixWord)
    (hcanonical : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hfirst : first < width) (hsecond : second < width)
    (hdistinct : first ≠ second) :
    PrimePowerSquareGramWord (p ^ a) (width - 2)
      ((primePowerPairSchurMatrixProgram p a hp ha).run
        ((first, second), rows)) := by
  have hfirstRows : first < rows.length := by
    rw [hcanonical.1]
    exact hfirst
  have hsecondRows : second < rows.length := by
    rw [hcanonical.1]
    exact hsecond
  have hfirstData := hcanonical.2 rows[first]
    (List.getElem_mem hfirstRows)
  have hsecondData := hcanonical.2 rows[second]
    (List.getElem_mem hsecondRows)
  have hfirstEq : rows[first]?.getD [] = rows[first] := by
    rw [List.getElem?_eq_getElem hfirstRows]
    rfl
  have hsecondEq : rows[second]?.getD [] = rows[second] := by
    rw [List.getElem?_eq_getElem hsecondRows]
    rfl
  have hb := pair_row_getD_lt (p ^ a)
    rows[first] hfirstData.2 first (by omega)
  have hc := pair_row_getD_lt (p ^ a)
    rows[first] hfirstData.2 second (by omega)
  have hd := pair_row_getD_lt (p ^ a)
    rows[second] hsecondData.2 second (by omega)
  constructor
  · rw [primePowerPairSchurMatrixProgram_length]
    · exact hcanonical.1 ▸ rfl
    · exact hfirstRows
    · exact hsecondRows
    · exact hdistinct
  · intro outputRow houtputRow
    rw [primePowerPairSchurMatrixProgram_run] at houtputRow
    have hsource := eraseTwo_subset _ first second
      houtputRow
    obtain ⟨rowEntry, hrowEntry, rfl⟩ :=
      List.mem_map.mp hsource
    obtain ⟨rowIndex, hrowIndex, hrowEq⟩ :=
      pair_mem_indexed_list rows rowEntry hrowEntry
    subst rowEntry
    have htarget := hcanonical.2 rows[rowIndex]
      (List.getElem_mem hrowIndex)
    constructor
    · have hlen := primePowerPairSchurRowProgram_length
        p a hp ha first second
        ((rows[first]?.getD [])[first]?.getD 0)
        ((rows[first]?.getD [])[second]?.getD 0)
        ((rows[second]?.getD [])[second]?.getD 0)
        rows[first] rows[second] rows[rowIndex]
        (by omega) (by omega) hdistinct
      simpa [primePowerPairSchurRowControl,
        hfirstEq, hsecondEq, htarget.1] using hlen
    · intro value hvalue
      have hbound := primePowerPairSchurRowProgram_residue_bound
        p a hp ha width first second
        ((rows[first]?.getD [])[first]?.getD 0)
        ((rows[first]?.getD [])[second]?.getD 0)
        ((rows[second]?.getD [])[second]?.getD 0)
        rows[first] rows[second] rows[rowIndex]
        hfirst hsecond
        (by simpa [hfirstEq] using hb)
        (by simpa [hfirstEq] using hc)
        (by simpa [hsecondEq] using hd)
        hfirstData hsecondData htarget
      apply hbound
      simpa [primePowerPairSchurRowControl,
        hfirstEq, hsecondEq] using hvalue

/-- On a canonical square input, the full paid matrix writer applies
the exact two-generator Schur residue at every retained row and
column, with the two original positions erased in both directions. -/
theorem primePowerPairSchurMatrixProgram_canonical
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (width first second : ℕ) (rows : MatrixWord)
    (hcanonical : PrimePowerSquareGramWord
      (p ^ a) width rows)
    (hfirst : first < width) (hsecond : second < width) :
    (primePowerPairSchurMatrixProgram p a hp ha).run
        ((first, second), rows) =
      eraseTwo
        ((rows.mapIdx fun row entries =>
            (row, entries)).map fun rowEntry =>
          eraseTwo
            ((rowEntry.2.mapIdx fun column value =>
                (column, value)).map fun entry =>
              primePowerPairSchurEntryValue p a hp ha
                ((rows[first]?.getD [])[first]?.getD 0)
                ((rows[first]?.getD [])[second]?.getD 0)
                ((rows[second]?.getD [])[second]?.getD 0)
                (rowEntry.2[first]?.getD 0)
                (rowEntry.2[second]?.getD 0)
                ((rows[first]?.getD [])[entry.1]?.getD 0)
                ((rows[second]?.getD [])[entry.1]?.getD 0)
                entry.2) first second) first second := by
  have hfirstRows : first < rows.length := by
    rw [hcanonical.1]
    exact hfirst
  have hsecondRows : second < rows.length := by
    rw [hcanonical.1]
    exact hsecond
  have hfirstData := hcanonical.2 rows[first]
    (List.getElem_mem hfirstRows)
  have hsecondData := hcanonical.2 rows[second]
    (List.getElem_mem hsecondRows)
  have hfirstEq : rows[first]?.getD [] = rows[first] := by
    rw [List.getElem?_eq_getElem hfirstRows]
    rfl
  have hsecondEq : rows[second]?.getD [] = rows[second] := by
    rw [List.getElem?_eq_getElem hsecondRows]
    rfl
  have hb := pair_row_getD_lt (p ^ a)
    rows[first] hfirstData.2 first (by omega)
  have hc := pair_row_getD_lt (p ^ a)
    rows[first] hfirstData.2 second (by omega)
  have hd := pair_row_getD_lt (p ^ a)
    rows[second] hsecondData.2 second (by omega)
  rw [primePowerPairSchurMatrixProgram_run]
  apply congrArg (fun output : MatrixWord =>
    eraseTwo output first second)
  apply List.map_congr_left
  intro rowEntry hrowEntry
  obtain ⟨rowIndex, hrowIndex, hrowEq⟩ :=
    pair_mem_indexed_list rows rowEntry hrowEntry
  subst rowEntry
  have htarget := hcanonical.2 rows[rowIndex]
    (List.getElem_mem hrowIndex)
  have hrow := primePowerPairSchurRowProgram_canonical
    p a hp ha width first second
    ((rows[first]?.getD [])[first]?.getD 0)
    ((rows[first]?.getD [])[second]?.getD 0)
    ((rows[second]?.getD [])[second]?.getD 0)
    rows[first] rows[second] rows[rowIndex]
    hfirst hsecond
    (by simpa [hfirstEq] using hb)
    (by simpa [hfirstEq] using hc)
    (by simpa [hsecondEq] using hd)
    hfirstData hsecondData htarget
  simpa [primePowerPairSchurRowControl,
    hfirstEq, hsecondEq] using hrow

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
