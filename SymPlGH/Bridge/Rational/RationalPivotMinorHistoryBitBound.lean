module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistory
public import SymPlGH.Bridge.Rational.RationalMinorRatioBitBound
public import SymPlGH.Complexity.Structured.RationalMatrixEntryBound

/-!
# Source-bit bound for active Gaussian history entries

A pivot-minor history identifies each active physical entry with a
ratio of two minors of the initial augmented matrix. Its nonzero
prefix minor and the row-index bound therefore give one quadratic
source-bit bound at every active coordinate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Every entry of an active row of a pivot history has size at most `512` times the square of one
    more than the encoded size of the augmented matrix. -/
theorem RationalPivotMinorHistory.activeEntry_bitSize_le
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (rows : List (List ℚ))
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (row : Fin m) (hactive : rank ≤ row.val)
    (column : Fin (n + 1)) :
    ratBitEncoding.size
      (rationalRowCoordinate
        (rows[row.val]?.getD []) column.val) ≤
      512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix
                A b sourceRow)) + 1) ^ 2 := by
  have horder : rank + 1 ≤ m := by
    have hrow := row.isLt
    omega
  have hratio :=
    rationalAugmentedMinor_ratio_bitSize_le
      A b rank horder
        history.pivotRows history.pivotColumns
        (rationalSelectOne history.pivotRows
          (history.rowLabel row))
        (rationalSelectOne history.pivotColumns column)
        history.prefixNonzero
  have hnum :
      ((rationalAugmentedMatrix A b).submatrix
          (rationalSelectOne history.pivotRows
            (history.rowLabel row))
          (rationalSelectOne history.pivotColumns column)).det =
        Matrix.det (fun i j : Fin (rank + 1) =>
          rationalAugmentedMatrix A b
            (rationalSelectOne history.pivotRows
              (history.rowLabel row) i)
            (rationalSelectOne history.pivotColumns
              column j)) := by
    congr 1
  have hden :
      ((rationalAugmentedMatrix A b).submatrix
          history.pivotRows history.pivotColumns).det =
        Matrix.det (fun i j : Fin rank =>
          rationalAugmentedMatrix A b
            (history.pivotRows i)
            (history.pivotColumns j)) := by
    congr 1
  rw [history.activeEntry row hactive column]
  rw [hnum, hden]
  exact hratio

/-- A complete pivot history has a source-paid state bound once its
inactive normalized rows obey the fixed `6B+3` envelope.
The active-row bound is derived from the history itself. -/
theorem RationalPivotMinorHistory.stateBitSize_le_of_inactiveEnvelope
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (rows : List (List ℚ))
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (hrank : rank ≤ m)
    (hinactive : ∀ row : Fin m, row.val < rank →
      ∀ column : Fin (n + 1),
        ratBitEncoding.size
          (rationalRowCoordinate
            (rows[row.val]?.getD []) column.val) ≤
          6 * (512 *
            ((listBitEncoding
              (listBitEncoding ratBitEncoding)).size
                (List.ofFn fun sourceRow : Fin m =>
                  List.ofFn (rationalAugmentedMatrix
                    A b sourceRow)) + 1) ^ 2) + 3) :
    (prodBitEncoding natBitEncoding
      (listBitEncoding
        (listBitEncoding ratBitEncoding))).size
          (rank, rows) ≤
      32768 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix
                A b sourceRow)) + 1) ^ 4 := by
  let sourceRows : List (List ℚ) :=
    List.ofFn fun sourceRow : Fin m =>
      List.ofFn (rationalAugmentedMatrix A b sourceRow)
  let sourceBits :=
    (listBitEncoding
      (listBitEncoding ratBitEncoding)).size sourceRows
  have hm : m ≤ sourceBits := by
    simpa [sourceRows, sourceBits] using
      rationalMatrixRowCount_le_size sourceRows
  have hrowCount : rows.length ≤ sourceBits := by
    rw [history.rowCount]
    exact hm
  have hrankSize : rank ≤ sourceBits := hrank.trans hm
  have hcolumns : ∀ row ∈ rows,
      row.length ≤ sourceBits := by
    by_cases hempty : m = 0
    · have hrowsEmpty : rows = [] := by
        have hlength := history.rowCount
        rw [hempty] at hlength
        exact List.length_eq_zero_iff.mp hlength
      simp [hrowsEmpty]
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hempty
      have hsourceZero : 0 < sourceRows.length := by
        simp [sourceRows, hmpos]
      have hsize := rationalMatrixRowSize_le
        sourceRows 0 hsourceZero
      have hlength :=
        SymPlGH.length_le_listBitEncodingSize
          ratBitEncoding sourceRows[0]
      have hwidth : sourceRows[0].length = n + 1 := by
        simp [sourceRows]
      have hwidthCap : n + 1 ≤ sourceBits := by
        rw [hwidth] at hlength
        exact hlength.trans hsize
      intro row hmem
      obtain ⟨index, hindex, rfl⟩ :=
        List.mem_iff_getElem.mp hmem
      let rowFin : Fin m := ⟨index, by
        rw [← history.rowCount]
        exact hindex⟩
      have hphysicalWidth := history.rowWidth rowFin
      have hrowLength : rows[index].length = n + 1 := by
        simpa [rowFin,
          List.getElem?_eq_getElem hindex] using
            hphysicalWidth
      rw [hrowLength]
      exact hwidthCap
  have hentries : ∀ row ∈ rows,
      ∀ entry ∈ row,
        ratBitEncoding.size entry ≤
          6 * (512 * (sourceBits + 1) ^ 2) + 3 := by
    intro row hmem entry hentry
    obtain ⟨index, hindex, rfl⟩ :=
      List.mem_iff_getElem.mp hmem
    obtain ⟨column, hcolumn, rfl⟩ :=
      List.mem_iff_getElem.mp hentry
    let rowFin : Fin m := ⟨index, by
      rw [← history.rowCount]
      exact hindex⟩
    have hphysicalWidth := history.rowWidth rowFin
    have hrowLength : rows[index].length = n + 1 := by
      simpa [rowFin,
        List.getElem?_eq_getElem hindex] using
          hphysicalWidth
    let columnFin : Fin (n + 1) := ⟨column, by
      rw [← hrowLength]
      exact hcolumn⟩
    have hbound : ratBitEncoding.size
        (rationalRowCoordinate
          (rows[rowFin.val]?.getD []) columnFin.val) ≤
        6 * (512 * (sourceBits + 1) ^ 2) + 3 := by
      by_cases hactive : rank ≤ rowFin.val
      · have hactiveBound := history.activeEntry_bitSize_le
          A b rows rowFin hactive columnFin
        change ratBitEncoding.size
          (rationalRowCoordinate
            (rows[rowFin.val]?.getD []) columnFin.val) ≤
            512 * (sourceBits + 1) ^ 2 at hactiveBound
        omega
      · exact hinactive rowFin (by omega) columnFin
    simpa [rowFin, columnFin, sourceBits, sourceRows,
      rationalRowCoordinate,
      List.getElem?_eq_getElem hindex,
      List.getElem?_eq_getElem hcolumn] using hbound
  exact rationalGaussianStateBitSize_quartic_of_inactiveEnvelope
    rank rows sourceBits hrankSize hrowCount
      hcolumns hentries

end SymPlGH.Bridge
