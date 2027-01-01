module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordSelectedRows
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordCyclicInsert

/-!
# Reading the two modified variable rows

The second update targets a distinct row and therefore leaves the
first insertion intact.  Both rows retain their old cyclic orders
with one fresh edge inserted after the named old port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- The first selected row after the insertion is the old row with the first new edge inserted
    after the selected position. -/
theorem PairChordSelectedRows.firstRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left[sites.firstRow.val]'(by
      simpa only [sites.rawCode_left_length] using sites.firstRow.isLt)).ports =
      ((base.left[sites.firstRow.val]).ports.map
        (pairChordOldEdge base)).insertIdx
          (sites.firstPort.val + 1) (pairChordFirstEdge base) := by
  have hne : sites.secondRow.val ≠ sites.firstRow.val := by
    intro h
    exact sites.differentRows (Fin.ext h.symm)
  simp [PairChordSelectedRows.rawCode,
    PairChordSelectedRows.extendedLeftRows,
    pairChordInsertRow, pairChordLiftedLeftRows,
    List.getElem_set_of_ne hne]

/-- The second selected row after the insertion is the old row with the second new edge inserted
    after the selected position. -/
theorem PairChordSelectedRows.secondRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base) :
    (sites.rawCode.left[sites.secondRow.val]'(by
      simpa only [sites.rawCode_left_length] using sites.secondRow.isLt)).ports =
      ((base.left[sites.secondRow.val]).ports.map
        (pairChordOldEdge base)).insertIdx
          (sites.secondPort.val + 1) (pairChordSecondEdge base) := by
  have hne : sites.firstRow.val ≠ sites.secondRow.val := by
    intro h
    exact sites.differentRows (Fin.ext h)
  simp [PairChordSelectedRows.rawCode,
    PairChordSelectedRows.extendedLeftRows,
    pairChordInsertRow, pairChordLiftedLeftRows,
    List.getElem_set_of_ne hne]

/-- Rows other than the two selected ones are unchanged by the insertion. -/
theorem PairChordSelectedRows.otherRow_ports
    {base : RawCode} (sites : PairChordSelectedRows base)
    (row : Fin base.left.length)
    (hfirst : row ≠ sites.firstRow)
    (hsecond : row ≠ sites.secondRow) :
    (sites.rawCode.left[row.val]'(by
      simpa only [sites.rawCode_left_length] using row.isLt)).ports =
      (base.left[row.val]).ports.map (pairChordOldEdge base) := by
  have hfirstVal : sites.firstRow.val ≠ row.val := by
    intro h
    exact hfirst (Fin.ext h.symm)
  have hsecondVal : sites.secondRow.val ≠ row.val := by
    intro h
    exact hsecond (Fin.ext h.symm)
  simp [PairChordSelectedRows.rawCode,
    PairChordSelectedRows.extendedLeftRows,
    pairChordInsertRow, pairChordLiftedLeftRows,
    List.getElem_set_of_ne hfirstVal,
    List.getElem_set_of_ne hsecondVal]

end SymPlGH.Bridge
