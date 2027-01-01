module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Source.Map.MapPairChordPath
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairReductionLocalWeight
/-!
# Selected variable rows for one pair chord

The attachment sites are named positions in two distinct nonempty
left rows.  Inserting a fresh edge immediately after each position
matches the successor-swap convention of corner joining.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Include an old incidence edge in the two-edge extension. -/
def pairChordOldEdge (base : RawCode)
    (edge : Fin base.edgeCount) : Fin (base.edgeCount + 2) :=
  Fin.castAdd 2 edge

/-- The first appended incidence edge. -/
def pairChordFirstEdge (base : RawCode) :
    Fin (base.edgeCount + 2) :=
  Fin.natAdd base.edgeCount (0 : Fin 2)

/-- The second appended incidence edge. -/
def pairChordSecondEdge (base : RawCode) :
    Fin (base.edgeCount + 2) :=
  Fin.natAdd base.edgeCount (1 : Fin 2)

/-- A complete incidence code with two selected positions in distinct
variable rows.  The geometry may impose further same-face conditions. -/
structure PairChordSelectedRows (base : RawCode) where
  firstRow : Fin base.left.length
  firstPort : Fin (base.left.get firstRow).ports.length
  secondRow : Fin base.left.length
  secondPort : Fin (base.left.get secondRow).ports.length
  differentRows : firstRow ≠ secondRow

/-- The old edge at the first named variable port. -/
def PairChordSelectedRows.firstEdge {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin base.edgeCount :=
  (base.left.get sites.firstRow).ports.get sites.firstPort

/-- The old edge at the second named variable port. -/
def PairChordSelectedRows.secondEdge {base : RawCode}
    (sites : PairChordSelectedRows base) : Fin base.edgeCount :=
  (base.left.get sites.secondRow).ports.get sites.secondPort

/-- Lift every old left row to the enlarged edge type. -/
def pairChordLiftedLeftRows (base : RawCode) :
    List (Row (base.edgeCount + 2)) :=
  base.left.map fun row =>
    { label := row.label
      ports := row.ports.map (pairChordOldEdge base) }

/-- Insert a fresh edge after a named port in a selected row. -/
def pairChordInsertRow {e : ℕ} (rows : List (Row e))
    (row : Fin rows.length) (after : ℕ) (edge : Fin e) :
    List (Row e) :=
  rows.set row.val
    { label := (rows.get row).label
      ports := (rows.get row).ports.insertIdx (after + 1) edge }

/-- Inserting into one row keeps the number of rows. -/
@[simp] theorem pairChordInsertRow_length {e : ℕ}
    (rows : List (Row e)) (row : Fin rows.length)
    (after : ℕ) (edge : Fin e) :
    (pairChordInsertRow rows row after edge).length = rows.length := by
  simp [pairChordInsertRow]

/-- The two selected row insertions, with the second row index carried
across the first insertion. -/
def PairChordSelectedRows.extendedLeftRows {base : RawCode}
    (sites : PairChordSelectedRows base) :
    List (Row (base.edgeCount + 2)) :=
  let old := pairChordLiftedLeftRows base
  let first : Fin old.length :=
    ⟨sites.firstRow.val, by simp [old, pairChordLiftedLeftRows]⟩
  let middle := pairChordInsertRow old first sites.firstPort.val
    (pairChordFirstEdge base)
  let second : Fin middle.length :=
    ⟨sites.secondRow.val, by
      simp [middle, old, pairChordInsertRow, pairChordLiftedLeftRows]⟩
  pairChordInsertRow middle second sites.secondPort.val
    (pairChordSecondEdge base)

/-- Incidence code produced from two explicit distinct variable-row
positions and a final ordered binary right row. -/
def PairChordSelectedRows.rawCode {base : RawCode}
    (sites : PairChordSelectedRows base) : RawCode where
  edgeCount := base.edgeCount + 2
  left := sites.extendedLeftRows
  right := (base.right.map fun row =>
    { label := row.label
      ports := row.ports.map (pairChordOldEdge base) }) ++
    [{ label := 0
       ports := [pairChordFirstEdge base, pairChordSecondEdge base] }]

/-- The pair chord code has two more edges than the base code. -/
@[simp] theorem PairChordSelectedRows.rawCode_edgeCount
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.rawCode.edgeCount = base.edgeCount + 2 := rfl

/-- Inserting a pair chord keeps the number of left rows. -/
@[simp] theorem PairChordSelectedRows.rawCode_left_length
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.rawCode.left.length = base.left.length := by
  simp [PairChordSelectedRows.rawCode,
    PairChordSelectedRows.extendedLeftRows,
    pairChordLiftedLeftRows]

/-- The numeric right rows of the pair chord code are those of the base code followed by the new
    row of the two chord edges. -/
@[simp] theorem PairChordSelectedRows.rawCode_right_numericRows
    {base : RawCode} (sites : PairChordSelectedRows base) :
    sites.rawCode.right.map (fun row => row.ports.map Fin.val) =
      base.right.map (fun row => row.ports.map Fin.val) ++
        [[base.edgeCount, base.edgeCount + 1]] := by
  simp [PairChordSelectedRows.rawCode, List.map_map,
    pairChordOldEdge, pairChordFirstEdge, pairChordSecondEdge,
    Function.comp_def]

end SymPlGH.Bridge
