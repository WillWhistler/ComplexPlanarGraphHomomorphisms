module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithRowAdditionProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSelectedScaleProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSystem
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed selected row addition in a cyclic system

The source and target row indices, scalar and modulus are fixed
program parameters. A framed lookup reads the source row and a
physical indexed scan changes only the selected target row. The
dimension remains in its unary source encoding.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithSelectedAddProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithSelectedAddProgram
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Retained := prodBitEncoding Row N
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Indexed := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithSelectedAddProgram.Cell := prodBitEncoding Retained Indexed

/-- Add the retained pivot to one generated row index, choosing the
literal row at every other index. -/
noncomputable def cyclicSelectedAddCellProgram
    (modulus scalar : ℕ) :
    Program ((NumericRow × ℕ) × (ℕ × NumericRow))
      NumericRow Cell Row := by
  let retained : Program _ (NumericRow × ℕ) Cell Retained :=
    projectFirst Retained Indexed
  let indexed : Program _ (ℕ × NumericRow) Cell Indexed :=
    projectSecond Retained Indexed
  let pivot : Program _ NumericRow Cell Row :=
    (projectFirst Row N).comp retained
  let targetIndex : Program _ ℕ Cell N :=
    (projectSecond Row N).comp retained
  let index : Program _ ℕ Cell N :=
    (projectFirst N Row).comp indexed
  let row : Program _ NumericRow Cell Row :=
    (projectSecond N Row).comp indexed
  let chosen : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout targetIndex)
  let updated : Program _ NumericRow Cell Row :=
    (cyclicAddPivotRowProgram modulus scalar).comp
      (pivot.fanout row)
  exact (selectByBool Row).comp
    (chosen.fanout (updated.fanout row))

/-- The selected addition cell program adds the pivot only to the target row. -/
@[simp] theorem cyclicSelectedAddCellProgram_run
    (modulus scalar targetIndex index : ℕ)
    (pivot row : NumericRow) :
    (cyclicSelectedAddCellProgram modulus scalar).run
        ((pivot, targetIndex), (index, row)) =
      if index = targetIndex then
        addPivotRow modulus scalar pivot row
      else row := by
  simp [cyclicSelectedAddCellProgram]

/-- A complete framed-list pass with one source lookup. An absent
source index yields the empty zero row. -/
noncomputable def cyclicSelectedAddRowsProgram
    (modulus scalar sourceIndex targetIndex : ℕ) :
    Program (List NumericRow) (List NumericRow) Rows Rows := by
  let sourceRow : Program _ NumericRow Rows Row :=
    (selectFramedListGetD Row ([], 0)).comp
      ((constant Rows N sourceIndex).fanout
        (Program.identity Rows))
  let retained : Program _ (NumericRow × ℕ) Rows Retained :=
    sourceRow.fanout (constant Rows N targetIndex)
  exact (indexedRetainedWordRow
    (cyclicSelectedAddCellProgram modulus scalar)).comp
      (retained.fanout (Program.identity Rows))

/-- The selected addition program adds the scaled source row to the target row. -/
@[simp] theorem cyclicSelectedAddRowsProgram_run
    (modulus scalar sourceIndex targetIndex : ℕ)
    (rows : List NumericRow) :
    (cyclicSelectedAddRowsProgram
      modulus scalar sourceIndex targetIndex).run rows =
      rows.mapIdx fun index row =>
        if index = targetIndex then
          addPivotRow modulus scalar
            (rows[sourceIndex]?.getD ([], 0)) row
        else row := by
  simp [cyclicSelectedAddRowsProgram]

/-- The dimension-paid system transform fixes the variable count and
changes at most one row. -/
noncomputable def cyclicSelectedAddSystemProgram
    (modulus scalar sourceIndex targetIndex : ℕ) :
    Program SystemWord SystemWord
      sizedSystemEncoding sizedSystemEncoding := by
  let count : Program _ ℕ sizedSystemEncoding
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows
  let rows : Program _ (List NumericRow) sizedSystemEncoding Rows :=
    projectSecond unaryNatBitEncoding Rows
  exact count.fanout
    ((cyclicSelectedAddRowsProgram
      modulus scalar sourceIndex targetIndex).comp rows)

/-- The selected addition program acts on a system. -/
@[simp] theorem cyclicSelectedAddSystemProgram_run
    (modulus scalar sourceIndex targetIndex : ℕ)
    (system : SystemWord) :
    (cyclicSelectedAddSystemProgram
      modulus scalar sourceIndex targetIndex).run system =
      (system.1, system.2.mapIdx fun index row =>
        if index = targetIndex then
          addPivotRow modulus scalar
            (system.2[sourceIndex]?.getD ([], 0)) row
        else row) := by
  simp [cyclicSelectedAddSystemProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
