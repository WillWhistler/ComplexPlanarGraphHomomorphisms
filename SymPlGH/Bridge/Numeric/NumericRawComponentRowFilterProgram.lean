module

public import SymPlGH.Bridge.Numeric.NumericRawEdgeComponentRootRowProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid filtering of official vertex rows by component root

The first edge in a nonempty row selects its component label. Empty
rows are excluded here and remain part of the separate nullary scalar.
The output retains original edge names; edge renumbering follows only
after the selected edge set has been certified.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_numericRawComponentRowFilterProgram := natBitEncoding
abbrev LN_numericRawComponentRowFilterProgram := listBitEncoding N_numericRawComponentRowFilterProgram
abbrev NumericRawComponentRowFilterProgram.RootsAndKey := prodBitEncoding LN_numericRawComponentRowFilterProgram N_numericRawComponentRowFilterProgram
open NumericRawComponentRowFilterProgram
abbrev NumericRawComponentRowFilterProgram.RowInput := prodBitEncoding RootsAndKey numericRowBitEncoding
abbrev Rows_numericRawComponentRowFilterProgram := listBitEncoding numericRowBitEncoding
abbrev FilterInput := prodBitEncoding RootsAndKey Rows_numericRawComponentRowFilterProgram

/-- A row belongs to a root when it is nonempty and the first edge's
printed component label equals the requested root. -/
noncomputable def numericRawRowRootMatchProgram :
    Program ((List ℕ × ℕ) × NumericRow) Bool
      RowInput boolBitEncoding := by
  let context : Program _ _ RowInput RootsAndKey :=
    projectFirst RootsAndKey numericRowBitEncoding
  let row : Program _ _ RowInput numericRowBitEncoding :=
    projectSecond RootsAndKey numericRowBitEncoding
  let roots : Program _ _ RowInput LN_numericRawComponentRowFilterProgram :=
    (projectFirst LN_numericRawComponentRowFilterProgram N_numericRawComponentRowFilterProgram).comp context
  let key : Program _ _ RowInput N_numericRawComponentRowFilterProgram :=
    (projectSecond LN_numericRawComponentRowFilterProgram N_numericRawComponentRowFilterProgram).comp context
  let ports : Program _ _ RowInput LN_numericRawComponentRowFilterProgram :=
    (projectSecond N_numericRawComponentRowFilterProgram LN_numericRawComponentRowFilterProgram).comp row
  let zero : Program _ _ RowInput N_numericRawComponentRowFilterProgram := constant RowInput N_numericRawComponentRowFilterProgram 0
  let firstEdge := numericImageProgram.comp (ports.fanout zero)
  let firstRoot := numericImageProgram.comp (roots.fanout firstEdge)
  let positive := lessThan.comp
    (zero.fanout ((lengthFramedList N_numericRawComponentRowFilterProgram).comp ports))
  let matchRoot := equal.comp (key.fanout firstRoot)
  let both : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding (fun pair => pair.1 && pair.2)
  exact both.comp (positive.fanout matchRoot)

/-- The root match test keeps nonempty rows in the component. -/
@[simp] theorem numericRawRowRootMatchProgram_run
    (roots : List ℕ) (key : ℕ) (row : NumericRow) :
    numericRawRowRootMatchProgram.run ((roots, key), row) =
      (decide (0 < row.2.length) &&
        decide (key = roots[row.2[0]?.getD 0]?.getD 0)) := by
  simp [numericRawRowRootMatchProgram,
    numericImageProgram]

/-- Filter one complete shore, charging each probe to its physical
row frame and the retained root table. -/
noncomputable def numericRawComponentRowsProgram :
    Program ((List ℕ × ℕ) × List NumericRow)
      (List NumericRow) FilterInput Rows_numericRawComponentRowFilterProgram := by
  let E := prodBitEncoding FilterInput numericRowBitEncoding
  let retained : Program _ _ E FilterInput :=
    projectFirst FilterInput numericRowBitEncoding
  let context : Program _ _ E RootsAndKey :=
    (projectFirst RootsAndKey Rows_numericRawComponentRowFilterProgram).comp retained
  let row : Program _ _ E numericRowBitEncoding :=
    projectSecond FilterInput numericRowBitEncoding
  let predicate := numericRawRowRootMatchProgram.comp
    (context.fanout row)
  exact retainedFramedFilter FilterInput numericRowBitEncoding
    (projectSecond RootsAndKey Rows_numericRawComponentRowFilterProgram) predicate

/-- The component rows program keeps the nonempty rows in the component. -/
@[simp] theorem numericRawComponentRowsProgram_run
    (roots : List ℕ) (key : ℕ)
    (rows : List NumericRow) :
    numericRawComponentRowsProgram.run ((roots, key), rows) =
      rows.filter fun row =>
        decide (0 < row.2.length) &&
          decide (key = roots[row.2[0]?.getD 0]?.getD 0) := by
  simp [numericRawComponentRowsProgram]

/-- Filter both shores of an official numeric code to a requested
component root, while retaining original global edge names. -/
noncomputable def numericRawComponentRowFilterProgram :
    Program (NumericCode × ℕ) NumericCode
      (prodBitEncoding numericCodeBitEncoding N_numericRawComponentRowFilterProgram)
      numericCodeBitEncoding := by
  let input := prodBitEncoding numericCodeBitEncoding N_numericRawComponentRowFilterProgram
  let raw : Program _ _ input numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding N_numericRawComponentRowFilterProgram
  let key : Program _ _ input N_numericRawComponentRowFilterProgram :=
    projectSecond numericCodeBitEncoding N_numericRawComponentRowFilterProgram
  let roots := numericRawEdgeComponentRootRowProgram.comp raw
  let context := roots.fanout key
  let left := numericRawComponentRowsProgram.comp
    (context.fanout ((numericSideProgram false).comp raw))
  let right := numericRawComponentRowsProgram.comp
    (context.fanout ((numericSideProgram true).comp raw))
  exact ((numericCountProgram.comp raw).fanout
    (left.fanout right))

/-- The row filter program keeps the rows of the component. -/
@[simp] theorem numericRawComponentRowFilterProgram_run
    (raw : NumericCode) (key : ℕ) :
    numericRawComponentRowFilterProgram.run (raw, key) =
      let roots := numericRawEdgeComponentRootRowProgram.run raw
      (raw.1,
        ((numericRawComponentRowsProgram.run
          ((roots, key), raw.2.1)),
         (numericRawComponentRowsProgram.run
          ((roots, key), raw.2.2)))) := by
  rfl

end SymPlGH.Bridge
