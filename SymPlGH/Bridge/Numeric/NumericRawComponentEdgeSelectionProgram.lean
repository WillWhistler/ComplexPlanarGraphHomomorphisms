module

public import SymPlGH.Bridge.Numeric.NumericRawComponentRowFilterProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.RetainedWordRow


/-!
# Source-paid edge selection and dense component edge names

The selected edge row is read from physical frames and exact printed
component labels. An inverse lookup table maps each old edge name to
its position in the selected row. Absent old edges receive the
selected-row length as a total-program default; only retained rows
can use the resulting dense names in a well-formed component.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_numericRawComponentEdgeSelectionProgram := natBitEncoding
abbrev LN_numericRawComponentEdgeSelectionProgram := listBitEncoding N_numericRawComponentEdgeSelectionProgram
abbrev NumericRawComponentEdgeSelectionProgram.RootsAndKey := prodBitEncoding LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram
open NumericRawComponentEdgeSelectionProgram

/-- Old edge positions whose printed root equals the requested
root, in original edge order. -/
noncomputable def numericRawComponentEdgePositionsProgram :
    Program (List ℕ × ℕ) (List ℕ) RootsAndKey LN_numericRawComponentEdgeSelectionProgram := by
  let request := prodBitEncoding RootsAndKey N_numericRawComponentEdgeSelectionProgram
  let context : Program _ _ request RootsAndKey :=
    projectFirst RootsAndKey N_numericRawComponentEdgeSelectionProgram
  let edge : Program _ _ request N_numericRawComponentEdgeSelectionProgram :=
    projectSecond RootsAndKey N_numericRawComponentEdgeSelectionProgram
  let roots : Program _ _ request LN_numericRawComponentEdgeSelectionProgram :=
    (projectFirst LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram).comp context
  let key : Program _ _ request N_numericRawComponentEdgeSelectionProgram :=
    (projectSecond LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram).comp context
  let root := numericImageProgram.comp (roots.fanout edge)
  let predicate := equal.comp (key.fanout root)
  let frames := numericFramedIndexRowProgram.comp
    (projectFirst LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram)
  exact retainedFramedFilter RootsAndKey N_numericRawComponentEdgeSelectionProgram frames predicate

/-- The edge positions program lists the edges of the component. -/
@[simp] theorem numericRawComponentEdgePositionsProgram_run
    (roots : List ℕ) (key : ℕ) :
    numericRawComponentEdgePositionsProgram.run (roots, key) =
      (List.range roots.length).filter fun edge =>
        decide (key = roots[edge]?.getD 0) := by
  simp [numericRawComponentEdgePositionsProgram,
    numericFramedIndexRowProgram_run,
    numericImageProgram]

/-- Image of each original edge in the selected component's dense
edge row; an omitted edge maps to the selected-row length. -/
noncomputable def numericRawComponentInverseEdgeTableProgram :
    Program (List ℕ × ℕ) (List ℕ) RootsAndKey LN_numericRawComponentEdgeSelectionProgram := by
  let selected := numericRawComponentEdgePositionsProgram
  let frames := numericFramedIndexRowProgram.comp
    (projectFirst LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram)
  let client : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram) N_numericRawComponentEdgeSelectionProgram :=
    (firstIndexFramedList N_numericRawComponentEdgeSelectionProgram).comp (swapProduct LN_numericRawComponentEdgeSelectionProgram N_numericRawComponentEdgeSelectionProgram)
  exact (retainedWordRow client).comp (selected.fanout frames)

/-- The inverse edge table lists, for each edge index below the number of roots, its first position
    in the component edge positions. -/
@[simp] theorem numericRawComponentInverseEdgeTableProgram_run
    (roots : List ℕ) (key : ℕ) :
    numericRawComponentInverseEdgeTableProgram.run (roots, key) =
      (List.range roots.length).map fun edge =>
        (numericRawComponentEdgePositionsProgram.run
          (roots, key)).idxOf edge := by
  simp [numericRawComponentInverseEdgeTableProgram,
    numericFramedIndexRowProgram_run]

/-- The complete numeric component extraction: remove other
positive-arity rows, map original edge IDs to dense local IDs, and
set the local count to the number of selected edges. -/
noncomputable def numericRawComponentCodeProgram :
    Program (NumericCode × ℕ) NumericCode
      (prodBitEncoding numericCodeBitEncoding N_numericRawComponentEdgeSelectionProgram)
      numericCodeBitEncoding := by
  let input := prodBitEncoding numericCodeBitEncoding N_numericRawComponentEdgeSelectionProgram
  let raw : Program _ _ input numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding N_numericRawComponentEdgeSelectionProgram
  let key : Program _ _ input N_numericRawComponentEdgeSelectionProgram :=
    projectSecond numericCodeBitEncoding N_numericRawComponentEdgeSelectionProgram
  let roots := numericRawEdgeComponentRootRowProgram.comp raw
  let context := roots.fanout key
  let selected := numericRawComponentEdgePositionsProgram.comp context
  let images := numericRawComponentInverseEdgeTableProgram.comp context
  let filtered := numericRawComponentRowFilterProgram
  let relabeled := numericCodeRelabelProgram.comp
    (images.fanout filtered)
  let count := (lengthFramedList N_numericRawComponentEdgeSelectionProgram).comp selected
  let left := (numericSideProgram false).comp relabeled
  let right := (numericSideProgram true).comp relabeled
  exact count.fanout (left.fanout right)

private theorem numericCodeRelabelProgram_run
    (images : List ℕ) (raw : NumericCode) :
    numericCodeRelabelProgram.run (images, raw) =
      raw.relabel images := rfl

/-- The component code program restricts the code to the component. -/
@[simp] theorem numericRawComponentCodeProgram_run
    (raw : NumericCode) (key : ℕ) :
    numericRawComponentCodeProgram.run (raw, key) =
      let roots := numericRawEdgeComponentRootRowProgram.run raw
      let selected := numericRawComponentEdgePositionsProgram.run
        (roots, key)
      let images := numericRawComponentInverseEdgeTableProgram.run
        (roots, key)
      let filtered := numericRawComponentRowFilterProgram.run
        (raw, key)
      (selected.length,
        ((filtered.relabel images).2.1,
          (filtered.relabel images).2.2)) := by
  simp only [numericRawComponentCodeProgram, Program.fanout_run,
    Program.comp_run, projectFirst_run, projectSecond_run,
    numericCodeRelabelProgram_run, lengthFramedList_run]
  rfl

end SymPlGH.Bridge
