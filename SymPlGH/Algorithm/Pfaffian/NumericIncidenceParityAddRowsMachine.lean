module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityInsertMachine
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Standard-machine iteration of parity-row insertion

The host carries an optional triangular basis. Failure is absorbing, and
each successful insertion increases the encoded basis by at most one
input row. This supplies a linear prefix-state bound for the outer fold.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericIncidenceParityAddRowsMachine.B := boolBitEncoding
open NumericIncidenceParityAddRowsMachine
abbrev NumericIncidenceParityAddRowsMachine.LB := listBitEncoding B
abbrev NumericIncidenceParityAddRowsMachine.R := prodBitEncoding LB B
abbrev NumericIncidenceParityAddRowsMachine.O := optionBitEncoding R
abbrev NumericIncidenceParityAddRowsMachine.BS := listBitEncoding O
abbrev NumericIncidenceParityAddRowsMachine.OB := optionBitEncoding BS
abbrev NumericIncidenceParityAddRowsMachine.LR := listBitEncoding R
abbrev NumericIncidenceParityAddRowsMachine.I := prodBitEncoding OB R

/-- Add one equation to an optional triangular basis. -/
def boolAddRowsOptionStep
    (input : Option BoolParityBasis × BoolParityRow) :
    Option BoolParityBasis :=
  input.1.bind fun basis => boolInsertScan basis input.2

/-- One outer-fold update compiled from insertion, option tags, and a
generic Boolean selector. -/
noncomputable def boolAddRowsOptionStepProgram :
    Program (Option BoolParityBasis × BoolParityRow)
      (Option BoolParityBasis) I OB := by
  let old := projectFirst OB R
  let row := projectSecond OB R
  let present := (optionIsSomeProgram BS).comp old
  let basis := (optionGetD BS []).comp old
  let inserted := boolInsertScanProgram.comp (basis.fanout row)
  exact ((selectByBool OB).comp
    (present.fanout (inserted.fanout old))).transport
      boolAddRowsOptionStep
      (by
        rintro ⟨oldValue, rowValue⟩
        cases oldValue <;>
          simp [boolAddRowsOptionStep, old, row,
            present, basis, inserted])

/-- The row-addition step program computes the optional row-addition step. -/
@[simp] theorem boolAddRowsOptionStepProgram_run
    (state : Option BoolParityBasis) (row : BoolParityRow) :
    boolAddRowsOptionStepProgram.run (state, row) =
      boolAddRowsOptionStep (state, row) := rfl

private theorem boolAddRowsOptionStep_size_le
    (state : Option BoolParityBasis) (row : BoolParityRow) :
    OB.size (boolAddRowsOptionStep (state, row)) ≤
      OB.size state + 2 * R.size row + 2 := by
  cases state with
  | none =>
      simp [boolAddRowsOptionStep]
  | some basis =>
      cases h : boolInsertScan basis row with
      | none =>
          simp [boolAddRowsOptionStep, h]
      | some result =>
          have hsize := boolInsertScan_some_size_le
            basis row result h
          change BS.size result ≤
            BS.size basis + 2 * R.size row + 2 at hsize
          simp only [boolAddRowsOptionStep,
            Option.bind_some, h,
            optionBitEncoding_size_some]
          omega

private theorem rowList_cons_size
    (row : BoolParityRow) (rows : List BoolParityRow) :
    LR.size (row :: rows) =
      LR.size rows + 2 * R.size row + 2 := by
  simp [listBitEncoding_size, listEncodingTokenCount]
  omega

private theorem boolAddRowsOptionFold_size_le
    (state : Option BoolParityBasis)
    (rows : List BoolParityRow) :
    OB.size (rows.foldl
      (fun current row => boolAddRowsOptionStep (current, row)) state) ≤
      OB.size state + LR.size rows := by
  induction rows generalizing state with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount]
  | cons row rest ih =>
      simp only [List.foldl_cons]
      have h := ih (boolAddRowsOptionStep (state, row))
      have hstep := boolAddRowsOptionStep_size_le state row
      rw [rowList_cons_size]
      omega

theorem boolAddRowsOptionStep_prefixSizeBound :
    IntermediateStateSizeBound OB R
      boolAddRowsOptionStepProgram.run (monomialMajorant 1 1) := by
  intro initial entries consumed remaining hprefix
  let n := (inputEncoding OB R).size (initial, entries)
  have hn : n = 2 * OB.size initial + 1 + LR.size entries := by
    simp [n]
  have hprefixSize : LR.size consumed ≤ LR.size entries := by
    have h := listBitEncoding_size_take_le R entries consumed.length
    rw [hprefix] at h
    simpa [hprefix] using h
  have hfold := boolAddRowsOptionFold_size_le initial consumed
  simp only [stateAfter, monomialMajorant_eval,
    boolAddRowsOptionStepProgram_run, one_mul, pow_one]
  change OB.size (consumed.foldl
      (fun current row => boolAddRowsOptionStep (current, row)) initial) ≤
    n + 1
  omega

/-- Standard two-tape polynomial-time iteration of all parity rows,
starting from any optional basis word. -/
noncomputable def boolAddRowsOptionProgram :
    Program (Option BoolParityBasis × List BoolParityRow)
      (Option BoolParityBasis)
      (prodBitEncoding OB LR) OB := by
  exact (threadedListFold OB R boolAddRowsOptionStepProgram
    1 1 boolAddRowsOptionStep_prefixSizeBound).transport
      (fun input => input.2.foldl
        (fun state row => boolAddRowsOptionStep (state, row)) input.1)
      (by
        rintro ⟨state, rows⟩
        rfl)

/-- The row insertion program is the left fold of single-row insertion over the rows. -/
@[simp] theorem boolAddRowsOptionProgram_run
    (state : Option BoolParityBasis) (rows : List BoolParityRow) :
    boolAddRowsOptionProgram.run (state, rows) =
      rows.foldl (fun current row =>
        boolAddRowsOptionStep (current, row)) state := rfl

end SymPlGH.Algorithm.Pfaffian
