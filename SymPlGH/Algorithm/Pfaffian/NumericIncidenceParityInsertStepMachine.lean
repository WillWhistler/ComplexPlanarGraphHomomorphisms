module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityInsertScan
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityOptionMachine
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Option

/-!
# Standard-machine column update for incidence parity elimination

This is the fixed amount of work performed at one column of triangular
Boolean elimination. All variable-length values are routed by the
framed-list machines; the branch controls are finite Boolean programs.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericIncidenceParityInsertStepMachine.B := boolBitEncoding
open NumericIncidenceParityInsertStepMachine
abbrev NumericIncidenceParityInsertStepMachine.LB := listBitEncoding B
abbrev NumericIncidenceParityInsertStepMachine.R := prodBitEncoding LB B
abbrev NumericIncidenceParityInsertStepMachine.O := optionBitEncoding R
abbrev NumericIncidenceParityInsertStepMachine.BS := listBitEncoding O
abbrev NumericIncidenceParityInsertStepMachine.S := prodBitEncoding R (prodBitEncoding BS B)
abbrev NumericIncidenceParityInsertStepMachine.I := prodBitEncoding S O

noncomputable def selectFrom
    {α β : Type} {inputEncoding : BitEncoding α}
    (outputEncoding : BitEncoding β)
    (condition : Program α Bool inputEncoding B)
    (whenTrue whenFalse : Program α β inputEncoding outputEncoding) :
    Program α β inputEncoding outputEncoding :=
  (selectByBool outputEncoding).comp
    (condition.fanout (whenTrue.fanout whenFalse))

@[simp] theorem selectFrom_run
    {α β : Type} {inputEncoding : BitEncoding α}
    (outputEncoding : BitEncoding β)
    (condition : Program α Bool inputEncoding B)
    (whenTrue whenFalse : Program α β inputEncoding outputEncoding)
    (value : α) :
    (selectFrom outputEncoding condition whenTrue whenFalse).run value =
      if condition.run value then whenTrue.run value else whenFalse.run value := rfl

noncomputable def NumericIncidenceParityInsertStepMachine.notProgram : Program Bool Bool B B :=
  ofFiniteDomain B B (!·)

noncomputable def NumericIncidenceParityInsertStepMachine.andProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun input => input.1 && input.2)

noncomputable def NumericIncidenceParityInsertStepMachine.orProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun input => input.1 || input.2)

noncomputable def NumericIncidenceParityInsertStepMachine.xorProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun input => input.1 ^^ input.2)

/-- The exact scan update has a standard two-tape polynomial-time program.
It is total on arbitrary encoded basis and row words. -/
noncomputable def boolInsertScanStepProgram :
    Program (BoolInsertScanState × Option BoolParityRow)
      BoolInsertScanState I S := by
  let state := projectFirst S O
  let entry := projectSecond S O
  let row := (projectFirst R (prodBitEncoding BS B)).comp state
  let stateTail := (projectSecond R (prodBitEncoding BS B)).comp state
  let emitted := (projectFirst BS B).comp stateTail
  let active := (projectSecond BS B).comp stateTail
  let coeff := (projectFirst LB B).comp row
  let rhs := (projectSecond LB B).comp row
  let bit := (selectFramedListGetD B false).comp
    ((constant I natBitEncoding 0).fanout coeff)
  let tail := (dropFirstFramedList B).comp coeff
  let present := (optionIsSomeProgram R).comp entry
  let pivot := (optionGetD R ([], false)).comp entry
  let pivotCoeff := (projectFirst LB B).comp pivot
  let pivotRhs := (projectSecond LB B).comp pivot
  let useXor := andProgram.comp
    (active.fanout (andProgram.comp (present.fanout bit)))
  let xorCoeff := boolRowXorPaddedProgram.comp (tail.fanout pivotCoeff)
  let nextCoeff := selectFrom LB useXor xorCoeff tail
  let xorRhs := xorProgram.comp (rhs.fanout pivotRhs)
  let nextRhs := selectFrom B useXor xorRhs rhs
  let activeRow := nextCoeff.fanout nextRhs
  let nextRow := selectFrom R active activeRow row
  let insertNew := andProgram.comp
    (active.fanout (andProgram.comp
      (((notProgram.comp present).fanout bit))))
  let newPivot := (optionSomeProgram R).comp (tail.fanout rhs)
  let nextEntry := selectFrom O insertNew newPivot entry
  let nextEmitted := (appendFramedList O).comp
    (emitted.fanout ((singletonFramedList O).comp nextEntry))
  let nextActive := andProgram.comp
    (active.fanout (orProgram.comp
      (present.fanout (notProgram.comp bit))))
  exact (nextRow.fanout (nextEmitted.fanout nextActive)).transport
    (fun input => boolInsertScanStep input.1 input.2)
    (by
      rintro ⟨⟨rowValue, emittedValue, activeValue⟩, entryValue⟩
      rcases rowValue with ⟨coeffValue, rhsValue⟩
      cases activeValue <;> cases entryValue <;>
        cases coeffValue <;> simp [boolInsertScanStep,
          selectFrom, state, entry, row, stateTail, emitted, active,
          coeff, rhs, bit, tail, present, pivot, pivotCoeff,
          pivotRhs, useXor, xorCoeff, nextCoeff, xorRhs,
          nextRhs, activeRow, nextRow, insertNew, newPivot,
          nextEntry, nextEmitted, nextActive, andProgram,
          orProgram, xorProgram, notProgram]
      all_goals split <;> simp_all)

/-- The insertion scan step program computes one step of the insertion scan. -/
@[simp] theorem boolInsertScanStepProgram_run
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    boolInsertScanStepProgram.run (state, entry) =
      boolInsertScanStep state entry := rfl

end SymPlGH.Algorithm.Pfaffian
