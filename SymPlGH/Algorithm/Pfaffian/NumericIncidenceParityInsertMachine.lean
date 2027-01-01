module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityInsertBound
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Standard-machine triangular insertion

The insertion scan is a quadratic-state threaded fold over the physical
basis entries. Its final Boolean residual test determines inconsistency.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericIncidenceParityInsertMachine.B := boolBitEncoding
open NumericIncidenceParityInsertMachine
abbrev NumericIncidenceParityInsertMachine.LB := listBitEncoding B
abbrev NumericIncidenceParityInsertMachine.R := prodBitEncoding LB B
abbrev NumericIncidenceParityInsertMachine.O := optionBitEncoding R
abbrev NumericIncidenceParityInsertMachine.BS := listBitEncoding O
abbrev NumericIncidenceParityInsertMachine.S := prodBitEncoding R (prodBitEncoding BS B)
abbrev BI := prodBitEncoding BS R

noncomputable def NumericIncidenceParityInsertMachine.andProgram :
    Program (Bool × Bool) Bool (prodBitEncoding B B) B :=
  ofFiniteDomain _ _ (fun input => input.1 && input.2)

noncomputable def boolInsertScanFinishProgram :
    Program BoolInsertScanState (Option BoolParityBasis)
      S (optionBitEncoding BS) := by
  let row := projectFirst R (prodBitEncoding BS B)
  let tail := projectSecond R (prodBitEncoding BS B)
  let emitted := (projectFirst BS B).comp tail
  let active := (projectSecond BS B).comp tail
  let rhs := (projectSecond LB B).comp row
  let bad := andProgram.comp (active.fanout rhs)
  let absent := constant S (optionBitEncoding BS) none
  let present := (optionSomeProgram BS).comp emitted
  exact ((selectByBool (optionBitEncoding BS)).comp
    (bad.fanout (absent.fanout present))).transport
      boolInsertScanFinish
      (by
        rintro ⟨rowValue, emittedValue, activeValue⟩
        rcases rowValue with ⟨coeff, rhsValue⟩
        cases activeValue <;> cases rhsValue <;>
          simp [boolInsertScanFinish, row, tail, emitted,
            active, rhs, bad, absent, present, andProgram])

@[simp] theorem boolInsertScanFinishProgram_run
    (state : BoolInsertScanState) :
    boolInsertScanFinishProgram.run state =
      boolInsertScanFinish state := rfl

/-- Complete standard two-tape polynomial-time insertion of one equation
in a triangular Boolean basis. The program is total on arbitrary row and
basis words. -/
noncomputable def boolInsertScanProgram :
    Program (BoolParityBasis × BoolParityRow)
      (Option BoolParityBasis) BI (optionBitEncoding BS) := by
  let basis := projectFirst BS R
  let row := projectSecond BS R
  let empty := constant BI BS []
  let active := constant BI B true
  let initial := row.fanout (empty.fanout active)
  let loop := threadedListFold S O boolInsertScanStepProgram 20 2
    boolInsertScanStep_prefixSizeBound
  let scanned := loop.comp (initial.fanout basis)
  exact (boolInsertScanFinishProgram.comp scanned).transport
    (fun input => boolInsertScan input.1 input.2)
    (by
      rintro ⟨basisValue, rowValue⟩
      simp [boolInsertScan, scanned, loop, initial,
        basis, row, empty, active, foldWords_eq_stateAfter,
        stateAfter])

/-- The insert-scan program computes the insert scan of a row into a parity basis. -/
@[simp] theorem boolInsertScanProgram_run
    (basis : BoolParityBasis) (row : BoolParityRow) :
    boolInsertScanProgram.run (basis, row) =
      boolInsertScan basis row := rfl

end SymPlGH.Algorithm.Pfaffian
