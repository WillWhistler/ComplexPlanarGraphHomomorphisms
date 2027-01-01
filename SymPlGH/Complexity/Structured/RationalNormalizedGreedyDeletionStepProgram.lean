module

public import SymPlGH.Complexity.Structured.RationalNormalizedColumnDeletionProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedDimensionDispatchProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedEllipsoidDecisionProgram
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid one-step normalized column deletion

The state keeps the physically shortened equality source and the
surviving original-index list. A proposed deletion acts on both.
The all-dimension feasibility machine queries the shortened source;
the state changes only when that query succeeds.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNormalizedGreedyDeletionStepProgram.QL := listBitEncoding ratBitEncoding
open RationalNormalizedGreedyDeletionStepProgram
abbrev RationalNormalizedGreedyDeletionStepProgram.QLL := listBitEncoding QL
abbrev RationalNormalizedGreedyDeletionStepProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalNormalizedGreedyDeletionStepProgram.NL := listBitEncoding natBitEncoding
abbrev RationalNormalizedGreedyDeletionStepProgram.Basic := prodBitEncoding QLL QL
abbrev RationalNormalizedGreedyDeletionStepProgram.Raw := prodBitEncoding Basic UL
abbrev RationalNormalizedGreedyDeletionStepProgram.State := prodBitEncoding Raw NL
abbrev RationalNormalizedGreedyDeletionStepProgram.Input := prodBitEncoding State natBitEncoding
abbrev RationalNormalizedGreedyDeletionStepProgram.RawValue :=
  (List (List ℚ) × List ℚ) × List Unit
abbrev RationalNormalizedGreedyDeletionStepProgram.StateValue := RawValue × List ℕ

/-- The physical Boolean feasibility decision used after each
proposed column deletion. -/
noncomputable def rationalNormalizedGreedyDeletionOracle :
    Program ((List (List ℚ) × List ℚ) × List Unit)
      Bool Raw boolBitEncoding :=
  rationalNormalizedDimensionDispatchProgram
    rationalNormalizedEllipsoidDecisionProgram

/-- One standard-TM2 greedy step, retaining both the shortened source
and its surviving original-index map. The supplied binary index is a
physical position in the current source. -/
noncomputable def rationalNormalizedGreedyDeletionStepProgram :
    Program (StateValue × ℕ) StateValue Input State := by
  let current := projectFirst State natBitEncoding
  let index := projectSecond State natBitEncoding
  let raw := (projectFirst Raw NL).comp current
  let survivors := (projectSecond Raw NL).comp current
  let shorterRaw := rationalNormalizedColumnDeletionProgram.comp
    (raw.fanout index)
  let shorterSurvivors := (eraseFramedList natBitEncoding).comp
    (index.fanout survivors)
  let candidate := shorterRaw.fanout shorterSurvivors
  let accepted := rationalNormalizedGreedyDeletionOracle.comp shorterRaw
  exact (selectByBool State).comp
    (accepted.fanout (candidate.fanout current))

/-- One greedy step deletes the column when the shortened source is still feasible, and otherwise
    keeps the state. -/
@[simp] theorem rationalNormalizedGreedyDeletionStepProgram_run
    (raw : (List (List ℚ) × List ℚ) × List Unit)
    (survivors : List ℕ) (index : ℕ) :
    rationalNormalizedGreedyDeletionStepProgram.run
        ((raw, survivors), index) =
      if rationalNormalizedGreedyDeletionOracle.run
          (rationalNormalizedColumnDeletionProgram.run
            (raw, index)) then
        (rationalNormalizedColumnDeletionProgram.run
          (raw, index), survivors.eraseIdx index)
      else (raw, survivors) := by
  simp [rationalNormalizedGreedyDeletionStepProgram]

end SymPlGH.Complexity.Structured
