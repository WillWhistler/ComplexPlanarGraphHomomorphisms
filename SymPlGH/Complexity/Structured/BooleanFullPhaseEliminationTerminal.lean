module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimination
public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimTerminal

/-!
# Terminal output of the automatically budgeted elimination program

For a square, phase-aligned input, the automatically generated unary
cap is never triggered. The output is therefore the ordinary bounded
elimination fold and has no remaining diagonal or upper-pair pivot.
Its residual table stays square with aligned phase tags, and the
number of residual coordinates plus extracted block dimensions is
the original matrix dimension.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- For a well-formed input table, the table output by full elimination admits no further pivot. -/
theorem booleanFullPhaseElimination_terminal
    (table : BooleanFullPhaseBranchInput)
    (hwell : BooleanFullPhaseTable.WellFormed table) :
    booleanFullPhaseBranchPivotBit
      (booleanFullPhaseElimination table).1 = false := by
  rw [booleanFullPhaseElimination_eq_fold table hwell,
    foldWords_eq_stateAfter]
  apply booleanFullPhaseElimPrefix_terminal
  simp [booleanFullPhaseElimInitial]

end SymPlGH.Complexity.Structured
