module

public import SymPlGH.Decision.Run.SheetReject
public import SymPlGH.Decision.Run.SheetRunProg
public import SymPlGH.Decision.Run.Stage

/-!
# The sheet stage

Lemmas 25.1 and 45.3: from the code of a lifted edge to the code of its zero sheet.

* `sheetStage grid forward reverse`: the stage. A rejection means that the
  edge has no reduced presentation in its mode, hence is hard by the Grid
  theorem (`grid`); a success is the code of the zero sheet of a reduced
  presentation, which is a sheet with transfers both ways (`forward`,
  `reverse`).
* `sheetCodeAdmissible`: the admissibility test of sheet codes, computable;
  a code passing it denotes a sheet, with no assumption on the code
  (`sheetCodeAdmissible_sound`), and every output of the stage passes it
  (`sheetStage_admissible`), so every output denotes a sheet
  (`sheetStage_out`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Assembly

/-- **The sheet stage.** -/
def sheetStage (grid : GridStructure) (forward : ZeroSheetForward) (reverse : ZeroSheetReverse) :
    Stage SheetCode SheetCode Denotes Denotes EdgeProblem.Lifted EdgeProblem.IsSheet where
  run := Sheet.run
  computable := Sheet.Prog.run_computable
  reject _ _ hD lifted h := Sheet.sheet_reject grid hD lifted h
  step _ _ hD lifted _ h := Sheet.sheet_step forward reverse hD lifted h

/-- **The admissibility test of sheet codes**: the code is the code of a
periodic lift in its mode, with roots of unity of order dividing
`2 · torsionExp (degBound vars)`. -/
def sheetCodeAdmissible : SheetCode → Bool := Sheet.gate

/-- Every output of the sheet stage is admissible. -/
theorem sheetStage_admissible (grid : GridStructure) (forward : ZeroSheetForward)
    (reverse : ZeroSheetReverse) (b c : SheetCode)
    (h : (sheetStage grid forward reverse).run b = some c) : sheetCodeAdmissible c = true :=
  Sheet.gate_of_run h

end SymPlGH.Decision.Run
