module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_394 : (fourCheck (level13.getD 394 ⟨0, []⟩) && threeCheck (level13.getD 394 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_395 : (fourCheck (level13.getD 395 ⟨0, []⟩) && threeCheck (level13.getD 395 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_403 : (fourCheck (level13.getD 403 ⟨0, []⟩) && threeCheck (level13.getD 403 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_407 : (fourCheck (level13.getD 407 ⟨0, []⟩) && threeCheck (level13.getD 407 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_408 : (fourCheck (level13.getD 408 ⟨0, []⟩) && threeCheck (level13.getD 408 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_411 : (fourCheck (level13.getD 411 ⟨0, []⟩) && threeCheck (level13.getD 411 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_416 : (fourCheck (level13.getD 416 ⟨0, []⟩) && threeCheck (level13.getD 416 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_421 : (fourCheck (level13.getD 421 ⟨0, []⟩) && threeCheck (level13.getD 421 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_426 : (fourCheck (level13.getD 426 ⟨0, []⟩) && threeCheck (level13.getD 426 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_428 : (fourCheck (level13.getD 428 ⟨0, []⟩) && threeCheck (level13.getD 428 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
