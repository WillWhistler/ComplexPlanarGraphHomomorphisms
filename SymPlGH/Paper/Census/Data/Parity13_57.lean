module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2461 : (fourCheck (level13.getD 2461 ⟨0, []⟩) && threeCheck (level13.getD 2461 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2466 : (fourCheck (level13.getD 2466 ⟨0, []⟩) && threeCheck (level13.getD 2466 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2475 : (fourCheck (level13.getD 2475 ⟨0, []⟩) && threeCheck (level13.getD 2475 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2483 : (fourCheck (level13.getD 2483 ⟨0, []⟩) && threeCheck (level13.getD 2483 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2488 : (fourCheck (level13.getD 2488 ⟨0, []⟩) && threeCheck (level13.getD 2488 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2498 : (fourCheck (level13.getD 2498 ⟨0, []⟩) && threeCheck (level13.getD 2498 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2500 : (fourCheck (level13.getD 2500 ⟨0, []⟩) && threeCheck (level13.getD 2500 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2504 : (fourCheck (level13.getD 2504 ⟨0, []⟩) && threeCheck (level13.getD 2504 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2506 : (fourCheck (level13.getD 2506 ⟨0, []⟩) && threeCheck (level13.getD 2506 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2510 : (fourCheck (level13.getD 2510 ⟨0, []⟩) && threeCheck (level13.getD 2510 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
