module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2515 : (fourCheck (level13.getD 2515 ⟨0, []⟩) && threeCheck (level13.getD 2515 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2525 : (fourCheck (level13.getD 2525 ⟨0, []⟩) && threeCheck (level13.getD 2525 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2528 : (fourCheck (level13.getD 2528 ⟨0, []⟩) && threeCheck (level13.getD 2528 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2529 : (fourCheck (level13.getD 2529 ⟨0, []⟩) && threeCheck (level13.getD 2529 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2550 : (fourCheck (level13.getD 2550 ⟨0, []⟩) && threeCheck (level13.getD 2550 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2556 : (fourCheck (level13.getD 2556 ⟨0, []⟩) && threeCheck (level13.getD 2556 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2559 : (fourCheck (level13.getD 2559 ⟨0, []⟩) && threeCheck (level13.getD 2559 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2560 : (fourCheck (level13.getD 2560 ⟨0, []⟩) && threeCheck (level13.getD 2560 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2561 : (fourCheck (level13.getD 2561 ⟨0, []⟩) && threeCheck (level13.getD 2561 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2568 : (fourCheck (level13.getD 2568 ⟨0, []⟩) && threeCheck (level13.getD 2568 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
