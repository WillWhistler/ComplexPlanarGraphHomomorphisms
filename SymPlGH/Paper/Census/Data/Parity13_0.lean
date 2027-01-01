module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1 : (fourCheck (level13.getD 1 ⟨0, []⟩) && threeCheck (level13.getD 1 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_3 : (fourCheck (level13.getD 3 ⟨0, []⟩) && threeCheck (level13.getD 3 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_5 : (fourCheck (level13.getD 5 ⟨0, []⟩) && threeCheck (level13.getD 5 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_7 : (fourCheck (level13.getD 7 ⟨0, []⟩) && threeCheck (level13.getD 7 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_10 : (fourCheck (level13.getD 10 ⟨0, []⟩) && threeCheck (level13.getD 10 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_12 : (fourCheck (level13.getD 12 ⟨0, []⟩) && threeCheck (level13.getD 12 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_17 : (fourCheck (level13.getD 17 ⟨0, []⟩) && threeCheck (level13.getD 17 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_18 : (fourCheck (level13.getD 18 ⟨0, []⟩) && threeCheck (level13.getD 18 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_19 : (fourCheck (level13.getD 19 ⟨0, []⟩) && threeCheck (level13.getD 19 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_20 : (fourCheck (level13.getD 20 ⟨0, []⟩) && threeCheck (level13.getD 20 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
