module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2088 : (fourCheck (level13.getD 2088 ⟨0, []⟩) && threeCheck (level13.getD 2088 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2089 : (fourCheck (level13.getD 2089 ⟨0, []⟩) && threeCheck (level13.getD 2089 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2090 : (fourCheck (level13.getD 2090 ⟨0, []⟩) && threeCheck (level13.getD 2090 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2094 : (fourCheck (level13.getD 2094 ⟨0, []⟩) && threeCheck (level13.getD 2094 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2107 : (fourCheck (level13.getD 2107 ⟨0, []⟩) && threeCheck (level13.getD 2107 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2114 : (fourCheck (level13.getD 2114 ⟨0, []⟩) && threeCheck (level13.getD 2114 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2120 : (fourCheck (level13.getD 2120 ⟨0, []⟩) && threeCheck (level13.getD 2120 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2124 : (fourCheck (level13.getD 2124 ⟨0, []⟩) && threeCheck (level13.getD 2124 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2126 : (fourCheck (level13.getD 2126 ⟨0, []⟩) && threeCheck (level13.getD 2126 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2130 : (fourCheck (level13.getD 2130 ⟨0, []⟩) && threeCheck (level13.getD 2130 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
