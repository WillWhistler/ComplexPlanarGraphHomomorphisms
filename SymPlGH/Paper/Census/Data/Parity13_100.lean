module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_4219 : (fourCheck (level13.getD 4219 ⟨0, []⟩) && threeCheck (level13.getD 4219 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4222 : (fourCheck (level13.getD 4222 ⟨0, []⟩) && threeCheck (level13.getD 4222 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4223 : (fourCheck (level13.getD 4223 ⟨0, []⟩) && threeCheck (level13.getD 4223 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4232 : (fourCheck (level13.getD 4232 ⟨0, []⟩) && threeCheck (level13.getD 4232 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4233 : (fourCheck (level13.getD 4233 ⟨0, []⟩) && threeCheck (level13.getD 4233 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4236 : (fourCheck (level13.getD 4236 ⟨0, []⟩) && threeCheck (level13.getD 4236 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4237 : (fourCheck (level13.getD 4237 ⟨0, []⟩) && threeCheck (level13.getD 4237 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4245 : (fourCheck (level13.getD 4245 ⟨0, []⟩) && threeCheck (level13.getD 4245 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4249 : (fourCheck (level13.getD 4249 ⟨0, []⟩) && threeCheck (level13.getD 4249 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_4258 : (fourCheck (level13.getD 4258 ⟨0, []⟩) && threeCheck (level13.getD 4258 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
