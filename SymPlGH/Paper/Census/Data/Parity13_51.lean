module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2236 : (fourCheck (level13.getD 2236 ⟨0, []⟩) && threeCheck (level13.getD 2236 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2239 : (fourCheck (level13.getD 2239 ⟨0, []⟩) && threeCheck (level13.getD 2239 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2240 : (fourCheck (level13.getD 2240 ⟨0, []⟩) && threeCheck (level13.getD 2240 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2243 : (fourCheck (level13.getD 2243 ⟨0, []⟩) && threeCheck (level13.getD 2243 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2245 : (fourCheck (level13.getD 2245 ⟨0, []⟩) && threeCheck (level13.getD 2245 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2255 : (fourCheck (level13.getD 2255 ⟨0, []⟩) && threeCheck (level13.getD 2255 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2257 : (fourCheck (level13.getD 2257 ⟨0, []⟩) && threeCheck (level13.getD 2257 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2264 : (fourCheck (level13.getD 2264 ⟨0, []⟩) && threeCheck (level13.getD 2264 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2269 : (fourCheck (level13.getD 2269 ⟨0, []⟩) && threeCheck (level13.getD 2269 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2270 : (fourCheck (level13.getD 2270 ⟨0, []⟩) && threeCheck (level13.getD 2270 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
