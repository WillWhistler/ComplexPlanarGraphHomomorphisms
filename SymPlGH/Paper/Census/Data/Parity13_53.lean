module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2307 : (fourCheck (level13.getD 2307 ⟨0, []⟩) && threeCheck (level13.getD 2307 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2314 : (fourCheck (level13.getD 2314 ⟨0, []⟩) && threeCheck (level13.getD 2314 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2315 : (fourCheck (level13.getD 2315 ⟨0, []⟩) && threeCheck (level13.getD 2315 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2316 : (fourCheck (level13.getD 2316 ⟨0, []⟩) && threeCheck (level13.getD 2316 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2317 : (fourCheck (level13.getD 2317 ⟨0, []⟩) && threeCheck (level13.getD 2317 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2318 : (fourCheck (level13.getD 2318 ⟨0, []⟩) && threeCheck (level13.getD 2318 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2319 : (fourCheck (level13.getD 2319 ⟨0, []⟩) && threeCheck (level13.getD 2319 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2320 : (fourCheck (level13.getD 2320 ⟨0, []⟩) && threeCheck (level13.getD 2320 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2324 : (fourCheck (level13.getD 2324 ⟨0, []⟩) && threeCheck (level13.getD 2324 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2326 : (fourCheck (level13.getD 2326 ⟨0, []⟩) && threeCheck (level13.getD 2326 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
