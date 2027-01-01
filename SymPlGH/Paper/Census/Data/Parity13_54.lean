module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2335 : (fourCheck (level13.getD 2335 ⟨0, []⟩) && threeCheck (level13.getD 2335 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2340 : (fourCheck (level13.getD 2340 ⟨0, []⟩) && threeCheck (level13.getD 2340 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2341 : (fourCheck (level13.getD 2341 ⟨0, []⟩) && threeCheck (level13.getD 2341 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2346 : (fourCheck (level13.getD 2346 ⟨0, []⟩) && threeCheck (level13.getD 2346 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2350 : (fourCheck (level13.getD 2350 ⟨0, []⟩) && threeCheck (level13.getD 2350 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2354 : (fourCheck (level13.getD 2354 ⟨0, []⟩) && threeCheck (level13.getD 2354 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2357 : (fourCheck (level13.getD 2357 ⟨0, []⟩) && threeCheck (level13.getD 2357 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2366 : (fourCheck (level13.getD 2366 ⟨0, []⟩) && threeCheck (level13.getD 2366 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2369 : (fourCheck (level13.getD 2369 ⟨0, []⟩) && threeCheck (level13.getD 2369 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2371 : (fourCheck (level13.getD 2371 ⟨0, []⟩) && threeCheck (level13.getD 2371 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
