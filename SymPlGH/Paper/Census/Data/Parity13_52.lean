module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2271 : (fourCheck (level13.getD 2271 ⟨0, []⟩) && threeCheck (level13.getD 2271 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2278 : (fourCheck (level13.getD 2278 ⟨0, []⟩) && threeCheck (level13.getD 2278 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2281 : (fourCheck (level13.getD 2281 ⟨0, []⟩) && threeCheck (level13.getD 2281 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2290 : (fourCheck (level13.getD 2290 ⟨0, []⟩) && threeCheck (level13.getD 2290 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2294 : (fourCheck (level13.getD 2294 ⟨0, []⟩) && threeCheck (level13.getD 2294 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2295 : (fourCheck (level13.getD 2295 ⟨0, []⟩) && threeCheck (level13.getD 2295 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2296 : (fourCheck (level13.getD 2296 ⟨0, []⟩) && threeCheck (level13.getD 2296 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2299 : (fourCheck (level13.getD 2299 ⟨0, []⟩) && threeCheck (level13.getD 2299 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2300 : (fourCheck (level13.getD 2300 ⟨0, []⟩) && threeCheck (level13.getD 2300 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2302 : (fourCheck (level13.getD 2302 ⟨0, []⟩) && threeCheck (level13.getD 2302 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
