module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_2391
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2372 : (fourCheck (level13.getD 2372 ⟨0, []⟩) && threeCheck (level13.getD 2372 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2374 : (fourCheck (level13.getD 2374 ⟨0, []⟩) && threeCheck (level13.getD 2374 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2376 : (fourCheck (level13.getD 2376 ⟨0, []⟩) && threeCheck (level13.getD 2376 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2378 : (fourCheck (level13.getD 2378 ⟨0, []⟩) && threeCheck (level13.getD 2378 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2383 : (fourCheck (level13.getD 2383 ⟨0, []⟩) && threeCheck (level13.getD 2383 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2406 : (fourCheck (level13.getD 2406 ⟨0, []⟩) && threeCheck (level13.getD 2406 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2412 : (fourCheck (level13.getD 2412 ⟨0, []⟩) && threeCheck (level13.getD 2412 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2415 : (fourCheck (level13.getD 2415 ⟨0, []⟩) && threeCheck (level13.getD 2415 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2416 : (fourCheck (level13.getD 2416 ⟨0, []⟩) && threeCheck (level13.getD 2416 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
