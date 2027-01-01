module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_2421
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_2418 : (fourCheck (level13.getD 2418 ⟨0, []⟩) && threeCheck (level13.getD 2418 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2426 : (fourCheck (level13.getD 2426 ⟨0, []⟩) && threeCheck (level13.getD 2426 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2428 : (fourCheck (level13.getD 2428 ⟨0, []⟩) && threeCheck (level13.getD 2428 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2444 : (fourCheck (level13.getD 2444 ⟨0, []⟩) && threeCheck (level13.getD 2444 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2445 : (fourCheck (level13.getD 2445 ⟨0, []⟩) && threeCheck (level13.getD 2445 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2446 : (fourCheck (level13.getD 2446 ⟨0, []⟩) && threeCheck (level13.getD 2446 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2449 : (fourCheck (level13.getD 2449 ⟨0, []⟩) && threeCheck (level13.getD 2449 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2452 : (fourCheck (level13.getD 2452 ⟨0, []⟩) && threeCheck (level13.getD 2452 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_2459 : (fourCheck (level13.getD 2459 ⟨0, []⟩) && threeCheck (level13.getD 2459 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
