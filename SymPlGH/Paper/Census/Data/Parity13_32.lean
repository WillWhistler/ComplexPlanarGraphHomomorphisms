module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1427 : (fourCheck (level13.getD 1427 ⟨0, []⟩) && threeCheck (level13.getD 1427 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1428 : (fourCheck (level13.getD 1428 ⟨0, []⟩) && threeCheck (level13.getD 1428 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1431 : (fourCheck (level13.getD 1431 ⟨0, []⟩) && threeCheck (level13.getD 1431 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1437 : (fourCheck (level13.getD 1437 ⟨0, []⟩) && threeCheck (level13.getD 1437 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1438 : (fourCheck (level13.getD 1438 ⟨0, []⟩) && threeCheck (level13.getD 1438 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1448 : (fourCheck (level13.getD 1448 ⟨0, []⟩) && threeCheck (level13.getD 1448 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1452 : (fourCheck (level13.getD 1452 ⟨0, []⟩) && threeCheck (level13.getD 1452 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1453 : (fourCheck (level13.getD 1453 ⟨0, []⟩) && threeCheck (level13.getD 1453 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1461 : (fourCheck (level13.getD 1461 ⟨0, []⟩) && threeCheck (level13.getD 1461 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1465 : (fourCheck (level13.getD 1465 ⟨0, []⟩) && threeCheck (level13.getD 1465 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
