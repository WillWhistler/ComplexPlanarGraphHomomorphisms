module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1541 : (fourCheck (level13.getD 1541 ⟨0, []⟩) && threeCheck (level13.getD 1541 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1542 : (fourCheck (level13.getD 1542 ⟨0, []⟩) && threeCheck (level13.getD 1542 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1544 : (fourCheck (level13.getD 1544 ⟨0, []⟩) && threeCheck (level13.getD 1544 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1550 : (fourCheck (level13.getD 1550 ⟨0, []⟩) && threeCheck (level13.getD 1550 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1551 : (fourCheck (level13.getD 1551 ⟨0, []⟩) && threeCheck (level13.getD 1551 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1555 : (fourCheck (level13.getD 1555 ⟨0, []⟩) && threeCheck (level13.getD 1555 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1556 : (fourCheck (level13.getD 1556 ⟨0, []⟩) && threeCheck (level13.getD 1556 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1562 : (fourCheck (level13.getD 1562 ⟨0, []⟩) && threeCheck (level13.getD 1562 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1567 : (fourCheck (level13.getD 1567 ⟨0, []⟩) && threeCheck (level13.getD 1567 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1570 : (fourCheck (level13.getD 1570 ⟨0, []⟩) && threeCheck (level13.getD 1570 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
