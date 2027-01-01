module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1576 : (fourCheck (level13.getD 1576 ⟨0, []⟩) && threeCheck (level13.getD 1576 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1583 : (fourCheck (level13.getD 1583 ⟨0, []⟩) && threeCheck (level13.getD 1583 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1587 : (fourCheck (level13.getD 1587 ⟨0, []⟩) && threeCheck (level13.getD 1587 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1591 : (fourCheck (level13.getD 1591 ⟨0, []⟩) && threeCheck (level13.getD 1591 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1597 : (fourCheck (level13.getD 1597 ⟨0, []⟩) && threeCheck (level13.getD 1597 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1599 : (fourCheck (level13.getD 1599 ⟨0, []⟩) && threeCheck (level13.getD 1599 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1600 : (fourCheck (level13.getD 1600 ⟨0, []⟩) && threeCheck (level13.getD 1600 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1601 : (fourCheck (level13.getD 1601 ⟨0, []⟩) && threeCheck (level13.getD 1601 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1607 : (fourCheck (level13.getD 1607 ⟨0, []⟩) && threeCheck (level13.getD 1607 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1615 : (fourCheck (level13.getD 1615 ⟨0, []⟩) && threeCheck (level13.getD 1615 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
