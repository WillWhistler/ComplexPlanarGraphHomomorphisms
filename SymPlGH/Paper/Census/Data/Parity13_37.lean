module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_1628
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1617 : (fourCheck (level13.getD 1617 ⟨0, []⟩) && threeCheck (level13.getD 1617 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1619 : (fourCheck (level13.getD 1619 ⟨0, []⟩) && threeCheck (level13.getD 1619 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1625 : (fourCheck (level13.getD 1625 ⟨0, []⟩) && threeCheck (level13.getD 1625 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1632 : (fourCheck (level13.getD 1632 ⟨0, []⟩) && threeCheck (level13.getD 1632 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1636 : (fourCheck (level13.getD 1636 ⟨0, []⟩) && threeCheck (level13.getD 1636 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1643 : (fourCheck (level13.getD 1643 ⟨0, []⟩) && threeCheck (level13.getD 1643 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1650 : (fourCheck (level13.getD 1650 ⟨0, []⟩) && threeCheck (level13.getD 1650 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1668 : (fourCheck (level13.getD 1668 ⟨0, []⟩) && threeCheck (level13.getD 1668 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1669 : (fourCheck (level13.getD 1669 ⟨0, []⟩) && threeCheck (level13.getD 1669 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
