module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1504 : (fourCheck (level13.getD 1504 ⟨0, []⟩) && threeCheck (level13.getD 1504 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1505 : (fourCheck (level13.getD 1505 ⟨0, []⟩) && threeCheck (level13.getD 1505 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1508 : (fourCheck (level13.getD 1508 ⟨0, []⟩) && threeCheck (level13.getD 1508 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1512 : (fourCheck (level13.getD 1512 ⟨0, []⟩) && threeCheck (level13.getD 1512 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1517 : (fourCheck (level13.getD 1517 ⟨0, []⟩) && threeCheck (level13.getD 1517 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1521 : (fourCheck (level13.getD 1521 ⟨0, []⟩) && threeCheck (level13.getD 1521 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1525 : (fourCheck (level13.getD 1525 ⟨0, []⟩) && threeCheck (level13.getD 1525 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1526 : (fourCheck (level13.getD 1526 ⟨0, []⟩) && threeCheck (level13.getD 1526 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1529 : (fourCheck (level13.getD 1529 ⟨0, []⟩) && threeCheck (level13.getD 1529 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1538 : (fourCheck (level13.getD 1538 ⟨0, []⟩) && threeCheck (level13.getD 1538 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
