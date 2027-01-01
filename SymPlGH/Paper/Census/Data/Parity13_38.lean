module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1670 : (fourCheck (level13.getD 1670 ⟨0, []⟩) && threeCheck (level13.getD 1670 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1672 : (fourCheck (level13.getD 1672 ⟨0, []⟩) && threeCheck (level13.getD 1672 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1674 : (fourCheck (level13.getD 1674 ⟨0, []⟩) && threeCheck (level13.getD 1674 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1676 : (fourCheck (level13.getD 1676 ⟨0, []⟩) && threeCheck (level13.getD 1676 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1677 : (fourCheck (level13.getD 1677 ⟨0, []⟩) && threeCheck (level13.getD 1677 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1680 : (fourCheck (level13.getD 1680 ⟨0, []⟩) && threeCheck (level13.getD 1680 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1681 : (fourCheck (level13.getD 1681 ⟨0, []⟩) && threeCheck (level13.getD 1681 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1688 : (fourCheck (level13.getD 1688 ⟨0, []⟩) && threeCheck (level13.getD 1688 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1695 : (fourCheck (level13.getD 1695 ⟨0, []⟩) && threeCheck (level13.getD 1695 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1696 : (fourCheck (level13.getD 1696 ⟨0, []⟩) && threeCheck (level13.getD 1696 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
