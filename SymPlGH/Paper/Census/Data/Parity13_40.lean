module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_1777
public import SymPlGH.Paper.Census.Data.ParityBig13_1805
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1769 : (fourCheck (level13.getD 1769 ⟨0, []⟩) && threeCheck (level13.getD 1769 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1783 : (fourCheck (level13.getD 1783 ⟨0, []⟩) && threeCheck (level13.getD 1783 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1786 : (fourCheck (level13.getD 1786 ⟨0, []⟩) && threeCheck (level13.getD 1786 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1788 : (fourCheck (level13.getD 1788 ⟨0, []⟩) && threeCheck (level13.getD 1788 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1802 : (fourCheck (level13.getD 1802 ⟨0, []⟩) && threeCheck (level13.getD 1802 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1803 : (fourCheck (level13.getD 1803 ⟨0, []⟩) && threeCheck (level13.getD 1803 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1806 : (fourCheck (level13.getD 1806 ⟨0, []⟩) && threeCheck (level13.getD 1806 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1808 : (fourCheck (level13.getD 1808 ⟨0, []⟩) && threeCheck (level13.getD 1808 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
