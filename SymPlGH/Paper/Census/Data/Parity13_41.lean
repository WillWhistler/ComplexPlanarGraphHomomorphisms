module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1810 : (fourCheck (level13.getD 1810 ⟨0, []⟩) && threeCheck (level13.getD 1810 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1812 : (fourCheck (level13.getD 1812 ⟨0, []⟩) && threeCheck (level13.getD 1812 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1820 : (fourCheck (level13.getD 1820 ⟨0, []⟩) && threeCheck (level13.getD 1820 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1822 : (fourCheck (level13.getD 1822 ⟨0, []⟩) && threeCheck (level13.getD 1822 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1831 : (fourCheck (level13.getD 1831 ⟨0, []⟩) && threeCheck (level13.getD 1831 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1833 : (fourCheck (level13.getD 1833 ⟨0, []⟩) && threeCheck (level13.getD 1833 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1835 : (fourCheck (level13.getD 1835 ⟨0, []⟩) && threeCheck (level13.getD 1835 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1836 : (fourCheck (level13.getD 1836 ⟨0, []⟩) && threeCheck (level13.getD 1836 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1839 : (fourCheck (level13.getD 1839 ⟨0, []⟩) && threeCheck (level13.getD 1839 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1842 : (fourCheck (level13.getD 1842 ⟨0, []⟩) && threeCheck (level13.getD 1842 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
