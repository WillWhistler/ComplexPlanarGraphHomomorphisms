module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1845 : (fourCheck (level13.getD 1845 ⟨0, []⟩) && threeCheck (level13.getD 1845 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1847 : (fourCheck (level13.getD 1847 ⟨0, []⟩) && threeCheck (level13.getD 1847 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1849 : (fourCheck (level13.getD 1849 ⟨0, []⟩) && threeCheck (level13.getD 1849 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1852 : (fourCheck (level13.getD 1852 ⟨0, []⟩) && threeCheck (level13.getD 1852 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1856 : (fourCheck (level13.getD 1856 ⟨0, []⟩) && threeCheck (level13.getD 1856 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1857 : (fourCheck (level13.getD 1857 ⟨0, []⟩) && threeCheck (level13.getD 1857 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1866 : (fourCheck (level13.getD 1866 ⟨0, []⟩) && threeCheck (level13.getD 1866 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1867 : (fourCheck (level13.getD 1867 ⟨0, []⟩) && threeCheck (level13.getD 1867 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1869 : (fourCheck (level13.getD 1869 ⟨0, []⟩) && threeCheck (level13.getD 1869 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1873 : (fourCheck (level13.getD 1873 ⟨0, []⟩) && threeCheck (level13.getD 1873 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
