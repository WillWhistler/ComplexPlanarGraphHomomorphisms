module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1877 : (fourCheck (level13.getD 1877 ⟨0, []⟩) && threeCheck (level13.getD 1877 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1883 : (fourCheck (level13.getD 1883 ⟨0, []⟩) && threeCheck (level13.getD 1883 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1885 : (fourCheck (level13.getD 1885 ⟨0, []⟩) && threeCheck (level13.getD 1885 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1886 : (fourCheck (level13.getD 1886 ⟨0, []⟩) && threeCheck (level13.getD 1886 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1887 : (fourCheck (level13.getD 1887 ⟨0, []⟩) && threeCheck (level13.getD 1887 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1899 : (fourCheck (level13.getD 1899 ⟨0, []⟩) && threeCheck (level13.getD 1899 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1900 : (fourCheck (level13.getD 1900 ⟨0, []⟩) && threeCheck (level13.getD 1900 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1908 : (fourCheck (level13.getD 1908 ⟨0, []⟩) && threeCheck (level13.getD 1908 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1912 : (fourCheck (level13.getD 1912 ⟨0, []⟩) && threeCheck (level13.getD 1912 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1913 : (fourCheck (level13.getD 1913 ⟨0, []⟩) && threeCheck (level13.getD 1913 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
