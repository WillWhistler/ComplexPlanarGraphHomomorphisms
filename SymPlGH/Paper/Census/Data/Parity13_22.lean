module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_978 : (fourCheck (level13.getD 978 ⟨0, []⟩) && threeCheck (level13.getD 978 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_986 : (fourCheck (level13.getD 986 ⟨0, []⟩) && threeCheck (level13.getD 986 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_988 : (fourCheck (level13.getD 988 ⟨0, []⟩) && threeCheck (level13.getD 988 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_997 : (fourCheck (level13.getD 997 ⟨0, []⟩) && threeCheck (level13.getD 997 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1002 : (fourCheck (level13.getD 1002 ⟨0, []⟩) && threeCheck (level13.getD 1002 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1010 : (fourCheck (level13.getD 1010 ⟨0, []⟩) && threeCheck (level13.getD 1010 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1020 : (fourCheck (level13.getD 1020 ⟨0, []⟩) && threeCheck (level13.getD 1020 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1025 : (fourCheck (level13.getD 1025 ⟨0, []⟩) && threeCheck (level13.getD 1025 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1035 : (fourCheck (level13.getD 1035 ⟨0, []⟩) && threeCheck (level13.getD 1035 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1044 : (fourCheck (level13.getD 1044 ⟨0, []⟩) && threeCheck (level13.getD 1044 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
