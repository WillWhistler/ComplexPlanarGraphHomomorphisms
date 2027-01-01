module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.ParityBig13_1055
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1050 : (fourCheck (level13.getD 1050 ⟨0, []⟩) && threeCheck (level13.getD 1050 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1052 : (fourCheck (level13.getD 1052 ⟨0, []⟩) && threeCheck (level13.getD 1052 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1057 : (fourCheck (level13.getD 1057 ⟨0, []⟩) && threeCheck (level13.getD 1057 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1058 : (fourCheck (level13.getD 1058 ⟨0, []⟩) && threeCheck (level13.getD 1058 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1059 : (fourCheck (level13.getD 1059 ⟨0, []⟩) && threeCheck (level13.getD 1059 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1065 : (fourCheck (level13.getD 1065 ⟨0, []⟩) && threeCheck (level13.getD 1065 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1066 : (fourCheck (level13.getD 1066 ⟨0, []⟩) && threeCheck (level13.getD 1066 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1071 : (fourCheck (level13.getD 1071 ⟨0, []⟩) && threeCheck (level13.getD 1071 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1075 : (fourCheck (level13.getD 1075 ⟨0, []⟩) && threeCheck (level13.getD 1075 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
