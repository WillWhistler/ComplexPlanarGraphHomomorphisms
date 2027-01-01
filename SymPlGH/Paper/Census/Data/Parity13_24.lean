module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1080 : (fourCheck (level13.getD 1080 ⟨0, []⟩) && threeCheck (level13.getD 1080 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1084 : (fourCheck (level13.getD 1084 ⟨0, []⟩) && threeCheck (level13.getD 1084 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1085 : (fourCheck (level13.getD 1085 ⟨0, []⟩) && threeCheck (level13.getD 1085 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1086 : (fourCheck (level13.getD 1086 ⟨0, []⟩) && threeCheck (level13.getD 1086 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1095 : (fourCheck (level13.getD 1095 ⟨0, []⟩) && threeCheck (level13.getD 1095 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1105 : (fourCheck (level13.getD 1105 ⟨0, []⟩) && threeCheck (level13.getD 1105 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1109 : (fourCheck (level13.getD 1109 ⟨0, []⟩) && threeCheck (level13.getD 1109 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1110 : (fourCheck (level13.getD 1110 ⟨0, []⟩) && threeCheck (level13.getD 1110 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1124 : (fourCheck (level13.getD 1124 ⟨0, []⟩) && threeCheck (level13.getD 1124 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1126 : (fourCheck (level13.getD 1126 ⟨0, []⟩) && threeCheck (level13.getD 1126 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
