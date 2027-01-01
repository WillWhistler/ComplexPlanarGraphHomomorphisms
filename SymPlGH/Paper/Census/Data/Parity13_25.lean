module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1132 : (fourCheck (level13.getD 1132 ⟨0, []⟩) && threeCheck (level13.getD 1132 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1140 : (fourCheck (level13.getD 1140 ⟨0, []⟩) && threeCheck (level13.getD 1140 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1144 : (fourCheck (level13.getD 1144 ⟨0, []⟩) && threeCheck (level13.getD 1144 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1159 : (fourCheck (level13.getD 1159 ⟨0, []⟩) && threeCheck (level13.getD 1159 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1160 : (fourCheck (level13.getD 1160 ⟨0, []⟩) && threeCheck (level13.getD 1160 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1166 : (fourCheck (level13.getD 1166 ⟨0, []⟩) && threeCheck (level13.getD 1166 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1168 : (fourCheck (level13.getD 1168 ⟨0, []⟩) && threeCheck (level13.getD 1168 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1176 : (fourCheck (level13.getD 1176 ⟨0, []⟩) && threeCheck (level13.getD 1176 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1177 : (fourCheck (level13.getD 1177 ⟨0, []⟩) && threeCheck (level13.getD 1177 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1186 : (fourCheck (level13.getD 1186 ⟨0, []⟩) && threeCheck (level13.getD 1186 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
