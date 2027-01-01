module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1188 : (fourCheck (level13.getD 1188 ⟨0, []⟩) && threeCheck (level13.getD 1188 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1191 : (fourCheck (level13.getD 1191 ⟨0, []⟩) && threeCheck (level13.getD 1191 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1192 : (fourCheck (level13.getD 1192 ⟨0, []⟩) && threeCheck (level13.getD 1192 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1195 : (fourCheck (level13.getD 1195 ⟨0, []⟩) && threeCheck (level13.getD 1195 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1205 : (fourCheck (level13.getD 1205 ⟨0, []⟩) && threeCheck (level13.getD 1205 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1207 : (fourCheck (level13.getD 1207 ⟨0, []⟩) && threeCheck (level13.getD 1207 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1212 : (fourCheck (level13.getD 1212 ⟨0, []⟩) && threeCheck (level13.getD 1212 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1218 : (fourCheck (level13.getD 1218 ⟨0, []⟩) && threeCheck (level13.getD 1218 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1222 : (fourCheck (level13.getD 1222 ⟨0, []⟩) && threeCheck (level13.getD 1222 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1236 : (fourCheck (level13.getD 1236 ⟨0, []⟩) && threeCheck (level13.getD 1236 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
