module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1241 : (fourCheck (level13.getD 1241 ⟨0, []⟩) && threeCheck (level13.getD 1241 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1244 : (fourCheck (level13.getD 1244 ⟨0, []⟩) && threeCheck (level13.getD 1244 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1245 : (fourCheck (level13.getD 1245 ⟨0, []⟩) && threeCheck (level13.getD 1245 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1247 : (fourCheck (level13.getD 1247 ⟨0, []⟩) && threeCheck (level13.getD 1247 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1249 : (fourCheck (level13.getD 1249 ⟨0, []⟩) && threeCheck (level13.getD 1249 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1252 : (fourCheck (level13.getD 1252 ⟨0, []⟩) && threeCheck (level13.getD 1252 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1257 : (fourCheck (level13.getD 1257 ⟨0, []⟩) && threeCheck (level13.getD 1257 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1260 : (fourCheck (level13.getD 1260 ⟨0, []⟩) && threeCheck (level13.getD 1260 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1265 : (fourCheck (level13.getD 1265 ⟨0, []⟩) && threeCheck (level13.getD 1265 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1271 : (fourCheck (level13.getD 1271 ⟨0, []⟩) && threeCheck (level13.getD 1271 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
