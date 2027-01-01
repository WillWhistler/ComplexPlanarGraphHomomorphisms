module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1272 : (fourCheck (level13.getD 1272 ⟨0, []⟩) && threeCheck (level13.getD 1272 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1273 : (fourCheck (level13.getD 1273 ⟨0, []⟩) && threeCheck (level13.getD 1273 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1274 : (fourCheck (level13.getD 1274 ⟨0, []⟩) && threeCheck (level13.getD 1274 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1280 : (fourCheck (level13.getD 1280 ⟨0, []⟩) && threeCheck (level13.getD 1280 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1284 : (fourCheck (level13.getD 1284 ⟨0, []⟩) && threeCheck (level13.getD 1284 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1286 : (fourCheck (level13.getD 1286 ⟨0, []⟩) && threeCheck (level13.getD 1286 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1288 : (fourCheck (level13.getD 1288 ⟨0, []⟩) && threeCheck (level13.getD 1288 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1291 : (fourCheck (level13.getD 1291 ⟨0, []⟩) && threeCheck (level13.getD 1291 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1297 : (fourCheck (level13.getD 1297 ⟨0, []⟩) && threeCheck (level13.getD 1297 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1301 : (fourCheck (level13.getD 1301 ⟨0, []⟩) && threeCheck (level13.getD 1301 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
