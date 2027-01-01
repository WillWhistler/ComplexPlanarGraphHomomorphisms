module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1305 : (fourCheck (level13.getD 1305 ⟨0, []⟩) && threeCheck (level13.getD 1305 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1310 : (fourCheck (level13.getD 1310 ⟨0, []⟩) && threeCheck (level13.getD 1310 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1312 : (fourCheck (level13.getD 1312 ⟨0, []⟩) && threeCheck (level13.getD 1312 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1315 : (fourCheck (level13.getD 1315 ⟨0, []⟩) && threeCheck (level13.getD 1315 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1316 : (fourCheck (level13.getD 1316 ⟨0, []⟩) && threeCheck (level13.getD 1316 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1322 : (fourCheck (level13.getD 1322 ⟨0, []⟩) && threeCheck (level13.getD 1322 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1326 : (fourCheck (level13.getD 1326 ⟨0, []⟩) && threeCheck (level13.getD 1326 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1330 : (fourCheck (level13.getD 1330 ⟨0, []⟩) && threeCheck (level13.getD 1330 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1333 : (fourCheck (level13.getD 1333 ⟨0, []⟩) && threeCheck (level13.getD 1333 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1343 : (fourCheck (level13.getD 1343 ⟨0, []⟩) && threeCheck (level13.getD 1343 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
