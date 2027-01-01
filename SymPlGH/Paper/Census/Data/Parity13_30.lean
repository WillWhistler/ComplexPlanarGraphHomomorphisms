module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1351 : (fourCheck (level13.getD 1351 ⟨0, []⟩) && threeCheck (level13.getD 1351 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1353 : (fourCheck (level13.getD 1353 ⟨0, []⟩) && threeCheck (level13.getD 1353 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1354 : (fourCheck (level13.getD 1354 ⟨0, []⟩) && threeCheck (level13.getD 1354 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1367 : (fourCheck (level13.getD 1367 ⟨0, []⟩) && threeCheck (level13.getD 1367 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1369 : (fourCheck (level13.getD 1369 ⟨0, []⟩) && threeCheck (level13.getD 1369 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1377 : (fourCheck (level13.getD 1377 ⟨0, []⟩) && threeCheck (level13.getD 1377 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1379 : (fourCheck (level13.getD 1379 ⟨0, []⟩) && threeCheck (level13.getD 1379 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1383 : (fourCheck (level13.getD 1383 ⟨0, []⟩) && threeCheck (level13.getD 1383 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1390 : (fourCheck (level13.getD 1390 ⟨0, []⟩) && threeCheck (level13.getD 1390 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1391 : (fourCheck (level13.getD 1391 ⟨0, []⟩) && threeCheck (level13.getD 1391 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
