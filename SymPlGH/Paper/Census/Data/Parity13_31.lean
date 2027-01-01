module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1394 : (fourCheck (level13.getD 1394 ⟨0, []⟩) && threeCheck (level13.getD 1394 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1396 : (fourCheck (level13.getD 1396 ⟨0, []⟩) && threeCheck (level13.getD 1396 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1397 : (fourCheck (level13.getD 1397 ⟨0, []⟩) && threeCheck (level13.getD 1397 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1399 : (fourCheck (level13.getD 1399 ⟨0, []⟩) && threeCheck (level13.getD 1399 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1401 : (fourCheck (level13.getD 1401 ⟨0, []⟩) && threeCheck (level13.getD 1401 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1409 : (fourCheck (level13.getD 1409 ⟨0, []⟩) && threeCheck (level13.getD 1409 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1415 : (fourCheck (level13.getD 1415 ⟨0, []⟩) && threeCheck (level13.getD 1415 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1417 : (fourCheck (level13.getD 1417 ⟨0, []⟩) && threeCheck (level13.getD 1417 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1423 : (fourCheck (level13.getD 1423 ⟨0, []⟩) && threeCheck (level13.getD 1423 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1425 : (fourCheck (level13.getD 1425 ⟨0, []⟩) && threeCheck (level13.getD 1425 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
