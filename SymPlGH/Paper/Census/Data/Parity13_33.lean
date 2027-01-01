module

public import SymPlGH.Paper.Census.ParityCheck
public import SymPlGH.Paper.Census.Data.Levels
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open ParityCheck PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem parity13_1466 : (fourCheck (level13.getD 1466 ⟨0, []⟩) && threeCheck (level13.getD 1466 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1467 : (fourCheck (level13.getD 1467 ⟨0, []⟩) && threeCheck (level13.getD 1467 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1468 : (fourCheck (level13.getD 1468 ⟨0, []⟩) && threeCheck (level13.getD 1468 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1469 : (fourCheck (level13.getD 1469 ⟨0, []⟩) && threeCheck (level13.getD 1469 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1471 : (fourCheck (level13.getD 1471 ⟨0, []⟩) && threeCheck (level13.getD 1471 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1474 : (fourCheck (level13.getD 1474 ⟨0, []⟩) && threeCheck (level13.getD 1474 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1478 : (fourCheck (level13.getD 1478 ⟨0, []⟩) && threeCheck (level13.getD 1478 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1487 : (fourCheck (level13.getD 1487 ⟨0, []⟩) && threeCheck (level13.getD 1487 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1493 : (fourCheck (level13.getD 1493 ⟨0, []⟩) && threeCheck (level13.getD 1493 ⟨0, []⟩)) = true := by
  decide +kernel

theorem parity13_1496 : (fourCheck (level13.getD 1496 ⟨0, []⟩) && threeCheck (level13.getD 1496 ⟨0, []⟩)) = true := by
  decide +kernel

end SymPlGH.Paper.Census
